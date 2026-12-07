#include "gc_half_space_copying.hpp"

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <utility>
#include <vector>

using namespace std;

GC::GC(vector<uint8_t> &&mem) {
  memory = std::move(mem);
  // todo: enforce some minimal size?
  assert(memory.size() / alignof(void *) > 64);

  calc_half_spaces();
}

void GC::add_to_roots(uintptr_t pointer_field_addr) {
  assert(pointer_field_addr != 0 &&
         (pointer_field_addr < (uintptr_t)memory.data() ||
          pointer_field_addr >= (uintptr_t)memory.data() + memory.size()));
  roots.push_back(pointer_field_addr);
}
void GC::clear_roots() { roots.clear(); }
void GC::recycle() {
  // reset allocation offset for to space
  alloc_bytes = 0;
  // swap half space
  current_space = 1 - current_space;

  // scan and copy pointer fields in roots
  for (uintptr_t pointer_field_addr : roots) {
    process((uintptr_t *)pointer_field_addr);
  }

  // process remaining pointer fields
  while (!worklist.empty()) {
    uintptr_t *ptr_field_addr = worklist.back();
    worklist.pop_back();
    assert(((NodeHeader *)ptr_field_addr)->num_ptrs <=
           (((NodeHeader *)ptr_field_addr)->sz_bytes - sizeof(NodeHeader)) /
               sizeof(uintptr_t));
    // for each pointer field
    for (size_t i = 0; i < ((NodeHeader *)ptr_field_addr)->num_ptrs; ++i) {
      uintptr_t sub_ptr_field_addr = (uintptr_t)ptr_field_addr +
                                     sizeof(NodeHeader) + sizeof(uintptr_t) * i;
      // add an indirection since the pointer field stores an address
      process((uintptr_t *)sub_ptr_field_addr);
    }
  }
}

void GC::process(uintptr_t *addr_ptr_field) {
  uintptr_t pointed_to_address = 0;
  memcpy(&pointed_to_address, addr_ptr_field, sizeof(uintptr_t));
  if (pointed_to_address == 0) {
    return;
  }
  uintptr_t forwarded_addr = forward(pointed_to_address);
  // cache forwarded pointer
  memcpy(addr_ptr_field, &forwarded_addr, sizeof(uintptr_t));
}

// returns the address to the destination semi-space
uintptr_t GC::forward(uintptr_t pointed_to_address) {

  // logic to check when pointed-to-address is already in the destination
  // half-space; this handles the case when duplicate root entries are present

  if (pointed_to_address >= half_spaces[1 - current_space].addr_start &&
      pointed_to_address <=
          half_spaces[1 - current_space].addr_end - sizeof(NodeHeader)) {

    if (((NodeHeader *)pointed_to_address)->obj_header & 0b1) {
      // bit tagged => forwarding pointer stored
      uintptr_t dst =
          ((uintptr_t)(((NodeHeader *)pointed_to_address)->obj_header)) &
          ~((uintptr_t)0b1);
      assert(dst >= half_spaces[current_space].addr_start &&
             dst < half_spaces[current_space].addr_start + alloc_bytes);
      return dst;
    }
    // last bit is 0 => address is the original and a copying is required
    return copy_to_current_space(pointed_to_address);
  }
  assert(pointed_to_address >= half_spaces[current_space].addr_start &&
         pointed_to_address <
             half_spaces[current_space].addr_start + alloc_bytes);
  return pointed_to_address;
}

uintptr_t GC::copy_to_current_space(uintptr_t pointed_to_address) {
  auto node_header = (NodeHeader *)pointed_to_address;
  assert(node_header->sz_bytes >= sizeof(NodeHeader) &&
         node_header->sz_bytes <=
             half_spaces[1 - current_space].addr_end - pointed_to_address);

  void *dest_addr = alloc_from_current_space(node_header->sz_bytes);
  assert(dest_addr != nullptr);
  memcpy(dest_addr, node_header, node_header->sz_bytes);

  worklist.push_back((uintptr_t *)dest_addr);

  // bit tagging in original from-space indicating a forwarding pointer
  // for caching
  node_header->obj_header = ((uintptr_t)dest_addr) | 0b1;

  return (uintptr_t)dest_addr;
}

void *GC::alloc_from_current_space(size_t num_bytes) {
  num_bytes = max(num_bytes, sizeof(NodeHeader));

  auto [start, end] = half_spaces[current_space];

  uintptr_t unaligned = start + alloc_bytes;
  // make addr aligned to multiple of a word
  uintptr_t addr = align_up(unaligned);
  size_t pad = addr - unaligned;
  size_t avail = end - start - alloc_bytes;
  if (pad > avail || num_bytes > avail - pad) {
    return nullptr;
  }
  alloc_bytes += num_bytes + pad;

  // user is responsible for setting pointer related info and the payload
  auto node_header = (NodeHeader *)addr;
  // lowest bit in header is reserved:
  //   1 => forwarding pointer
  //   0 => not a forwarding pointer
  node_header->obj_header = 0;
  node_header->sz_bytes = num_bytes;
  node_header->num_ptrs = 0;

  return (void *)addr;
}

uintptr_t GC::align_up(uintptr_t addr) const {
  constexpr size_t alignment = alignof(void *);
  size_t pad = (alignment - (addr % alignment)) % alignment;
  return addr + pad;
}

void GC::calc_half_spaces() {
  uintptr_t addr = align_up((uintptr_t)memory.data());

  uintptr_t addr_end = (uintptr_t)memory.data() + memory.size();

  assert(addr < addr_end);

  uintptr_t addr_mid = addr + (addr_end - addr) / 2;

  addr_mid = align_up(addr_mid);

  assert(addr_mid < addr_end);

  // ensure size and alignment

  size_t half_space_sz_bytes = std::min(addr_mid - addr, addr_end - addr_mid);

  half_space_sz_bytes -= half_space_sz_bytes % alignof(void *);

  half_spaces = {
      HalfSpace{.addr_start = addr, .addr_end = addr + half_space_sz_bytes},
      HalfSpace{.addr_start = addr_mid,
                .addr_end = addr_mid + half_space_sz_bytes}};
}
