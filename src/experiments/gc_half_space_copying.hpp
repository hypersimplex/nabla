//! simple copying gc prototype
//! [TODO]: implement with rust, possibly with Allocator trait that was recently
//! stabilized
#pragma once

#include <array>
#include <cstdint>
#include <vector>

struct NodeHeader {
  // bit 0 is reserved for GC forwarding pointer
  uint64_t obj_header;

  uint64_t sz_bytes;

  // number of contiguous pointers at the start of the payload region
  uint64_t num_ptrs;

  // payload region ...
};
static_assert(sizeof(NodeHeader) == 3 * sizeof(uint64_t));

class GC {
public:
  GC(std::vector<uint8_t> &&mem);

  GC(GC const &) = delete;
  GC &operator=(GC const &) = delete;

  GC(GC &&) = delete;
  GC &operator=(GC &&) = delete;

  void add_to_roots(uintptr_t pointer_field_addr);
  void clear_roots();

  // perform a garbage collection cycle
  void recycle();

  // user is responsible for setting payloads and pointer fields
  void *alloc_from_current_space(size_t num_bytes);

private:
  struct HalfSpace {
    uintptr_t addr_start;
    uintptr_t addr_end;
  };

  void process(uintptr_t *addr_ptr_field);

  // returns the address to the destination semi-space
  uintptr_t forward(uintptr_t pointed_to_address);

  // copy from pointed_to_address to current half space
  // and return the destination address
  uintptr_t copy_to_current_space(uintptr_t pointed_to_address);

  void calc_half_spaces();

  uintptr_t align_up(uintptr_t addr) const;

  std::array<HalfSpace, 2> half_spaces;

  // todo: remove explicit storage and make it borrowed from user
  // provided buffer/container
  std::vector<uintptr_t> roots;

  std::vector<uint8_t> memory;

  // either semi-space copying, so this value is either 0 or 1
  size_t current_space = 0;

  // logical number of allocated bytes in current working semi-space
  size_t alloc_bytes = 0;

  // todo: remove this explicit extra storage
  std::vector<uintptr_t *> worklist;
};
