#ifdef NDEBUG
#undef NDEBUG
#endif

#include "gc_half_space_copying.hpp"

#include <algorithm>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <string_view>
#include <utility>
#include <vector>

using namespace std;

namespace gc_tests {

constexpr uint64_t kMetaMask = ~uint64_t{0b1};

NodeHeader *as_header(uintptr_t node_addr) {
  return reinterpret_cast<NodeHeader *>(node_addr);
}

uintptr_t &ptr_slot(uintptr_t node_addr, size_t index) {
  assert(index < as_header(node_addr)->num_ptrs);
  uintptr_t slot_addr =
      node_addr + sizeof(NodeHeader) + sizeof(uintptr_t) * index;
  return *reinterpret_cast<uintptr_t *>(slot_addr);
}

uint8_t *data_region(uintptr_t node_addr) {
  uintptr_t offset =
      sizeof(NodeHeader) + sizeof(uintptr_t) * as_header(node_addr)->num_ptrs;
  return reinterpret_cast<uint8_t *>(node_addr + offset);
}

uint64_t read_u64(uintptr_t node_addr) {
  uint64_t value = 0;
  std::memcpy(&value, data_region(node_addr), sizeof(uint64_t));
  return value;
}

void write_u64(uintptr_t node_addr, uint64_t value) {
  std::memcpy(data_region(node_addr), &value, sizeof(uint64_t));
}

void add_root(GC &gc, uintptr_t &slot) {
  gc.add_to_roots(reinterpret_cast<uintptr_t>(&slot));
}

template <typename T> void add_root(GC &gc, T *&slot) {
  gc.add_to_roots(reinterpret_cast<uintptr_t>(&slot));
}

void fill_pattern(uint8_t *buf, size_t len, uint8_t seed) {
  for (size_t i = 0; i < len; ++i) {
    buf[i] = static_cast<uint8_t>((seed + i * 17) & 0xFF);
  }
}

void assert_pattern(const uint8_t *buf, size_t len, uint8_t seed) {
  for (size_t i = 0; i < len; ++i) {
    assert(buf[i] == static_cast<uint8_t>((seed + i * 17) & 0xFF));
  }
}

// Layout: [NodeHeader][num_ptrs pointer slots][uint64_t value][extra_bytes]
uintptr_t alloc_node(GC &gc, uint64_t num_ptrs, uint64_t value,
                     uint64_t obj_meta = 0, size_t extra_bytes = 0) {
  assert((obj_meta & 0b1) == 0 && "bit 0 of obj_header is reserved by GC");

  size_t total_bytes = sizeof(NodeHeader) + num_ptrs * sizeof(uintptr_t) +
                       sizeof(uint64_t) + extra_bytes;
  void *raw = gc.alloc_from_current_space(total_bytes);
  assert(raw != nullptr);

  uintptr_t addr = reinterpret_cast<uintptr_t>(raw);
  assert(addr % sizeof(uintptr_t) == 0);

  NodeHeader *header = as_header(addr);
  header->obj_header = obj_meta;
  header->num_ptrs = num_ptrs;

  for (uint64_t i = 0; i < num_ptrs; ++i) {
    ptr_slot(addr, i) = 0;
  }
  write_u64(addr, value);
  return addr;
}

void assert_valid_live_node(uintptr_t addr, uint64_t expected_num_ptrs,
                            uint64_t expected_meta = 0) {
  assert(addr != 0);
  assert(addr % sizeof(uintptr_t) == 0);
  NodeHeader *header = as_header(addr);
  assert((header->obj_header & 0b1) == 0);
  assert(header->obj_header == expected_meta);
  assert(header->num_ptrs == expected_num_ptrs);
}

// 1. Empty heap, null roots, and root clearing reclamation
void test_empty_null_and_clear_roots() {
  GC gc(vector<uint8_t>(4096));

  gc.recycle();

  uintptr_t null_root = 0;
  add_root(gc, null_root);
  gc.recycle();
  assert(null_root == 0);

  uintptr_t live_root = alloc_node(gc, 0, 123);
  add_root(gc, live_root);
  gc.recycle();
  assert_valid_live_node(live_root, 0);
  assert(read_u64(live_root) == 123);

  gc.clear_roots();
  gc.recycle();

  for (uint64_t i = 0; i < 60; ++i) {
    uintptr_t tmp = alloc_node(gc, 0, i);
    assert(read_u64(tmp) == i);
  }
}

// 2. Diamond DAG aliasing, sparse null slots, upper obj_header metadata, and
// duplicate root entries
void test_dag_aliasing_metadata_and_duplicate_roots() {
  GC gc(vector<uint8_t>(4096));

  constexpr uint64_t kMetaTop = 0xAA00ULL & kMetaMask;
  constexpr uint64_t kMetaLeft = 0xBB00ULL & kMetaMask;
  constexpr uint64_t kMetaRight = 0xCC00ULL & kMetaMask;
  constexpr uint64_t kMetaShared = 0xDD00ULL & kMetaMask;

  // Graph: top -> [0, left, 0, right], left -> [shared, shared], right -> [shared]
  uintptr_t shared = alloc_node(gc, 0, 42, kMetaShared);
  uintptr_t left = alloc_node(gc, 2, 10, kMetaLeft);
  uintptr_t right = alloc_node(gc, 1, 20, kMetaRight);
  uintptr_t top = alloc_node(gc, 4, 1, kMetaTop);
  alloc_node(gc, 0, 999); // unreachable garbage

  ptr_slot(left, 0) = shared;
  ptr_slot(left, 1) = shared;
  ptr_slot(right, 0) = shared;
  ptr_slot(top, 1) = left;
  ptr_slot(top, 3) = right;

  uintptr_t old_top = top;
  uintptr_t old_shared = shared;
  uintptr_t root_top = top;
  uintptr_t root_shared_a = shared;
  uintptr_t root_shared_b = shared;

  add_root(gc, root_top);
  add_root(gc, root_shared_a);
  add_root(gc, root_shared_b);
  add_root(gc, root_shared_b); // duplicate root slot exercises to-space branch

  gc.recycle();

  assert(root_top != old_top);
  assert(root_shared_a != old_shared);
  assert_valid_live_node(root_top, 4, kMetaTop);
  assert(read_u64(root_top) == 1);
  assert(ptr_slot(root_top, 0) == 0);
  assert(ptr_slot(root_top, 2) == 0);

  uintptr_t new_left = ptr_slot(root_top, 1);
  uintptr_t new_right = ptr_slot(root_top, 3);
  uintptr_t new_shared = root_shared_a;

  assert_valid_live_node(new_left, 2, kMetaLeft);
  assert_valid_live_node(new_right, 1, kMetaRight);
  assert_valid_live_node(new_shared, 0, kMetaShared);
  assert(read_u64(new_left) == 10);
  assert(read_u64(new_right) == 20);

  assert(root_shared_b == new_shared);
  assert(ptr_slot(new_left, 0) == new_shared);
  assert(ptr_slot(new_left, 1) == new_shared);
  assert(ptr_slot(new_right, 0) == new_shared);

  write_u64(root_shared_b, 777);
  assert(read_u64(ptr_slot(new_left, 0)) == 777);
  assert(read_u64(ptr_slot(new_right, 0)) == 777);
}

// 3. Self-loops, mutual cycles, and unreachable garbage cycles across flips
void test_cycles_self_and_mutual() {
  GC gc(vector<uint8_t>(4096));

  uintptr_t self_node = alloc_node(gc, 1, 11);
  ptr_slot(self_node, 0) = self_node;

  // 3-cycle with cross-edges: A -> B -> C -> A, B -> A, C -> S
  uintptr_t a = alloc_node(gc, 1, 1);
  uintptr_t b = alloc_node(gc, 2, 2);
  uintptr_t c = alloc_node(gc, 2, 3);
  ptr_slot(a, 0) = b;
  ptr_slot(b, 0) = c;
  ptr_slot(b, 1) = a;
  ptr_slot(c, 0) = a;
  ptr_slot(c, 1) = self_node;

  // Unreachable garbage cycle: G1 <-> G2
  uintptr_t g1 = alloc_node(gc, 1, 901);
  uintptr_t g2 = alloc_node(gc, 1, 902);
  ptr_slot(g1, 0) = g2;
  ptr_slot(g2, 0) = g1;

  uintptr_t root_a = a;
  add_root(gc, root_a);

  for (int cycle = 0; cycle < 2; ++cycle) {
    uintptr_t prev_a = root_a;
    gc.recycle();

    assert(root_a != prev_a);
    assert_valid_live_node(root_a, 1);
    assert(read_u64(root_a) == 1);

    uintptr_t cur_b = ptr_slot(root_a, 0);
    assert_valid_live_node(cur_b, 2);
    assert(read_u64(cur_b) == 2);
    assert(ptr_slot(cur_b, 1) == root_a);

    uintptr_t cur_c = ptr_slot(cur_b, 0);
    assert_valid_live_node(cur_c, 2);
    assert(read_u64(cur_c) == 3);
    assert(ptr_slot(cur_c, 0) == root_a);

    uintptr_t cur_self = ptr_slot(cur_c, 1);
    assert_valid_live_node(cur_self, 1);
    assert(read_u64(cur_self) == 11);
    assert(ptr_slot(cur_self, 0) == cur_self);
  }
}

// 4. Min-size clamping, odd payload sizes, alignment padding, and non-overlap
void test_odd_sizes_clamping_and_alignment() {
  GC gc(vector<uint8_t>(4096));

  void *raw_tiny = gc.alloc_from_current_space(0);
  assert(raw_tiny != nullptr);
  uintptr_t tiny = reinterpret_cast<uintptr_t>(raw_tiny);
  assert(tiny % sizeof(uintptr_t) == 0);
  assert(as_header(tiny)->sz_bytes == sizeof(NodeHeader));
  assert(as_header(tiny)->num_ptrs == 0);

  const size_t odd_extras[3] = {1, 3, 13};
  uintptr_t leaves[3] = {};
  for (size_t i = 0; i < 3; ++i) {
    leaves[i] = alloc_node(gc, 0, 1000 + i, 0, odd_extras[i]);
    fill_pattern(data_region(leaves[i]) + sizeof(uint64_t), odd_extras[i],
                 static_cast<uint8_t>(0x30 + i * 29));
  }

  uintptr_t parent = alloc_node(gc, 4, 555, 0, 5);
  ptr_slot(parent, 0) = tiny;
  ptr_slot(parent, 1) = leaves[2]; // permuted order relative to allocation
  ptr_slot(parent, 2) = leaves[0];
  ptr_slot(parent, 3) = leaves[1];
  fill_pattern(data_region(parent) + sizeof(uint64_t), 5, 0xA0);

  add_root(gc, parent);

  for (int cycle = 0; cycle < 3; ++cycle) {
    gc.recycle();

    assert_valid_live_node(parent, 4);
    assert(read_u64(parent) == 555);
    assert_pattern(data_region(parent) + sizeof(uint64_t), 5, 0xA0);

    uintptr_t cur_tiny = ptr_slot(parent, 0);
    assert_valid_live_node(cur_tiny, 0);
    assert(as_header(cur_tiny)->sz_bytes == sizeof(NodeHeader));

    const uintptr_t cur_leaves[3] = {ptr_slot(parent, 2), ptr_slot(parent, 3),
                                     ptr_slot(parent, 1)};
    vector<pair<uintptr_t, uintptr_t>> intervals = {
        {parent, parent + as_header(parent)->sz_bytes},
        {cur_tiny, cur_tiny + as_header(cur_tiny)->sz_bytes},
    };
    for (size_t i = 0; i < 3; ++i) {
      assert_valid_live_node(cur_leaves[i], 0);
      assert(read_u64(cur_leaves[i]) == 1000 + i);
      assert_pattern(data_region(cur_leaves[i]) + sizeof(uint64_t),
                     odd_extras[i], static_cast<uint8_t>(0x30 + i * 29));
      intervals.push_back(
          {cur_leaves[i], cur_leaves[i] + as_header(cur_leaves[i])->sz_bytes});
    }
    sort(intervals.begin(), intervals.end());
    for (size_t i = 1; i < intervals.size(); ++i) {
      assert(intervals[i - 1].second <= intervals[i].first);
    }
  }
}

// 5. Overflow safety, non-destructive OOM nullptr return, and dirty-space
// header initialization
void test_oom_overflow_and_dirty_space_reuse() {
  GC gc(vector<uint8_t>(1024)); // 512 B per semi-space

  uintptr_t live = alloc_node(gc, 0, 0xABCDULL); // 32 B -> 480 B remaining
  add_root(gc, live);

  assert(gc.alloc_from_current_space(SIZE_MAX) == nullptr);
  assert(gc.alloc_from_current_space(SIZE_MAX - 15) == nullptr);

  // Fill seven 64 B dead blocks (448 B, leaving 32 B) with non-zero bytes and
  // non-zero num_ptrs so Space 0 is dirty when reused two collections later.
  size_t blocks_64 = 0;
  while (void *blk = gc.alloc_from_current_space(64)) {
    memset(static_cast<uint8_t *>(blk) + sizeof(NodeHeader), 0xFF,
           64 - sizeof(NodeHeader));
    as_header(reinterpret_cast<uintptr_t>(blk))->num_ptrs = 5;
    ++blocks_64;
  }
  assert(blocks_64 == 7);

  // Failed 64 B request must not corrupt alloc_bytes: one 24 B block still fits.
  size_t drained_24 = 0;
  while (void *raw = gc.alloc_from_current_space(24)) {
    assert(reinterpret_cast<NodeHeader *>(raw)->num_ptrs == 0);
    ++drained_24;
  }
  assert(drained_24 == 1);
  assert(gc.alloc_from_current_space(24) == nullptr);

  // Flip twice (0 -> 1 -> 0) back onto dirty Space 0 and verify num_ptrs == 0.
  gc.recycle();
  gc.recycle();
  assert_valid_live_node(live, 0);
  assert(read_u64(live) == 0xABCDULL);

  void *reused = gc.alloc_from_current_space(64);
  assert(reused != nullptr);
  assert(reinterpret_cast<NodeHeader *>(reused)->num_ptrs == 0);
}

// 6. Odd backing buffer size (525 B -> 256 B aligned semi-spaces) at the exact
// permutation capacity boundary
void test_odd_buffer_capacity_permutation() {
  GC gc(vector<uint8_t>(525));

  // Five 32 B leaves (160 B) leave 96 B in the 256 B aligned half-space
  // (rejecting 101 B, whereas an unrounded 261 B half-space would admit 101 B
  // and overflow Space 1 on permuted copy: 101 + 3 + 160 = 264 > 261).
  uintptr_t leaves[5] = {};
  for (size_t i = 0; i < 5; ++i) {
    leaves[i] = alloc_node(gc, 0, 100 + i);
  }
  assert(gc.alloc_from_current_space(101) == nullptr);

  uintptr_t parent = alloc_node(gc, 5, 999, 0x420ULL, 21); // 93 B -> 253 B total
  for (size_t i = 0; i < 5; ++i) {
    ptr_slot(parent, i) = leaves[i];
  }
  fill_pattern(data_region(parent) + sizeof(uint64_t), 21, 0x5A);
  assert(gc.alloc_from_current_space(24) == nullptr);

  add_root(gc, parent);

  // Copying parent (93 B) first into Space 1 adds 3 B pad + 160 B == 256 B.
  for (int cycle = 0; cycle < 2; ++cycle) {
    gc.recycle();
    assert(gc.alloc_from_current_space(24) == nullptr);
    assert_valid_live_node(parent, 5, 0x420ULL);
    assert(read_u64(parent) == 999);
    assert_pattern(data_region(parent) + sizeof(uint64_t), 21, 0x5A);
    for (size_t i = 0; i < 5; ++i) {
      assert(read_u64(ptr_slot(parent, i)) == 100 + i);
    }
  }
}

// 7. Native C++ struct layout with typed T* pointer fields and T* root
struct TypedNode {
  NodeHeader header;
  TypedNode *left;  // pointer slot 0
  TypedNode *right; // pointer slot 1
  int64_t key;
  double weight;
};
static_assert(offsetof(TypedNode, left) == sizeof(NodeHeader));
static_assert(offsetof(TypedNode, right) ==
              sizeof(NodeHeader) + sizeof(uintptr_t));

TypedNode *alloc_typed_node(GC &gc, int64_t key, double weight,
                            TypedNode *left = nullptr,
                            TypedNode *right = nullptr) {
  auto *n = static_cast<TypedNode *>(
      gc.alloc_from_current_space(sizeof(TypedNode)));
  assert(n != nullptr);
  n->header.obj_header = 0x10ULL;
  n->header.num_ptrs = 2;
  n->left = left;
  n->right = right;
  n->key = key;
  n->weight = weight;
  return n;
}

void test_typed_cpp_structs() {
  GC gc(vector<uint8_t>(4096));

  TypedNode *shared_leaf = alloc_typed_node(gc, 10, 1.5);
  TypedNode *root = alloc_typed_node(gc, 20, 4.25, shared_leaf, shared_leaf);
  add_root(gc, root);

  for (int round = 1; round <= 2; ++round) {
    alloc_typed_node(gc, -round, 0.0); // unreachable typed garbage
    root->weight += 0.5;

    TypedNode *prev_root = root;
    gc.recycle();

    assert(root != prev_root);
    assert(root->header.obj_header == 0x10ULL);
    assert(root->key == 20 && root->weight == 4.25 + 0.5 * round);
    assert(root->left != nullptr && root->left == root->right);
    assert(root->left->key == 10 && root->left->weight == 1.5);
    assert(root->left->left == nullptr && root->left->right == nullptr);
  }
}

struct TestEntry {
  string_view name;
  void (*fn)();
};

const TestEntry kTests[] = {
    {"test_empty_null_and_clear_roots", test_empty_null_and_clear_roots},
    {"test_dag_aliasing_metadata_and_duplicate_roots",
     test_dag_aliasing_metadata_and_duplicate_roots},
    {"test_cycles_self_and_mutual", test_cycles_self_and_mutual},
    {"test_odd_sizes_clamping_and_alignment",
     test_odd_sizes_clamping_and_alignment},
    {"test_oom_overflow_and_dirty_space_reuse",
     test_oom_overflow_and_dirty_space_reuse},
    {"test_odd_buffer_capacity_permutation",
     test_odd_buffer_capacity_permutation},
    {"test_typed_cpp_structs", test_typed_cpp_structs},
};

} // namespace gc_tests

int main(int argc, char **argv) {
  string_view filter = (argc > 1) ? string_view(argv[1]) : string_view{};
  int ran = 0;

  for (const auto &test : gc_tests::kTests) {
    if (!filter.empty() && test.name != filter) {
      continue;
    }
    test.fn();
    cout << "[PASS] " << test.name << '\n';
    ++ran;
  }

  if (ran == 0) {
    cerr << "No matching test: " << filter << '\n';
    return 1;
  }
  return 0;
}
