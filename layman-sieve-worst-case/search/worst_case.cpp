// Exact worst-case stabilization round W(k) for Layman's (L)-sieve.
// Same algorithm as worst_case.py (chained streaming transducers, BFS over the
// deletion set's bits with per-layer deduplication), plus witness recovery.
//
// Build: clang++ -O3 -std=c++17 -o worst_case worst_case.cpp
// Run:   ./worst_case KMAX            prints W(1..KMAX) and, for each k, a witness B
//                                     (prefix) whose round W(k)-1 disagrees on [1,T(k)].
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <set>
#include <string>
#include <vector>

constexpr int RMAX = 16;
using State = std::array<uint8_t, 2 * RMAX>;  // (nm, target) per pass; values < 256 for k <= 21

static int R;  // number of passes in the current search

struct Node {
  State s;
  uint32_t parent;
  uint8_t bit;
};

template <class U>
static inline bool consume(U &nm, U &target, int q, int bit) {
  if (bit) return 0;
  ++nm;
  if (nm == target) { target = (U)(q + 1); return 1; }
  return 0;
}

static long long T(long long k) { return k * (k + 1) / 2; }

// Returns true if some B makes round r disagree with triangular numbers on [1,T(k)].
// If true and witness != nullptr, fills it with B's bits on [1, t] (t = failing step).
static bool D(int k, int r, std::vector<int> *witness, size_t *peak) {
  const int limit = (int)T(k);
  std::vector<char> tri(limit + r + 3, 0);
  for (int i = 1; T(i) < (long long)tri.size(); ++i) tri[T(i)] = 1;
  if (r == 0) { if (witness) witness->clear(); return true; }
  R = r;
  // preroll: round i positions 1..i are independent of B
  std::vector<std::vector<int>> known(r + 1);
  State s0{};
  for (int i = 1; i <= r; ++i) {
    uint16_t nm = 0, tg = 1;
    known[i].push_back(1);
    for (size_t q = 1; q <= known[i - 1].size(); ++q)
      known[i].push_back(consume(nm, tg, (int)q, known[i - 1][q - 1]));
    s0[2 * (i - 1)] = (uint8_t)nm;
    s0[2 * (i - 1) + 1] = (uint8_t)tg;
  }
  for (int p = 1; p <= std::min(r, limit); ++p)
    if (known[r][p - 1] != tri[p]) { if (witness) witness->clear(); return true; }

  std::vector<std::vector<std::pair<uint32_t, uint8_t>>> back;  // per layer: (parent, bit)
  std::vector<State> layer{s0};
  *peak = 1;
  auto cmp = [](const Node &a, const Node &b) {
    return std::memcmp(a.s.data(), b.s.data(), sizeof(uint8_t) * 2 * R) < 0;
  };
  auto eq = [](const Node &a, const Node &b) {
    return std::memcmp(a.s.data(), b.s.data(), sizeof(uint8_t) * 2 * R) == 0;
  };
  for (int t = 1; t <= limit - r; ++t) {
    const int want = tri[t + r];
    std::vector<Node> nxt;
    nxt.reserve(layer.size() * 2);
    for (uint32_t idx = 0; idx < layer.size(); ++idx) {
      for (int b = 0; b < 2; ++b) {
        Node n{layer[idx], idx, (uint8_t)b};
        int bit = b;
        for (int i = 0; i < r; ++i) bit = consume(n.s[2 * i], n.s[2 * i + 1], t + i, bit);
        if (bit != want) {
          if (witness) {
            std::vector<int> bits{b};
            uint32_t cur = idx;
            for (int L = (int)back.size() - 1; L >= 0; --L) {
              bits.push_back(back[L][cur].second);
              cur = back[L][cur].first;
            }
            std::reverse(bits.begin(), bits.end());
            *witness = bits;
          }
          return true;
        }
        nxt.push_back(n);
      }
    }
    std::sort(nxt.begin(), nxt.end(), cmp);
    nxt.erase(std::unique(nxt.begin(), nxt.end(), eq), nxt.end());
    layer.clear();
    std::vector<std::pair<uint32_t, uint8_t>> bk;
    bk.reserve(nxt.size());
    for (auto &n : nxt) { layer.push_back(n.s); bk.push_back({n.parent, n.bit}); }
    if (witness) back.push_back(std::move(bk));
    *peak = std::max(*peak, layer.size());
  }
  return false;
}

int main(int argc, char **argv) {
  int kmax = argc > 1 ? std::atoi(argv[1]) : 12;
  auto t0 = std::chrono::steady_clock::now();
  int r = 1;
  std::vector<int> lastWitness;
  for (int k = 1; k <= kmax; ++k) {
    size_t peak = 0;
    std::vector<int> w;
    while (true) {
      std::vector<int> cand;
      if (D(k, r, nullptr, &peak)) { ++r; } else break;
    }
    // witness for round r-1 at this k (may come from an earlier k's search if r unchanged)
    if (r - 1 >= 1) {
      size_t pk;
      std::vector<int> cand;
      if (D(k, r - 1, &cand, &pk)) w = cand;
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("W(%d) = %d   peak_layer=%zu   %.1fs   witness B on [1,%zu]: {", k, r, peak, sec,
                w.size());
    bool first = true;
    for (size_t i = 0; i < w.size(); ++i)
      if (w[i]) { std::printf(first ? "%zu" : ",%zu", i + 1); first = false; }
    std::printf("}\n");
    std::fflush(stdout);
  }
  return 0;
}
