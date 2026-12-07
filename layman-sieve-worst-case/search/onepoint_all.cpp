// Worst case over one-point deletion sets B = {m} for Layman's (L)-sieve, with every m tried.
//
// For each k <= K it prints the best lower bound W(k) >= r + 1 that a one-point set gives:
// r is the last round at which some {m} still disagrees with the triangular numbers on
// [1, T(k)]. The output format is the one single_bound.cpp uses.
//
// Why this covers every m: one sieve pass on [1, M] depends only on the input within
// [1, M-1], so for rounds r >= 1 all m >= T(K) look alike on [1, T(K)]. The loop runs
// m = 1..T(K), plus m = T(K)+1 as the stand-in for all larger m.
// Why a set can be dropped at its first agreeing round: the triangular numbers are a fixed
// point of the sieve, so by the same locality an iterate that agrees with them on [1, T(K)]
// agrees there in every later round.
//
// Build: clang++ -O2 -std=c++17 -o onepoint_all onepoint_all.cpp
// Run:   ./onepoint_all 345      about 35 s; prints exactly results/single_point_bounds.txt
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>

int main(int argc, char **argv) {
  if (argc < 2) { std::fprintf(stderr, "usage: %s K\n", argv[0]); return 1; }
  const int K = std::atoi(argv[1]);
  const int N = K * (K + 1) / 2;  // T(K): everything is decided on [1, N]
  const int CAP = 80;             // safety cap on rounds; never reached for K <= 345
  std::vector<char> tri(N + CAP + 4, 0);
  for (long long i = 1; i * (i + 1) / 2 < (long long)tri.size(); ++i) tri[i * (i + 1) / 2] = 1;
  std::vector<int> best(K + 1, 0), bm(K + 1, 0), nonmem;
  std::vector<char> X(N + CAP + 4), Y(N + CAP + 4);
  nonmem.reserve(N + CAP + 4);
  int maxrounds = 0;
  for (int m = 1; m <= N + 1; ++m) {
    std::fill(X.begin(), X.end(), 0);
    if (m <= N) X[m] = 1;
    int L = N;  // the current iterate is known exactly on [1, L]
    for (int r = 0;; ++r) {
      int fb = -1;  // first position in [1, N] where round r differs from the triangular numbers
      for (int p = 1; p <= N; ++p) if (X[p] != tri[p]) { fb = p; break; }
      if (fb < 0) { maxrounds = std::max(maxrounds, r); break; }
      for (int k = K; k >= 1 && k * (k + 1) / 2 >= fb; --k)
        if (r + 1 > best[k]) { best[k] = r + 1; bm[k] = m; }
      if (r >= CAP - 1) { std::printf("ROUND CAP HIT m=%d\n", m); break; }
      // one sieve pass: the orbit of 1 under j -> 1 + (j-th non-member)
      nonmem.clear();
      for (int j = 1; j <= L; ++j) if (!X[j]) nonmem.push_back(j);
      std::fill(Y.begin(), Y.begin() + L + 3, 0);
      long long x = 1;
      Y[1] = 1;
      while (x <= (long long)nonmem.size()) { x = 1 + nonmem[x - 1]; Y[x] = 1; }
      X.swap(Y);
      ++L;
    }
  }
  for (int k = 1; k <= K; ++k)
    std::printf("k=%d  W>=%d  via B={%d..%d}\n", k, best[k], bm[k], bm[k]);
  std::fprintf(stderr, "rounds until every one-point set agrees on [1, T(%d)]: %d\n", K, maxrounds);
  return 0;
}
