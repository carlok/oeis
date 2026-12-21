// a(n) for every n up to K, from the orbit of the empty set (Wang and Dong's reduction).
//
// Wang and Dong proved, in their reply at
//   https://github.com/dongxuelian2/oeis-papers/issues/36#issuecomment-7904528645
// that a(n) is the first round r >= 1 at which LST^r(empty set) agrees with the triangular
// numbers on [1, T(n)]. Sketch: if A has at most as many elements as B on every initial
// interval, the sieve reverses that order; the empty set is below every set and its first
// iterate (all positive integers) is above every set, so every iterate at round r lies between
// the empty-set iterates at rounds r and r+1. Two sets that agree on [1, T(n)] pin everything
// between them. Conversely B = {m} with m > T(n) has the same iterates as the empty set on
// [1, T(n)] from round 1 on, so the bound is attained by an admissible set.
//
// One pass is the streaming automaton of the note (Lemma 7): the bit emitted on reading
// position q is the membership of q+1 in the output, so a pass on [1, N] is exact.
//
// Output: one line per value, with the first n at which a(n) takes it.
//
// Build: clang++ -O2 -std=c++17 -o empty_orbit empty_orbit.cpp
// Run:   ./empty_orbit 28000     prints results/empty_orbit.txt, about 5 s and 1.2 GB
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>

int main(int argc, char **argv) {
  if (argc < 2) { std::fprintf(stderr, "usage: %s K\n", argv[0]); return 1; }
  const long long K = std::atoll(argv[1]);
  const long long N = K * (K + 1) / 2 + 1;  // everything is decided on [1, N]
  std::vector<char> X(N + 2, 0), Y(N + 2), tri(N + 2, 0);  // X = the empty set
  for (long long k = 1; k * (k + 1) / 2 <= N; ++k) tri[k * (k + 1) / 2] = 1;
  std::vector<int> a(K + 1, 0);
  long long settled = 0;  // a(1..settled) are known
  for (int r = 1; settled < K; ++r) {
    if (r > 200) { std::fprintf(stderr, "round cap hit\n"); return 1; }
    std::fill(Y.begin(), Y.end(), 0);
    Y[1] = 1;
    long long nu = 0, tau = 1;  // non-members read, last orbit point
    for (long long q = 1; q < N; ++q)
      if (!X[q] && ++nu == tau) { Y[q + 1] = 1; tau = q + 1; }
    X.swap(Y);
    long long p = 1;
    while (p <= N && X[p] == tri[p]) ++p;  // first disagreement
    while (settled < K && (settled + 1) * (settled + 2) / 2 < p) a[++settled] = r;
  }
  for (long long n = 1; n <= K; ++n)
    if (n == 1 || a[n] != a[n - 1]) std::printf("a(n) = %d from n = %lld\n", a[n], n);
}
