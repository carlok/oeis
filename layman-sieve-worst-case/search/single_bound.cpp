// Lower bounds for W(k): scan deletion sets B = {a, ..., b} (an interval), iterate the
// (L)-sieve exactly on the known range, and record for each k the last round whose
// prefix on [1, T(k)] differs from the triangular numbers. Any such round r gives
// W(k) >= r + 1 (the tail of B beyond N is irrelevant on the decided range).
//
// Build: clang++ -O3 -std=c++17 -o single_bound single_bound.cpp
// Run:   ./single_bound N AMAX KMAX ROUNDS          intervals B = {a..b} with a <= AMAX
//        ./single_bound N AMAX KMAX ROUNDS single   one-point sets B = {a} only
// The first 345 lines of results/single_point_bounds.txt are the output of:
//        ./single_bound 60000 3000 345 40 single
#include <cstdio>
#include <cstdlib>
#include <vector>

static bool SINGLE = false;
static long long T(long long k) { return k * (k + 1) / 2; }

// S(X) & [1, L+1] from X & [1, L], X given as a membership vector indexed 1..L.
static std::vector<char> sieve(const std::vector<char> &X, int L) {
  std::vector<int> nonmem;
  nonmem.reserve(L);
  for (int j = 1; j <= L; ++j) if (!X[j]) nonmem.push_back(j);
  std::vector<char> Y(L + 2, 0);
  long long x = 1;
  Y[1] = 1;
  while (x <= (long long)nonmem.size()) {
    x = 1 + nonmem[x - 1];
    Y[x] = 1;
  }
  return Y;
}

int main(int argc, char **argv) {
  int N = argc > 1 ? atoi(argv[1]) : 1200;
  int AMAX = argc > 2 ? atoi(argv[2]) : 60;
  int KMAX = argc > 3 ? atoi(argv[3]) : 45;
  int ROUNDS = argc > 4 ? atoi(argv[4]) : 30;
  SINGLE = argc > 5;
  std::vector<char> tri(N + ROUNDS + 2, 0);
  for (int i = 1; T(i) < (long long)tri.size(); ++i) tri[T(i)] = 1;
  std::vector<int> best(KMAX + 1, 0), ba(KMAX + 1, 0), bb(KMAX + 1, 0);
  for (int a = 1; a <= AMAX; ++a) {
    for (int b = a; b <= (SINGLE ? a : N); ++b) {
      std::vector<char> X(N + 1, 0);
      for (int j = a; j <= b; ++j) X[j] = 1;
      int L = N;
      // firstBad[r] = smallest position where round r differs from tri (or huge)
      for (int r = 0; r <= ROUNDS; ++r) {
        int fb = 1 << 30;
        for (int p = 1; p <= L; ++p) if (X[p] != tri[p]) { fb = p; break; }
        for (int k = 1; k <= KMAX; ++k) {
          if (T(k) > L) break;              // undecided
          if (fb <= T(k) && r + 1 > best[k]) { best[k] = r + 1; ba[k] = a; bb[k] = b; }
        }
        if (r < ROUNDS) { X = sieve(X, L); ++L; }
      }
    }
  }
  for (int k = 1; k <= KMAX; ++k)
    if (T(k) <= N) std::printf("k=%d  W>=%d  via B={%d..%d}\n", k, best[k], ba[k], bb[k]);
  return 0;
}
