#!/usr/bin/env python3
"""Replication of "Convergence of Layman's Sieve to the Triangular Numbers"
(AgentArxiv c458e4b13f003b6d0378a01e208c4217e48f7c5d9fa83bdf997d43db59aab166).

Claim: for every nonempty B with infinite complement and every k >= 1, every
iterate from round 2k-1 onward begins with T(1), ..., T(k), T(k) = k(k+1)/2.

Truncation fact used throughout: S(B) ∩ [1, M] depends only on B ∩ [1, M-1].
So if B is known exactly on [1, L], S(B) is known exactly on [1, L+1], and the
known range grows by one per round. All checks below compare only values inside
the exactly-known range.

Pure standard library. Deterministic (fixed seed).
"""
import bisect
import random
import sys
import time


def T(k):
    return k * (k + 1) // 2


# ---------------------------------------------------------------- sieve

def lst_orbit(B, known):
    """S(B) ∩ [1, known+1] given B ∩ [1, known], via F(j) = 1 + c_B(j)."""
    bs = set(B)
    nonmem = [j for j in range(1, known + 1) if j not in bs]
    out = [1]
    x = 1
    while x <= len(nonmem):          # c(x) = nonmem[x-1] is known
        x = 1 + nonmem[x - 1]
        out.append(x)
    return tuple(out)


def lst_literal(B, N):
    """S(B) ∩ [1, N] by literally running the sieve on the list 1..N."""
    bs = set(B)
    lst = list(range(1, N + 1))
    out = []
    while lst:
        out.append(lst[0])
        lst = [v for i, v in enumerate(lst[1:], 1) if i not in bs]
    return tuple(out)


def status(X, known, k):
    """'yes' / 'no' / 'unknown': does X begin with T(1..k)?"""
    lim = min(T(k), known)
    xs = list(X[:bisect.bisect_right(X, lim)])
    want = [T(i) for i in range(1, k + 1) if T(i) <= lim]
    if xs != want:
        return "no"
    return "yes" if T(k) <= known else "unknown"


def convex_prefixes(L):
    """All (1 = x0 < x1 < ... <= L) with nondecreasing gaps, first gap >= 1 (generator)."""
    def rec(seq, g):
        yield tuple(seq)
        while seq[-1] + g <= L:
            seq.append(seq[-1] + g)
            yield from rec(seq, g)
            seq.pop()
            g += 1

    return rec([1], 1)


def is_convex_from_1(X):
    if not X or X[0] != 1:
        return False
    gaps = [b - a for a, b in zip(X, X[1:])]
    return all(g >= 1 for g in gaps) and all(b >= a for a, b in zip(gaps, gaps[1:]))


def b0_for_round1(X1, L):
    """Build B0 ∩ [1, L-1] whose image ∩ [1, L] is X1 (X1 convex, inside [1, L])."""
    xs = list(X1)
    n = len(xs) - 1
    c = {}
    for i in range(n):
        ci = xs[i + 1] - 1
        nxt = xs[i + 1]
        for j in range(xs[i], nxt):
            c[j] = ci + (j - xs[i])
    last_c = max(L, (c[xs[-1] - 1] + 1) if n > 0 else 1)
    for j in range(xs[-1], L + 1):
        c[j] = last_c + (j - xs[-1])
    used = set(c.values())
    return [v for v in range(1, L) if v not in used]


# ---------------------------------------------------------------- checks

def check_literal_vs_orbit(rng, trials=300, N=300):
    bad = 0
    for _ in range(trials):
        p = rng.choice([0.05, 0.2, 0.5, 0.8])
        B = [v for v in range(1, N) if rng.random() < p] or [rng.randrange(1, N)]
        if lst_literal(B, N) != lst_orbit(B, N - 1):
            bad += 1
    return bad, trials


def check_oeis():
    out = []
    # A152009: LST of {1,4,7,...} (A016777)
    a152009 = [1, 3, 6, 10, 16, 25, 39, 60, 91, 138, 208, 313, 471, 708, 1063, 1596,
               2395, 3594, 5392, 8089, 12135, 18204, 27307, 40962, 61444, 92167]
    N = 92167
    got = lst_orbit(range(1, N + 1, 3), N)
    out.append(("A152009 data (26 terms)", [v for v in got if v <= N] == a152009))

    # A155506: LST(A) = A/2
    a155506 = [2, 4, 8, 14, 22, 32, 42, 54, 68, 82, 98, 116, 134, 154, 176, 200, 224, 250,
               278, 306, 336, 368, 400, 434, 470, 508, 546, 586, 628, 670, 714, 760, 808,
               856, 906, 958, 1010]
    half = [v // 2 for v in a155506]
    got = lst_orbit(a155506, 1010)
    out.append(("A155506 eigen LST(A)=A/2 (37 terms)", [v for v in got if v <= half[-1]] == half))

    # Triangular numbers are a fixed point
    N = 5000
    tri = [T(k) for k in range(1, 200) if T(k) <= N]
    got = lst_orbit(tri, N)
    out.append(("T fixed point on [1,5001]", list(got) == [T(k) for k in range(1, 200) if T(k) <= N + 1]))

    # Layman's illustration in A152009: x(0) .. x(7)
    x0 = [3, 8, 12, 14, 18, 22, 25, 31, 34, 39, 42, 45]
    shown = {
        1: [1, 2, 3, 5, 7, 10, 14, 20, 28, 38, 51, 69],
        2: [1, 5, 12, 20, 30, 41, 53, 65, 78, 91, 105, 119],
        3: [1, 3, 5, 8, 11, 15, 19, 24, 29, 35, 41, 48],
        4: [1, 3, 7, 13, 21, 31, 43, 56, 71, 88, 107, 127],
        5: [1, 3, 6, 10, 15, 20, 26, 33, 40, 48, 56, 65],
        6: [1, 3, 6, 10, 15, 22, 30, 39, 50, 62, 75, 90],
        7: [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78],
    }
    X, known = tuple(x0), 45
    compared = agree = 0
    for r in range(1, 8):
        X, known = lst_orbit(X, known), known + 1
        ref = [v for v in shown[r] if v <= known]
        mine = [v for v in X if v <= (ref[-1] if ref else 0)]
        compared += len(ref)
        agree += int(mine == ref) * len(ref)
    out.append((f"Layman x(1..7) illustration ({compared} comparable terms)", agree == compared))
    return out


def check_image(Lmax=16):
    """Image of S on B ⊆ [1, L-1] restricted to [1, L] == convex prefixes in [1, L]."""
    res = []
    for L in range(2, Lmax + 1):
        imgs = set()
        for mask in range(1 << (L - 1)):
            B = [i + 1 for i in range(L - 1) if mask >> i & 1]
            imgs.add(lst_orbit(B, L - 1))
        res.append((L, imgs == set(convex_prefixes(L)), len(imgs)))
    return res


def exhaustive(kmax):
    """For each k: all possible round-1 sets, decided exactly at rounds >= 2k-2."""
    rows = []
    for k in range(2, kmax + 1):
        m = T(k) - 2 * k + 2           # B0 ∩ [1, m] decides round 2k-2 on [1, T(k)]
        R = 2 * k + 3
        memo = {}
        viol = persist_viol = tight = 0
        witness = None
        starts = list(convex_prefixes(m + 1))  # every possible round-1 set ∩ [1, m+1]
        for X1 in starts:
            X, known = X1, m + 1
            seen_yes = False
            st_by_round = {}
            for r in range(1, R + 1):
                if r > 1:
                    key = (X, known)
                    if key not in memo:
                        memo[key] = lst_orbit(X, known)
                    X, known = memo[key], known + 1
                s = status(X, known, k)
                st_by_round[r] = s
                if r >= 2 * k - 1 and s != "yes":
                    viol += 1
                if seen_yes and s == "no":
                    persist_viol += 1
                if s == "yes":
                    seen_yes = True
            if st_by_round.get(2 * k - 2) == "no":
                tight += 1
                if witness is None:
                    witness = X1
        # confirm the witness with a concrete B0, run from round 0
        confirmed = None
        if witness is not None:
            B0 = b0_for_round1(witness, m + 1)
            X, known = tuple(B0), m
            sts = []
            for r in range(0, 2 * k):
                if r > 0:
                    X, known = lst_orbit(X, known), known + 1
                sts.append(status(X, known, k))
            confirmed = (sts[2 * k - 2] == "no" and sts[2 * k - 1] == "yes", B0)
        rows.append((k, len(starts), viol, persist_viol, tight, confirmed))
    return rows


def exact_worst(k):
    """W(k) = max over all valid B of the first round from which prefix k holds forever.

    Search r downward from 2k-2. With m = T(k) - r, round rr >= r is decided on
    [1, T(k)] for every round-1 set in convex_prefixes(m+1), so the largest 'no'
    round among rr >= r is exact. Stop at the first r where some set has a 'no'.
    Returns (W, witness round-1 set, m, confirmed-by-direct-run).
    """
    for r in range(2 * k - 2, 0, -1):
        m = T(k) - r
        memo = {}
        best, wit = -1, None
        for X1 in convex_prefixes(m + 1):
            X, known = X1, m + 1
            for rr in range(1, 2 * k):
                if rr > 1:
                    key = (X, known)
                    if key not in memo:
                        memo[key] = lst_orbit(X, known)
                    X, known = memo[key], known + 1
                if rr >= r and rr > best and status(X, known, k) == "no":
                    best, wit = rr, X1
        if best >= r:
            B0 = b0_for_round1(wit, m + 1)
            X, known = tuple(B0), m
            sts = []
            for rr in range(0, 2 * k):
                if rr > 0:
                    X, known = lst_orbit(X, known), known + 1
                sts.append(status(X, known, k))
            ok = sts[best] == "no" and all(s == "yes" for s in sts[best + 1:])
            return best + 1, wit, B0, ok
    return 1, None, None, True


def random_runs(rng, N=2000, trials=60):
    kmax = max(k for k in range(1, 100) if T(k) <= N)
    R = 2 * kmax + 3
    structured = {
        "{1}": [1],
        "{20}": [20],
        "evens": list(range(2, N + 1, 2)),
        "odds": list(range(1, N + 1, 2)),
        "1 mod 3": list(range(1, N + 1, 3)),
        "squares": [i * i for i in range(1, 50) if i * i <= N],
        "non-triangular": [v for v in range(1, N + 1) if v not in {T(i) for i in range(1, 70)}],
        "primes": [v for v in range(2, N + 1) if all(v % d for d in range(2, int(v ** .5) + 1))],
    }
    cases = list(structured.items())
    for t in range(trials):
        p = [0.02, 0.1, 0.3, 0.5, 0.7, 0.9, 0.98][t % 7]
        B = [v for v in range(1, N + 1) if rng.random() < p] or [rng.randrange(1, N)]
        cases.append((f"random p={p}", B))
    viol = persist_viol = 0
    worst_slack = {}     # k -> max first-stable round seen
    for name, B in cases:
        X, known = tuple(B), N
        hist = []
        for r in range(0, R + 1):
            if r > 0:
                X, known = lst_orbit(X, known), known + 1
            hist.append((X, known))
        for k in range(1, kmax + 1):
            sts = [status(X, kn, k) for X, kn in hist]
            if any(s != "yes" for s in sts[2 * k - 1:]):
                viol += 1
            first_yes = next((i for i, s in enumerate(sts) if s == "yes"), None)
            if first_yes is not None and any(s == "no" for s in sts[first_yes:]):
                persist_viol += 1
            last_no = max((i for i, s in enumerate(sts) if s == "no"), default=-1)
            worst_slack[k] = max(worst_slack.get(k, 0), last_no + 1)
    return len(cases), kmax, R, viol, persist_viol, worst_slack


def main():
    rng = random.Random(20261206)
    t0 = time.time()
    print("Replication: Layman's sieve -> triangular numbers")
    print("python", sys.version.split()[0])

    bad, n = check_literal_vs_orbit(rng)
    print(f"\n[1] literal sieve vs orbit formula F(j)=1+c(j): {n - bad}/{n} agree")

    print("\n[2] OEIS test vectors")
    for name, ok in check_oeis():
        print(f"    {'PASS' if ok else 'FAIL'}  {name}")

    print("\n[3] image of one sieve pass (all B ⊆ [1,L-1], L=2..16)")
    img = check_image(16)
    print(f"    image == 'starts at 1, nondecreasing gaps' for all L: {all(ok for _, ok, _ in img)}"
          f"  (L=16: {img[-1][2]} distinct images)")

    print("\n[4] exhaustive over every B (via [3]), k = 2..10")
    print("    k  round-1 sets  violations>=2k-1  persistence-breaks  'no' at 2k-2  witness confirmed")
    for k, nstart, viol, pv, tight, conf in exhaustive(10):
        c = "-" if conf is None else ("yes" if conf[0] else "NO")
        print(f"   {k:2d}  {nstart:12d}  {viol:16d}  {pv:18d}  {tight:12d}  {c}")

    ncases, kmax, R, viol, pv, worst = random_runs(rng)
    print(f"\n[5] random + structured B on [1,2000]: {ncases} cases, k<=" f"{kmax}, rounds 0..{R}")
    print(f"    violations of 'prefix k from round 2k-1': {viol}")
    print(f"    prefix lost after appearing: {pv}")
    sample = [1, 2, 3, 5, 10, 20, 40, kmax]
    print("    worst first-stable round seen vs bound 2k-1: "
          + ", ".join(f"k={k}: {worst[k]}/{2*k-1}" for k in sample))

    print("\n[6] exact worst case W(k) over every valid B (first round from which prefix k holds)")
    print("     k  W(k)  bound 2k-1  witness B0 ∩ [1,m] (confirmed by direct run)")
    for k in range(1, 11):
        if k == 1:
            print(f"    {k:2d}  {1:4d}  {1:10d}  any B0 without 1 (round 0 lacks T(1))")
            continue
        W, wit, B0, ok = exact_worst(k)
        b = ",".join(map(str, B0)) if B0 is not None else "-"
        print(f"    {k:2d}  {W:4d}  {2*k-1:10d}  {'ok' if ok else 'FAILED'}  {{{b}}}")
        sys.stdout.flush()

    print(f"\ndone in {time.time() - t0:.1f}s")


if __name__ == "__main__":
    main()
