#!/usr/bin/env python3
"""Exact worst-case stabilization round W(k) for Layman's (L)-sieve.

W(k) = max over valid deletion sets B of the first round r0 such that every
iterate LST^r(B), r >= r0, agrees with the triangular numbers on [1, T(k)].

Method. One sieve pass is a streaming transducer: reading B's membership bits
for positions 1, 2, ... it outputs S(B)'s bit for position q+1 after reading
position q, with state (nonmembers seen so far, current orbit target). Output
position 1 is always a member. Chaining r passes gives a transducer from B to
LST^r(B), whose round-r bit at position p depends only on B on [1, p - r].

D(k, r): "some B makes round r disagree with the triangular numbers on
[1, T(k)]". It is decided by a breadth-first search over B's bits with the
chained state deduplicated per layer. D(k, r) implies D(k, r-1) (start from
LST(B) instead of B) and D(k, r) implies D(k+1, r), so W(k) is the least r
with D(k, r) false, and W is nondecreasing.
"""
import sys
import time


def T(k):
    return k * (k + 1) // 2


def consume(state, q, bit):
    """Feed input bit for position q into a pass; return (new_state, output bit for q+1)."""
    nm, target = state
    if bit:
        return state, 0
    nm += 1
    if nm == target:
        return (nm, q + 1), 1
    return (nm, target), 0


def preroll(r, tri, limit):
    """Positions 1..i of round i are independent of B. Run them; return
    (states after consuming positions 1..i-1 of round i-1, ok) where ok is
    False if round r already disagrees on [1, min(r, limit)]."""
    known = [[]]  # known[i] = bits of round i for positions 1..i (round 0 has none)
    states = []
    for i in range(1, r + 1):
        st = (0, 1)
        out = [1]
        for q, b in enumerate(known[i - 1], start=1):
            st, o = consume(st, q, b)
            out.append(o)
        states.append(st)
        known.append(out)
    bad = any(known[r][p - 1] != (p in tri) for p in range(1, min(r, limit) + 1))
    return tuple(states), bad


def disagree_possible(k, r, report=False):
    """D(k, r)."""
    limit = T(k)
    tri = {T(i) for i in range(1, k + 2)}
    if r == 0:
        return True
    states0, bad = preroll(r, tri, limit)
    if bad:
        return True
    layer = {states0}
    peak = 1
    for t in range(1, limit - r + 1):       # B's bit at position t -> round r at t + r
        p_out = t + r
        want = 1 if p_out in tri else 0
        nxt = set()
        for states in layer:
            for b in (0, 1):
                new = []
                bit = b
                for i, st in enumerate(states):
                    st, bit = consume(st, t + i, bit)
                    new.append(st)
                if bit != want:
                    return True
                nxt.add(tuple(new))
        layer = nxt
        peak = max(peak, len(layer))
    if report:
        print(f"      (k={k}, r={r}: no disagreement; peak layer {peak})", file=sys.stderr)
    return False


def W_sequence(kmax, time_budget=None):
    out = []
    r = 1
    t0 = time.time()
    for k in range(1, kmax + 1):
        while disagree_possible(k, r):
            r += 1
        out.append(r)
        print(f"W({k}) = {r}   [{time.time() - t0:.1f}s]", flush=True)
        if time_budget and time.time() - t0 > time_budget:
            break
    return out


if __name__ == "__main__":
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    budget = float(sys.argv[2]) if len(sys.argv) > 2 else None
    print(W_sequence(kmax, budget))
