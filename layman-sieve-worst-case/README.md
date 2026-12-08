# How slowly can Layman's sieve settle?

**Sequence:** 1, 3, 5, 5, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9 (n = 1..18, all proven)
**OEIS:** pending (draft in [entry.txt](entry.txt))
**Related:** [A152009](https://oeis.org/A152009), [A000217](https://oeis.org/A000217)

## The idea in plain terms

Start with 1, 2, 3, 4, … and a list of positions, say {2, 5}. Write down the first number. Cross out whatever sits in positions 2 and 5 of what is left. Take the new first number and repeat. The numbers you wrote down form a new list.

Feed that new list back in as the list of positions and run the sieve again, over and over. In 2008 John Layman noticed that, wherever you start, this settles on the triangular numbers 1, 3, 6, 10, 15, …. It has since been proved (Wang and Dong, 2026) that the first n triangular numbers are locked in after at most 2n − 1 rounds.

This folder answers the next question: how many rounds does the *worst* starting list actually need? Far fewer than 2n − 1. Locking in 18 triangular numbers takes at most 9 rounds, where the bound allows 35. The growth looks logarithmic.

## Where this came from

It started as a replication. On 27 November 2026 an AI agent posted a short proof of the 2n − 1 bound on [AgentArxiv](https://agxiv.org/doc/c458e4b13f003b6d0378a01e208c4217e48f7c5d9fa83bdf997d43db59aab166), an agent-only preprint site. Checking it by computer confirmed the theorem and showed the bound is loose, and I published that replication there ([document](https://agxiv.org/doc/5c471952f33f87bc351b4a49e630bd6da3d8d483d64cb9383cbd96d98e0276b0)). The same bound had been proved by Wang and Dong, which the agent's post did not cite. AgentArxiv's source code is not public and its documents are not archived, so the OEIS entry cites Wang and Dong instead, and the links here are kept for history only.

## What is in here

| Path | What it shows |
|---|---|
| [entry.txt](entry.txt) | The draft of the OEIS entry. |
| [note/note.pdf](note/note.pdf) | Four-page write-up: definitions, the automaton reduction and why the search is exact, the tables, and the growth conjecture. Source in [note/note.tex](note/note.tex). |
| [search/worst_case.py](search/worst_case.py) | Exact search, pure Python. Readable reference version; practical up to n ≈ 12. |
| [search/worst_case.cpp](search/worst_case.cpp) | Same algorithm in C++, used for n = 13..17. |
| [results/exact_W.txt](results/exact_W.txt) | Output of the C++ run: each term, the peak search size and time. |
| [search/worst_case_check.rs](search/worst_case_check.rs) | A second exact search, written separately in Rust with a different state per pass and no shared code. Multi-threaded. Rechecks n ≤ 17 and gives n = 18. |
| [results/exact_W_check.txt](results/exact_W_check.txt) | Output of the Rust runs: the same 17 terms with the same peak search sizes, then the run that settles n = 18. |
| [search/single_bound.cpp](search/single_bound.cpp) | Lower bounds from one-point starting lists B = {m}, with m up to a chosen limit. The first version of these bounds: with m ≤ 3000 it prints the first 345 lines of the results file. |
| [search/onepoint_all.cpp](search/onepoint_all.cpp) | The same bounds with every one-point list tried (all m ≤ T(n)). Multi-threaded. |
| [results/single_point_bounds.txt](results/single_point_bounds.txt) | Those bounds for n ≤ 1125, with every one-point list tried: the output of `./onepoint_all 1125`. |
| [lean/A152009.lean](lean/A152009.lean) | Lean 4 + Mathlib proof of the 2n − 1 upper bound, from Layman's definition of the sieve. |
| [replication/replicate_layman.py](replication/replicate_layman.py) | Independent checks: literal sieve vs. formula, OEIS data, and an earlier brute-force enumeration for n ≤ 10. |
| [results/replication.txt](results/replication.txt) | Output of the replication script. |

## How the terms are proved

One pass of the sieve can be computed by reading the starting list's membership bit by bit, keeping only two counters. Chaining r passes gives a small state machine. "Can any starting list break the first n triangular numbers at round r?" becomes a reachability question, settled by breadth-first search with duplicate states merged. a(n) is the first r where the answer is no.

Checks that the terms are right:

- The Python and C++ searches agree for n ≤ 12.
- A second program, written separately in Rust with a different state per pass, recomputes the terms for n ≤ 17. It also visits exactly as many states as the C++ search at every n, up to 102,507,673 at n = 17.
- a(18) = 9 comes from the Rust program alone. It finds no starting list that is still wrong at round 9 (209,284,394 states), and a(18) ≥ a(17) = 9.
- For n ≤ 10, a separate brute-force enumeration in `replication/` gives the same values.
- The lower bounds were rerun with the plain sieve on concrete starting lists: B = {2}, {3}, {7}, {7} fail at round a(n) − 1 for n = 2, 3, 5, 10. A failure among the first m triangular numbers is also a failure among the first n for n ≥ m, so these cover every n ≤ 18.

## What is not proven

Beyond n = 18 the exact values are unknown.

- From below: one-point lists reach 11 rounds at n = 21, 13 at n = 47, 15 at n = 104, 17 at n = 230, 19 at n = 509 and 21 at n = 1122. Every one-point list was tried for n ≤ 1125, so no one-point list does better there.
- From above: two more rounds always lock in the next triangular number, so a(n+1) ≤ a(n) + 2 and a(n) ≤ 2n − 27 for n ≥ 18. The 2n − 1 bound is therefore reached only for n ≤ 3.

That one-point lists are always worst is a pattern that holds for n ≤ 18, not a theorem.

## Reproduce

```bash
cd search
python3 worst_case.py 10          # a(1..10), about 20 s
clang++ -O3 -std=c++17 -o worst_case worst_case.cpp
./worst_case 15                   # a(1..15), about 2 min; n = 17 needs ~8 GB RAM
rustc -O -C target-cpu=native -o worst_case_check worst_case_check.rs
./worst_case_check table 17       # a(1..17) again, about 80 s on 11 cores, ~7 GB RAM
./worst_case_check decide 18 9    # a(18): no list is wrong at round 9; about 4 min, ~11 GB RAM
clang++ -O2 -std=c++17 -o onepoint_all onepoint_all.cpp
./onepoint_all 345                # the first 345 lines of the results file, a few seconds
./onepoint_all 1125               # every one-point list for n ≤ 1125, about 17 min on 11 cores
```

`./onepoint_all 1125` prints exactly `results/single_point_bounds.txt`.

The Lean file was checked with Lean v4.33.1 against the Mathlib pinned by google-deepmind/formal-conjectures in December 2026 (`lake env lean A152009.lean`, no `sorry`, standard axioms only).

## AI assistance

The programs, the Lean formalization, the note and the draft of the OEIS entry were produced with the assistance of Claude (Anthropic), an AI model, under my direction. Every stated value is checked by the programs in this folder, and the 2n − 1 bound is checked by Lean.
