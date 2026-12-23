# OEIS work

Sequences I compute for the [OEIS](https://oeis.org/), with the code, data and proofs behind each one.

The OEIS is the reference; this repository is the workbench. Each folder holds one sequence: the entry (as submitted, or as a draft), a plain-language explanation, the programs that produced the terms, and the raw output. Anything I claim in an entry should be reproducible from its folder.

## Entries

| Folder | Sequence | OEIS | Status |
|---|---|---|---|
| [layman-sieve-worst-case](layman-sieve-worst-case/) | Worst-case iterations of Layman's (L)-sieve needed to fix the first n triangular numbers: 1, 3, 5, 5, 7, 7, 7, 7, 7, 9, 9, … | none | draft only; handed over to Wang and Dong ([issue](https://github.com/dongxuelian2/oeis-papers/issues/36)) |

## Conventions

- `entry.txt` is the submission in OEIS internal format. Once the sequence has an A-number, the OEIS version is authoritative and this file is kept for history.
- Terms listed in `%S` are proven. Lower or upper bounds beyond them are labelled as bounds, never as terms.
- Every search writes its raw output to `results/`, so you can check a term without rerunning hours of computation.
- Where AI assistance was used, the folder's README says what it was used for and how the results were checked.

## License

Code is under the Apache License 2.0 (see [LICENSE](LICENSE)). Entry texts follow the OEIS's own [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) terms once submitted.
