# Reproduction guide (task T10)

Paper: open `web/index.html` in a browser (no install, no server, works offline; two reader tracks via the buttons at the top).

Contents of this ZIP
- `web/` the paper (HTML, KaTeX, figures, JS exact engine)
- `exploration/` scripts and raw data (`*.csv`), summaries (`*.md`, `summary.json`, `unresolved.csv`)
- `lean/` Lean 4 + Mathlib proofs of the expert-track statements (not needed to read the paper)
- `tests/` JS engine and browser-interface regression tests
- `docs/RESULTS.md` short summary of results and limits

Quick check (about 1 minute, needs Python 3 and Node 18+)
1. `node --test` runs the engine and browser-interface tests.
2. `python exploration/make_summary.py` recomputes the 1/2 table for a<=300 (about 1 minute) and rebuilds `exploration/summary.json`, `web/js/data.js`, `exploration/unresolved.csv` from the stored raw data. The asserts inside must pass and print the totals: 98,925 rows, 98,015 resolved, 910 unresolved.
3. `python exploration/prime_unknown.py check` runs the fast cross-check (10 known pairs + 5 random retry pairs). `python exploration/prime_unknown.py check-all` (about 18 minutes on 12 cores) directly verifies $x_{\mu+\lambda}=x_\mu$ on all 1,714 resolved retry pairs in `prime_unknown_results.csv` plus the 10-pair Brent cross-check.

Full recomputation (hours, 12 cores)
- `python exploration/prime_table.py 45 1000000` (about 50 minutes): 1/p for primes p<=97, a<=45.
- `python exploration/prime_unknown.py 10000000 4800` (about 80 minutes) starts a new timed run in a copy of the repository. It skips pairs already recorded in `prime_unknown_results.csv` and stops starting new pairs at the wall-clock deadline. It appends successes to that CSV and overwrites `prime_unknown_left.csv`. To rebuild the published summary (910 unresolved), run `make_summary.py` with the archived CSVs.
- In a copy of the repository, run `python exploration/half_table.py 1000000 300` (about 1 minute). Rename its output `exploration/half_table.csv` to `exploration/half_table_a300.csv`, replacing the copy's existing file. Then run `python exploration/half_table.py 200000 120` to write the smaller table to `exploration/half_table.csv`.

CSV headers in `exploration/`:

- `prime_table.csv` and `prime_unknown_results.csv` use `p,a,b,case,preperiod,period`. A value of `unknown` in both length columns records that the initial run reached its step limit without finding a repeat.
- `half_table.csv` and `half_table_a300.csv` use `a,b,case,preperiod,period,digits40` with `p=2` fixed.
- `unresolved.csv` uses `p,a,b,case` for all 910 archived unresolved pairs. `prime_unknown_left.csv` uses `p,a,b,case,steps_tried` for the 732 pairs that reached the retry budget.

Row counts must match the design table in the paper (3,957 pairs per prime in `prime_table.csv`).

Lean (optional): install elan, then `cd lean && lake build` (downloads Mathlib; long).
