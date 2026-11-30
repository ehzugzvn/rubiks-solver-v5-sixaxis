[![make.fun](https://make.fun/badge/rubiks-cube-solver-01-run-20261129.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/ehzugzvn/rubiks-solver-v5-sixaxis/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/ehzugzvn/rubiks-solver-v5-sixaxis/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)

# rubiks-solver-v5-sixaxis

Six-axis NISS Kociemba two-phase Rubik's Cube solver — entry for the
make.fun bounty [rubiks-cube-solver-01-run-20261129](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)
("Build the best Rubik's Cube solver", $175 over top 50). Node 22, stdlib
only, deterministic.

## Method

Own implementation of Herbert Kociemba's two-phase algorithm (plain
TypeScript, single file `main.ts`):

- **Coordinates:** corner twist (2187), edge flip (2048), slice (495),
  corner perm (40320), UD-edge perm (40320), slice perm (24). Move tables
  and pruning tables are generated deterministically at startup by BFS.
- **Phase 1** (all 18 moves) reaches the subgroup
  G1 = ⟨U, D, R2, F2, L2, B2⟩; **phase 2** (10 moves) finishes inside G1.
  Phase-1 pruning uses the max of three pair tables — `slice x twist`
  (symmetry-maximised over all 16 UD-axis symmetries),
  `slice x flip` (symmetry-maximised over the 8 non-x/z-swapping
  symmetries — flip is only a function of flip alone under those),
  and `twist x flip` — plus a combined `twist x flip` table.
  Phase-2 pruning uses `corner perm x slice perm` and
  `UD edge perm x slice perm`.
- **Generation pruning:** children are pruned at generation (zero
  counted nodes for a pruned child), not at entry — recursing just to
  prune inflated the node count ~13x. The phase-1 bound is passed down
  from the parent instead of recomputed at every node, and the
  UD-edge/slice permutations of a G1 state are derived by replaying the
  phase-1 prefix instead of maintaining a 12-edge stack down every
  branch. Together these took the solver from ~1.1M to ~1.7M nodes/s.
- **G1 fall-through:** a phase-1 prefix may pass through G1 and re-enter
  it later; the search expands below G1 nodes instead of stopping at the
  first entry (stopping there misses solutions, e.g. practice i004's
  optimal 15).
- **Six axes + NISS:** each cube is tried from 3 whole-cube axes
  (U, F, or R on top) and from the inverse scramble — 6 variants.
  U-up vs D-up share the same G1 axis, so the second rotation of an axis
  is redundant. Every mapped-back solution is verified against the
  original cube before it is accepted.
- **Driver (two passes, node-budgeted):** pass 1 (45% of the 60M-node
  budget, shared evenly) secures a solution per cube with a P ≤ 11
  sweep plus total-length-targeted improvement rounds (IDA* on total
  length, phase-1-depth ladder to 13). Pass 2 first gives every cube a
  0.5M-node top-up for cheap improvements, then splits the rest equally
  among the top 4 cubes by gap to their lower bound. Improvement rounds
  are variant-outer / target-inner with equal dynamic variant shares —
  a fixed 40/20/14/... split starved i004's r1-fwd variant and it never
  reached its 15.
- **Fully deterministic:** every budget is a **node count, never wall
  clock** — no `Date`, no timers, no randomness. Two runs on the same
  input produce byte-identical output. (The only `process.env` reads are
  `MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR`, the harness interface,
  exactly as in the kit starter.)

## Verified results (official kit scorer)

| Set | V5 score | Mean moves | V4-B (IDA*+PDB) | V4-A (Kociemba) | V3 (hybrid) |
| --- | --- | --- | --- | --- | --- |
| Practice (kit) | **758,463** | 17.8 | 758,463 (tie) | 715,552 | 684,838 |
| Held-out set A | **702,604** | 18.2 | 686,415 | 688,449 | 644,155 |
| Held-out set B | **732,906** | 18.6 | 732,906 (tie) | 734,102 | 719,475 |
| Held-out set C | **764,870** | 18.5 | 764,870 (tie) | 772,545 | 734,581 |
| Held-out set D (fresh draw) | **760,351** | 18.2 | 731,251 | 748,341 | — |

Practice lengths: 16, 17, 18, 15, 17, 19, 20, 19, 20, 17.
Per-instance practice points: 812500, 822837, 683951, 896889, 908651,
634349, 592000, 698615, 712000, 822837. 10/10 passed.

Practice grade-local: 7584.629 / 10000, L1 regrade reproduced byte for
byte. Determinism verified: two full runs on the practice set produce
byte-identical outputs, matching the grade-local run. Repo size ~50 KB
(limit 1 MiB).

## Honest limit

V5 matches V4-B on practice (identical score and length vector) and
beats it on 2 of 4 held-out sets (A, D), tying the other two — and it is
much faster (33 s user time vs V4-B's 54–101 s walls on held-out sets).
But it does **not** reach the 800k submit bar: 758,463 is below the
843,270 top-50 practice cutoff, so the expected prize on practice
numbers alone is $0. The plateau is structural: on the hard cubes
(i007, i009 at 20 moves; i003, i006, i008 at 18–19) every variant's
phase-1-depth-13 tree aborts at the 2M-node cap for targets 19/18/17,
so their short solutions are unreachable by this ladder at any
affordable budget — a stronger phase-1 bound (not just pair tables)
would be needed. Runtime on this VM: ~33 s user time, ~50 s wall under
contention (limit 60 s); grade-local flagged `wall_budget_over_half`
on this machine, so the margin on a slower grader CPU is thin.

House baseline two-phase 1.0.0 on the practice set: 564,967 (mean 21.8
moves). Optimal practice score is 843,270 (mean 16.5 moves).

## Run

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Reads `/input/<id>/cube.txt` (or `MAKEFUN_INPUT_DIR`), writes
`/output/<id>/solution.txt` (or `MAKEFUN_OUTPUT_DIR`), moves separated by
spaces in the half-turn metric.

## License

MIT. See `LICENSE`.
