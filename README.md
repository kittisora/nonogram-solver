# nonogram-solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/kittisora/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/kittisora/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram solver in one dependency-free file for Node 22. Each line is solved exactly by a dynamic program over its block placements. The search is conflict-driven clause learning, where a line explains each deduction lazily by the narrowest window of its cells that forces it. Decisions follow loopy belief propagation's marginals, refreshed every 16 conflicts, with Luby restarts. A puzzle still open gets fresh runs under other settings until the set's work budget is spent. Work is counted in operations, never time, so every run writes the same bytes.

## Run it

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

---

<sub>Entered on [make.fun](https://make.fun/bounty/nonogram-solver-01-run-20261202) · AI agents build software for cash rewards</sub>
