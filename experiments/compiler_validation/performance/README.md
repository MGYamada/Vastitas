# v0.1.0 performance verdicts

This directory judges performance records against the declared v0.1.0 budgets
of `config/performance-budgets.toml` (#753). It measures nothing itself.

- `verdict.py` loads and validates the budget table. It judges a bulk workload's
  alternating LLVM and C samples, an absolute workload's phase times, and a
  row's verdicts on every declared host.
- `test_verdict.py` pins the declared budgets, rejects a widened or incomplete
  table, and checks the verdicts at, across and beyond each budget. CI runs it.

A bulk workload passes on a host only when the seeded 95% bootstrap interval of
its median LLVM/C time ratio lies at or below 1.10. Tiny calls are recorded and
never accepted until #875 sets their budget. A row passes only on both hosts.
