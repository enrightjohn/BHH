# Methods

Written by John Enright with Claude. Process:
1. Paper proof and an independent critic review first; statements frozen in a Lean skeleton (`sorry` bodies).
2. A separate statement review checks every skeleton statement for truth, edge cases and vacuity.
3. Parallel provers (two competing attempts per module), a merge step and a critic; repair rounds on failure.
4. Human-run checks after each run: full `lake build`, `#print axioms`, a `sorry` scan.
5. Independent kernel checks: a core-only replay and the toolchain `leanchecker` (`docs/audit/KERNEL_REPLAY.md`).

To judge the results, read the theorem statements rather than the proofs. Faithfulness was checked by review, not by a
formal specification (`docs/audit/FAITHFULNESS*.md`). Nearly all proofs were written by the AI and checked by Lean.
