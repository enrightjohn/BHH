# How this was made

Written by John Enright with Claude (Anthropic) as an AI coding assistant, in a swarm workflow:
1. Paper proof and an independent critic review first; statements frozen in a Lean skeleton (`sorry` bodies).
2. A separate statement review checks every skeleton statement for truth, edge cases and vacuity.
3. Parallel provers (two competing attempts per module), a merge step and a critic; repair rounds on failure.
4. Human-run checks after each run: full `lake build`, `#print axioms`, a `sorry` scan.
5. Independent kernel checks: a core-only replay and the toolchain `leanchecker` (`docs/proofs/KERNEL_REPLAY.md`).

Theorem statements are the trust surface: read them, not the proofs. Faithfulness was checked by review, not by a
formal specification (`docs/proofs/FAITHFULNESS*.md`). Nearly all proofs were written by the AI and checked by Lean.
