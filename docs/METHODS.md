# Methods

Written by John Enright with Claude. Process:
1. Paper proof and an independent critic review first; statements frozen in a Lean skeleton (`sorry` bodies).
2. A separate statement review checks every skeleton statement for truth, edge cases and vacuity.
3. Parallel provers (two competing attempts per module), a merge step and a critic; repair rounds on failure.
4. Human-run checks after each run: full `lake build`, `#print axioms`, a `sorry` scan.
5. Independent kernel checks: a core-only replay and the toolchain `leanchecker` (`docs/audit/KERNEL_REPLAY.md`).

## Agent roles

A coordinating agent (Claude Code) wrote each stage as a short workflow script and launched it. Each script fanned work out to subagents and collected their reports. Roughly 430 subagents ran in the main overnight session, up to about 70 active in the same ten minutes. All were Claude Sonnet 5.5.

| Role | What it did |
|---|---|
| Paper author, critic | Wrote the paper proof of each milestone; an independent critic reviewed it. |
| Scout | Looked for prior art, reusable Mathlib lemmas and literature before work started. |
| Skeleton writer, statement reviewer | Wrote the Lean statements with `sorry` bodies; a separate reviewer checked each for truth, edge cases and vacuity. |
| Prover A and B | Two independent attempts at the same module, each in a scratch copy of the file. |
| Merge judge | Combined the attempts into the live file using targeted edits only, never overwriting a whole file. |
| Critic | Reviewed the merged result against the frozen statement and the paper proof, up to three repair rounds. |
| Cheerleader | Used only on modules that were stuck: a low-effort agent that read the critic's findings and the file and suggested fresh approaches. |
| Auditors | Kernel replay, axiom check, hygiene, drift and faithfulness audits at the end. |

Rules for provers: statements are frozen, and upstream statements are assumed, not reproved. A prover that finds a statement false reports it, with a proposed correction, instead of quietly changing it.

To judge the results, read the theorem statements rather than the proofs. Faithfulness was checked by review, not by a
formal specification (`docs/audit/FAITHFULNESS*.md`). Nearly all proofs were written by the AI and checked by Lean.
