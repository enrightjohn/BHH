# Axiom / replay audit (2026-12-27)

Toolchain `leanprover/lean4:v4.38.0-rc2`. Scratch files: `/tmp/bhh_verify/audit.lean`, `audit2.lean`.

**Build:** `lake build BHHLean` succeeds (18529 jobs), no "declaration uses sorry" warnings.

**`#print axioms`:** every declaration below depends only on `[propext, Classical.choice, Quot.sound]`.
No `sorryAx`, no other axioms.

| Group | Declarations |
|---|---|
| Main | `bhh_existence`, `bhh_existence_canonical`, `exists_tendsto_expectedTourLength_div_sqrt`, `exists_iid_uniform_sequence` |
| NN | `nnCost_le`, `NNLower.nn_ratio_unbounded`, `NNLower.nn_ratio_log` |
| Concentration | `mcdiarmid_two_sided`, `efronStein`, `variance_le_sum_integral_sq_sub` |
| Geometry/ACL | `euclidTourLength_cells_le`, `tendsto_of_cell_ineq` |
| McDiarmidGeneral | every theorem/lemma in `ProbabilityTheory`, incl. `EfronSteinPi.*` |

**Source grep** (`BHHLean/`, `BHHLean.lean`):
| Pattern | Hits |
|---|---|
| `sorry` | 3, all in doc comments, none in code |
| `admit` | 2, English word in comments |
| `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `@[csimp]`, `maxRecDepth`, `decide :=`, `ofReduceBool`, `opaque`, `maxHeartbeats` | 0 |
| "Classical.choice-free" claims | 0 |

**Kernel replay:** `lean4checker` is not installed (not in `.lake/packages/*` or `~/.elan`), so no
independent replay of `BHHLean.Main` was done. Only the build-time kernel check and the axiom check above apply.
