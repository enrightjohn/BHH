# SKELETON_M: random Euclidean MST `M_n/sqrt n -> beta` (namespace `BHHLean`, `BHHLean/RandMST/*.lean`)

Main: `randMST : ∃ β, 1/4 ≤ β ∧ β ≤ 4 ∧ IsMSTConstant β ∧ IsMSTConstantL2 β ∧ ∀ βT, IsBHHConstant βT → βT/2 ≤ β ∧ β ≤ βT`
(`RandMST/Main.lean`). Same quantification as `IsBHHConstant`/`IsBHHConstantL2` (all `Ω : Type`, iid uniform `X`),
functional `mstE x = mstWeight (toE ∘ x)` (tree-based `MST.lean`). Plan: `R1_rand_mst.md`. One line
`import BHHLean.RandMST.Main` appended to `BHHLean.lean`. 20 sorries in 8 files; `lake build BHHLean` passes.

| Module | Content (R1 section) | State |
|---|---|---|
| Defs | `edgeLen`, `IsConnEdges`, `mstOn` (min over connected edge sets), `mstE`, glue `mstE ≤ OPT ≤ 2 mstE`, `≤ n√2` | M0 bridge `mstOn_eq_mstE`, reindex, smul, translate, measurability sorry |
| Link | L-merge `mstOn_sum_le`, insertion `mstE ≤ mstE_{-j} + d_j` | 2 sorry |
| Cone | `card_le_eight_of_pair` (via `cone_same_class`) | proved |
| Delete | L-deg `deg_pair`, `card_posNbrs_le_eight` (proved), L-del `mstE_succAbove_le_add` (HARD), `abs_mstE_sub_le`, `abs_mstE_succ_sub_le` (proved) | 2 sorry |
| Var | `memLp_mstE`, `variance_mstE_le` (Efron-Stein, `∃ V`) | proved |
| Cells | L-cell `mstOn_cells_le`, constant `1+√2` | 1 sorry |
| Growth | `expectedMST`, `a 0 = a 1 = 0`, `≤ C₂√n`, `≥ (c₀/2)√n`, Lipschitz glue | increments, `abs_sub_le_of_succ_le` sorry |
| Strat | P3 for `mstOn` (copy-modify of `Stratify`) | 6 sorry |
| Binom | `integral_binomial_le_of_lipschitz`; `expectedMST_cell_ineq` (hcell for ACL) proved from it | 1 sorry |
| Half | `nnSum_le_two_mul_mstE` (MST ≥ N/2), `quarter_le_of_tendsto` proved | 1 sorry (optional chunk) |
| AS | a.s. and `L²` assembly (Chebyshev along k², blocks, sandwich) | proved |
| Main | defs, ACL application, `randMST`, TSP comparison, uniqueness | proved from above |

## Deliberate choices
* Degree bound `|N| ≤ 8` (trig-free, `cone_same_class`), so deletion constant `K = 8` (paper 6). Plain NN distance `nnDist`, not the Clark-Evans second neighbour.
* `IsConnEdges` is `Preconnected` (vacuous for empty `ι`), so `mstOn` of at most one point is `0` with no case split.
* `variance_mstE_le` is `∃ V` (P1 constant `C` is existential in `integral_nnDistTo_sq_le`); `E (D^l)^2 ≤ C/l` likewise.
* `1/4 ≤ β` needs the optional `Half` chunk; without it ACL gives `c₀/2`. `β ≤ β_TSP` and `β_TSP/2 ≤ β` are proved along the canonical sequence.
* Statements `mstE_le_add_nnDist`, `mstE_succAbove_le_add` are for all `m` (`m = 0` trivial).

## Difficulty (honest)
Hard: `Delete` L-del (`F'` hub construction on `Fin (m+1)`, `Sym2`/`succAbove` plumbing, ~450), `Strat` (~400, copy-modify), `Defs` M0 + reindexing (~300).
Medium: `Cells` (~250), `Binom` binomial lemma (~200), `Link`, `Growth` increments + analysis lemma (~200). Easy: `Half` core (~80).
Total remaining ~2.0-2.4k lines.

## Doubts
* `R1_rand_mst.md` calls `mstE` an existing def of `MST.lean`; it is not, so `mstE` is defined in `Defs`.
* M0 for `n = 0, 1` relies on `mstWeight` being `0` there (empty/trivial tree index); to be checked in Lean.
* L-del upper half for ties/duplicates: split on `d_j = 0` before counting (R1 pitfall 3).

**Status 2026-12-27:** all 20 sorries proved (swarm, round 1); `randMST` depends only on propext/Classical.choice/Quot.sound.
