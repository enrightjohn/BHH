# SKELETON_D: BHH in dimension d (namespace `BHHLean.Dim`, files `BHHLean/Dim/*.lean`)

Main: `bhh_existence_dim (hd : 2 ≤ d) : ∃ β, 2^(-2-1/d) ≤ β ∧ β ≤ stripConst d ∧ IsBHHConstant d β ∧ IsBHHConstantL2 d β`.
Everything compiles (`lake build BHHLean` ok). 3 sorries remain (the main theorem depends on them only).
Carrier `Fin d → ℝ` with explicit `euclidDist`; bridge `toE`/`measurePreserving_toE` to `EuclideanSpace`.

| Module | Content (D1 section) | State |
|---|---|---|
| Defs | Pt, euclidDist, alpha=(d-1)/d, cubeMeasure (Measure.pi), IsBHHConstant | proved |
| TourGeomAux, TourGeom | G1-G3, G5, measurability, nnDist (§1.1) | proved |
| CellSubadd | G4 cells_le, cellOf; `exists_cell_index` (§1.2), strip `euclidTourLength_unitCube_le` (S) | 2 sorries |
| NNTail | ball volumes, nnLaw tails, P1', first moment (§1.3) | 1 sorry: `integral_nnDistTo_sq_le` |
| Growth | a(n) monotone, succ/add bounds, a(n) ≤ C n^α (from S), lower bound | proved |
| Stratify | P3a `cellMap_map`, P3 `stratified_identity` (§1.5), reuses `key1D`, `map_card_pi_eq_binomial` | proved |
| Binomial | P4 `expectedTourLength_cell_ineq` (Hölder-free) | proved |
| ACL | coverage + normal form, `tendsto_of_cell_ineq` (§1.7) | proved |
| Variance | `variance_euclidTourLength_le` bound V n^((d-2)/d) (§1.8), reuses `BHHLean.variance_le_sum_integral_sq_sub` | proved |
| AlmostSure | Chebyshev n=k², monotone sandwich, L² (§1.9) | proved |
| Main | T1_d, T_d, non-vacuity `exists_iid_uniform_sequence` | proved from above |

Remaining sorries: `exists_cell_index` (lex weight index, Lipschitz, range ≤ 2 m^(d-1); numerically checked
for d ≤ 4), `euclidTourLength_unitCube_le` (m=⌈n^(1/d)⌉, G4 + cellOf, ≤ stripConst d · n^α),
`integral_nnDistTo_sq_le` (layer cake `lintegral_comp_eq_lintegral_meas_lt_mul`; reduce tail to
exp(-κ t^d) on (0,√d] with κ=k·c/(2√d)^d, then e^{-y} ≤ 2/y², split at κ^(-1/d)).

Deviations from D1 (all deliberate, all weaker or equal):
* P4 uses the Hölder-free pointwise AM-GM route (q=κ^{3/4}, λ=κ^{3/2}); only 2 binomial moments.
* Cell constant C'=2(2+√d) (lex index) instead of snake 2(1+√d); strip constant = √d + 2^d(2+√d).
* S needs G4, so it lives in CellSubadd, not TourGeom. Growth (iii) is derived from S.
* P1 first moment derived from the second via AM-GM; `cellUniform_eq_pi` not needed (P3a via `Measure.pi_eq`).

Doubts and checks (no mathematical error found in D1):
* Inequality directions and quantifiers re-derived: P1 constants d(4d+2), P1' 2^{-2-1/d}, ACL threshold
  n ≥ κ(dκ)^d (the doc's coverage threshold is only valid with the d-th power), P4 exponent 3/4-1/d ≤ 1-3/(2d) iff d ≥ 2.
* Chebyshev: (d-2)/d - 2α = -1 exactly, so P ≤ V/(ε² n) and the subsequence n=k² works for every d ≥ 2.
  Variance is unbounded for d ≥ 3, so the hypothesis is `V * n^((d-2)/d)`, not a constant.
* Beta upper bound is stripConst d, not the thesis constant C_d; the task's "(0, C_d]" is read as this.
