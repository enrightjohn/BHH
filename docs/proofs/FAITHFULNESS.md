# Faithfulness review: `bhh_existence`

Verdict: faithful, and I found no trivialising feature. Checked 2026-12-27 against `Defs.lean`, `Main.lean`
and `AlmostSure.lean`. `lake build BHHLean.Main` succeeds. `#print axioms bhh_existence` and
`exists_iid_uniform_sequence` give only `propext`, `Classical.choice`, `Quot.sound`. No code contains `sorry`.

Stated: `∃ β, bhhLower ≤ β ∧ β ≤ 4 ∧ IsBHHConstant β ∧ IsBHHConstantL2 β`. For every probability space and
measurable `X : ℕ → Ω → ℝ×ℝ` that is `iIndepFun` with `P.map (X i) = volume.restrict unitSquare`: (a)
`L(X_0..X_{n-1})/√n → β` a.s., and (b) `∫ (L_n/√n − β)² dP → 0`.

## Checks
- Metric: `Pt = ℝ×ℝ` carries the sup metric, but length uses `euclidDist = √(Δ1²+Δ2²)`, never `dist`.
  `euclidDist_eq_dist_toE` ties it to `EuclideanSpace ℝ (Fin 2)`.
- Tour: `⨅ σ : Perm (Fin n), ∑ i, d (x (σ i)) (x (σ (finRotate n i)))` is a minimum over all Hamiltonian
  cycles. `Perm (Fin n)` is finite and nonempty, so there is no `sInf ∅` junk. Proved: `n=0,1 → 0`, `n=2 → 2d`.
- Measure: `unitSquareMeasure = volume.restrict [0,1]²` and is a probability measure, both proved. `volume` on
  `ℝ×ℝ` is product Lebesgue. Independence is `iIndepFun` over the whole sequence. Sample = `fun i : Fin n => X i ω`.
- β range: `bhhLower = 1/(2√(2π)) = 0.19947…` (`#eval`), so `0.1995 ≤ 0.7124 ≤ 4`. `bhhLower_pos` is proved,
  so β > 0. The upper bound is the explicit `4` (strip bound `L ≤ 4√n+4`), not an existential constant.
- `n = 0` gives `0/0 = 0`, which is irrelevant to limits. The L² Bochner integral could be junk 0 if the
  integrand were non-integrable. It is not: `tendsto_L2_of_expectation_limit` proves integrability (`MemLp`,
  `hI1`) and the bound `2V/n + 2(aₙ/√n − β)²`.
- Universes: the defs quantify `Ω : Type` only. The proof lemmas `ae_tendsto_of_expectation_limit` and
  `tendsto_L2_of_expectation_limit` are `Ω : Type*`, so no gap in the proof. The `Type u` form of the
  definition is not stated. Any iid uniform sequence has law `unitSquareInf` on `ℕ → Pt : Type`, so `Type`
  loses nothing in practice. `IsBHHConstant.canonical` covers that space.
- Non-vacuity: `exists_iid_uniform_sequence` uses the same `unitSquareInf` and `volume.restrict unitSquare` as
  the definition. `IsBHHConstant.canonical` instantiates the definition with exactly those facts. So the
  hypotheses are satisfiable. Hence β is unique (not formally proved) and is the true BHH constant.
- Searched for degenerate definitions, junk-value divisions and unsatisfiable hypotheses. None found.

## NOT claimed
- The value of β. Only `0.1995 ≤ β ≤ 4` is proved.
- Non-uniform densities (no `β∫f^{1/2}`), dimensions other than 2 (no `n^{(d−1)/d}`), other metrics, open paths.
- Rates, CLT or concentration of `L_n`, dependent samples. Only a.s. and L² convergence is claimed.
