# AUDIT 3: statement drift and faithfulness, tracks Tail, ClarkEvans, DimDens, PriorArt

Verdict: **faithful, no trivialisation, no junk-value exploit in any headline.** Checked 2026-12-27 at HEAD `5e970c5`.
`lake env lean` on `#print axioms` for all 8 headlines: `propext, Classical.choice, Quot.sound` only. No real `sorry`.

## Drift method
All four tracks first appear in the single commit `5e970c5`, already sorry-free. No sorry-signature to diff, so
SKELETON_T/C/X prose was compared with HEAD instead: names, hypotheses, constants and quantifier order all match
(`C = 11`, `Var <= 3600`, `7 D_j`, `nnSum` over `iInf`, `bhh_density_dim` shape). No silent weakening found.

## Per headline
- `Tail.tail_exp`: `C` is chosen before `mu, n, t`; `n >= 2`, `t >= 0`; two-sided, real measure of a probability measure.
  Centre is the true mean `∫ L`. Not vacuous for `t > C log C` (about 26); small `t` is trivially `<= 1`. Sub-exponential, not Gaussian (stated).
- `Tail.tsum_prob_dev_lt_top`: ENNReal `tsum` of `pi mu` of the open deviation set, `eps > 0`. Terms are probabilities, so `< top` is a real
  statement (a constant sequence would give `top`). `n = 0` term is `<= 1`, irrelevant. `hbeta` is a hypothesis, discharged for uniform and every
  density in `Tail.Instances`, so it is satisfiable and used.
- `Tail.ae_tendsto_array`: array `X n : Omega -> (Fin n -> Pt)`, `Measurable`, `P.map (X n) = pi mu`; satisfiable (product space). No
  independence or nesting needed (first Borel-Cantelli); that is correct, not a loophole. Stronger than `IsBHHConstant` (no iid in `n`).
- `ClarkEvans.clarkEvans`: `nnSum = ∑ i, ⨅ j : {j // j ≠ i}, euclidDist`. For `n >= 2` the index is finite, nonempty, bounded below, so `iInf` is the
  true minimum (index-based, ties and duplicates give 0, correct). `n <= 1`: empty `iInf` is 0 in `ℝ`, junk only at `n = 0, 1`, irrelevant to limits.
  Constant 1/2 is right (Poisson `E d = 1/(2 sqrt rho)`, `rho = n`). Quantifier shape copies `IsBHHConstant` (`Omega : Type`, iid uniform).
  L2 form uses `∫ (...)^2`, junk 0 if non-integrable, but `nnSum <= n sqrt 2` a.e., so integrable; no trivialisation.
- `clarkEvansConstant_unique`: uses `exists_iid_uniform_sequence`, so hypotheses are inhabited; uniqueness is real.
- `DimDens.bhh_density_dim`: `IsDensD` = measurable, nonneg everywhere, integrable on cube, `∫ = 1` (satisfiable: `isDensD_one`). `Pt d = Fin d -> ℝ` has the
  sup metric, but length uses the explicit `Dim.euclidDist = sqrt(∑ (a_i-b_i)^2)` (tied to `EuclideanSpace` by `euclidDist_eq_dist_toE`), so L2, not sup.
  `alpha = ((d:ℝ)-1)/d` cast first; `hd : 2 <= d` makes `alpha > 0`, so `0^alpha = 0` (no `0^0` junk) and `f^alpha` is integrable on the cube.
  `powInt d f` integrates over the cube with real rpow; `f >= 0` makes it genuine. Conclusion pairs a.s. and L2 and also
  carries `beta > 0`, `bhhLower <= beta <= stripConst`, uniform `IsBHHConstant`/`L2`, `powInt 1 = 1`: no trivial way to satisfy.
- `bhh_density_dim_nonvacuous`: gives `isDensD_one`, `densD 1 = cubeMeasure`, and an iid sequence of law `densD d f` for every density. Adequate.
- `PriorArt.bhh_bounds_of_prior_art`: hypothesis form, only transports a claimed numeric interval; honest in its docstring. Content is just `bhh_existence`.

## Concerns (none blocking)
1. PriorArt: interval `[0.650928770, 0.8549326]` and "definitionally the same statement" come from an external repo, commit NOT pinned, nothing
   copied; cannot be verified here. Keep it labelled as an unverified hypothesis; do not cite it as a proved bound.
2. Stale text: `Tail/Tail.lean:10` and `Tail/Moments.lean:16` still say "bodies are `sorry`"; SKELETON_T/C/X give 16/25/51 sorries; `INDEX.md:3` says
   "nothing proved in Lean yet"; README/GUIDE do not list Tail, ClarkEvans, DimDens, PriorArt. Docs only; code is unaffected.
3. `Omega : Type` (universe 0) in all `Is*Constant`-style statements, same convention as the 2D result; `ae_tendsto_array` is `Type*`.
4. No `d = 2` bridge between `DimDens` (`Fin d -> ℝ`) and `Dens` (`ℝ × ℝ`); documented as not covered.
5. Tail is `exp(-t/C)` only; a Gaussian claim in the thesis would need new work and approval.
