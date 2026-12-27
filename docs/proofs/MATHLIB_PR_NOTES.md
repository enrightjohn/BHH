# Mathlib PR notes: McDiarmid / bounded differences / Efron-Stein

Checked `.lake/packages/mathlib` (v4.38.0-rc2): no McDiarmid, bounded-differences or Efron-Stein
(only `Probability/Moments/SubGaussian.lean`, `Variance.lean`, Popoviciu `variance_le_sq_of_bounded`).

**What to upstream** (source: `BHHLean/McDiarmidGeneral.lean`, namespace `ProbabilityTheory`, axioms
only propext/choice/Quot.sound, `#lint` clean, `linter.mathlibStandardSet` clean):
- `Mathlib/Probability/Moments/McDiarmid.lean`: `BoundedDiffOn`, `mcdiarmid_pi_hasSubgaussianMGF`,
  `mcdiarmid_pi_upper/lower/two_sided` (+ `_fintype`), `variance_pi_le_of_boundedDiff` (+ `_fintype`).
- `Mathlib/Probability/EfronStein.lean`: `efronStein_pi`, `variance_pi_le_sum_resample`,
  `EfronSteinPi.*` helpers (`S`, `es_main`, ...).
- Small general lemmas for `Mathlib/MeasureTheory/Constructions/Pi` or `.../Integral`:
  `measurePreserving_cons_pi`, `integral_pi_succ'`, `exists_Icc_of_osc`.

**Dependencies still in BHHLean** (must be moved in, not yet upstream-shaped): `BHHLean.BoundedDiff`
and helpers (`integrable_of_bdd`, `integrable_exp_of_bdd`, `measurable_cons`, `slice_mgf`, `slice_bd`,
`tail_bd`; `Concentration.lean`, includes Hoeffding-lemma slice step) and `BHHLean.ES.*`
(`variance_split`, `Amean*`, `Bmom*`, `integral_transport`, `sq_integral_sub_le`; `EfronSteinAux.lean`).

**Open style items**
1. Header has `Authors: TODO`; needs `module` + `public import` form and minimal imports (currently `import Mathlib`).
2. Citation keys `mcdiarmid1989`, `boucheron2013` must be added to `docs/references.bib`.
3. Unify `BoundedDiff` (Fin n, BHHLean) with `BoundedDiffOn` (any Fintype); Fin-n results should be corollaries
   of the `_fintype` ones (today `_fintype` is derived from Fin n via `Fintype.equivFin`).
4. Efron-Stein only for `Fin n`; general-index version and sharper `Var f <= 1/2 sum` for `Fintype` open.
5. Lemma names `mp_*`, `S`, `es_main` should be private or renamed (`measurePreserving_update_prod`, ...).
6. Optionally state tails with `HasSubgaussianMGF` variance proxy `(∑ c i ^ 2) / 4` as `ℝ≥0` consistently, and
   add one-sided `Measure.real` versions with `≥` set-builder as Mathlib prefers.
7. `Concentration.lean` triggers a deprecated `Set.mem_setOf_eq` warning (line 286) and unusedSectionVars; fix before PR.
8. Non-identical McDiarmid is proved directly (induction on `Fin.cons`), not via martingales; PR reviewers may
   ask for a `Martingale`-based Azuma route as alternative.
