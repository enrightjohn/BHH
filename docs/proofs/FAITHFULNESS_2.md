# Faithfulness review 2: `Dim.bhh_existence_dim`, `Dens.bhh_density`

Verdict: faithful, no trivialising feature found. Checked 2026-12-27 against `Dim/Defs`, `Dim/Main`,
`Dim/AlmostSure`, `Dens/Defs`, `Dens/Future`, `Dens/UpperDensity`, `Dens/Unconditional`, `Dens/Final`.
`lean` on these files: `#print axioms` of `bhh_existence_dim`, `bhh_density`, `bhh_density_upper_unconditional`,
`exists_iid_dens_sequence`, `bhh_density_unconditional` = `propext, Classical.choice, Quot.sound` only. No real `sorry`.

## Dim (d >= 2)
- Metric: `Pt d = Fin d → ℝ` has the sup metric, but length uses `euclidDist = √(∑ (aᵢ-bᵢ)²)` (never `dist`);
  `euclidDist_eq_dist_toE` ties it to `EuclideanSpace ℝ (Fin d)`. So L2, not sup.
- Tour: `tourLengthWith euclidDist` = `⨅ σ : Perm (Fin n)` of cycle length (finite nonempty index, no junk).
- Measure: `cubeMeasure d = Measure.pi (volume|[0,1])`, equals `volume.restrict (unitCube d)` (proved), probability.
  Hypothesis is `iIndepFun` + `P.map (X i) = volume.restrict (unitCube d)`, same shape as the 2D statement.
- Exponent: `(n:ℝ)^(((d:ℝ)-1)/d)`, cast before dividing; `alpha_pos` for `d ≥ 2`. `n = 0` gives `0/0 = 0`, irrelevant.
- Bounds: `bhhLower d = 2^(-2-1/d) > 0` (so `β = 0` is excluded), `β ≤ stripConst d = √d + 2^d(2+√d)`. The upper
  constant is explicit but crude (about 15 at `d = 2`). The L² integral is not junk: integrability is proved (`hI1`, `MemLp`).
- Non-vacuity: `exists_iid_uniform_sequence` (canonical `cubeInf d` on `ℕ → Pt d`); `IsBHHConstant.canonical` uses it.

## Dens
- `IsDens f`: measurable, `f ≥ 0`, `IntegrableOn f S`, `∫_S f = 1`. Satisfiable (`isDens_one`; `dens 1 = unitSquareMeasure`).
- `dens f = (volume|_S).withDensity (ofReal ∘ f)` is a probability measure (`IsDens.isProbabilityMeasure`) and
  `dens f Sᶜ = 0`. `f` outside `S` is irrelevant by construction.
- `sqrtInt f = ∫_S √f` is a genuine Bochner integral: `integrableOn_sqrt` (`√f ≤ 1+f`), `0 ≤ sqrtInt f ≤ 1`.
- `bhh_density`: a.s. and L² convergence of `L_n/√n` to `β·sqrtInt f`. L² integrand integrability is proved
  (`memLp_euclidTourLength_gen`, `hI1`), so no junk `0`. The limsup upper theorem is not junk either: the sequence is in
  `[0, 8]` a.s. (strip bound), so `Filter.limsup` is genuine; `LimsupLE` forms are also given.
- Laws exist: `exists_iid_dens_sequence` builds `densInf f = infinitePi (dens f)` with the iid and marginal facts.
- `bhh_density` takes the 2D limit `E L_n/√n → β` as hypothesis. It is discharged by
  `exists_tendsto_expectedTourLength_div_sqrt` (hbeta is satisfiable, `β ∈ [bhhLower,4]`).
  `Dens/Final.lean` states this as `bhh_density_unconditional` (compiles, but see concerns).

## NOT claimed
- Singular or atomic parts: laws not absolutely continuous w.r.t. Lebesgue measure (no `β∫f^{1/2}` there).
- Support outside the unit square: every `dens f` is carried by `S`; no general domains or `ℝ²` densities.
- Densities in dimension `d ≥ 3` (Dens is 2D only; Dim is uniform only). Exact value of `β`. Rates, CLT, dependent samples.
- Dim `β_d` at `d = 2` is not formally identified with the 2D `β` (both are the same limit, not proved as such).

## Concerns
1. `Dens/Final.lean` is not imported by `BHHLean.lean` (so `lake build` skips it) and ends with `#print axioms` lines.
2. `Dens/Future.lean` header still says "`sorry`-ed STATEMENT": stale, the file is fully proved. Fix the docstring.
3. `IsBHHConstant` quantifies `Ω : Type` (not `Type*`); harmless since the canonical space lies in `Type`.
