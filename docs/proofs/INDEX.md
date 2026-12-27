# BHHLean proof index (2026-12-27)

Status 2026-12-27 (incl. independent beta bounds 5/8 <= beta <= (4/3)^(1/4)): all tracks proved in Lean, 0 sorry (uniform BHH, dimension d, densities on the square, random MST, Steiner, one-sided rates and lower tail, measures with a singular part, unbounded support under a `2+delta` moment, necessity of a finite second moment); std axioms only; core-only kernel replay passed ([KERNEL_REPLAY.md](KERNEL_REPLAY.md)); toolchain `leanchecker` passed on commit 2f5fffd (all tracks). Lean sizes below are the original estimates.

| M | Statement (see file for exact text) | Lean size | Depends on |
|---|---|---|---|
| M1 [M1_concentration.md](M1_concentration.md) | McDiarmid (T2/T3, sub-Gaussian MGF + tails), Efron-Stein bounded (T4), comparison form (T5, the BHH-facing one), one-sided (T6), `Var <= sum c^2/4` (T7), Bernoulli sanity (T8) | ~950 (McDiarmid ~300, ES ~400, rest ~250) | Mathlib only |
| M2 [M2_nearest_neighbor.md](M2_nearest_neighbor.md) | RSL: NN tour <= (1/2)(ceil(log2 n)+1) * tour, any tour, any pseudometric (T1); NN order exists (T0); layered-ring lower-bound family (T2a unbounded ratio; T2b log growth optional) | T1+T0 500-800; T2a 400-600; T2b +200 | none (no measure theory) |
| M3 [M3_geometry.md](M3_geometry.md) | Unit-square tour geometry: scaling, removal, insertion, merge, strip bound, cell subadditivity, quasi-Lipschitz, packing `sum r_i^2 <= 8`, `sum Delta_i^2 <= 32` (G0-G8) | Route B 800-1000 (+400-600 for sharp strip) | prior-art defs |
| M4 [M4_BHH_existence.md](M4_BHH_existence.md) | BHH: `L_n/sqrt n -> beta` a.s. and in L^2, for iid uniform points on the unit square | 3000-5000 | M1 (T5), M3 (G1-G5, G7) |

## Corrections provers MUST follow
Global
- Freeze nested integrals with explicit parentheses: `∂(μ i) ∂(Measure.pi μ)`.
- Use `Fintype`-indexed tours: define `L` on any `ι → E` (or give a reindex lemma `L (x ∘ e) = L x`); M4's `{i // c i = j}` tuples do not typecheck against `Fin n → E2`.
- Points in `EuclideanSpace ℝ (Fin 2)` (or `Pt` with explicit `euclidDist`); `ℝ × ℝ` has the sup metric. Bridge lemmas exist in `Defs.lean`.
- Use `tourLen` defined as the `Fin` sum `∑ i, d (t i) (t (finRotate n i))`, not zip/rotate lists.

M1
- T5'/T4' (L2 truncation) and E5 are NOT on the BHH critical path; do not build them first. M4 uses bounded T5 with `Measurable` hypotheses.
- Drop `[Nonempty Ω]` from `BD.exists_bound`.
- Names: use `variance_eq_sub` (not `variance_def'`), `MeasureTheory.measurePreserving_eval` (not `Measure.pi_map_eval`); check `Fin.succAbove_zero` is `rfl` before relying on it.
- Skeleton `Concentration.lean` must be realigned: `μ : Fin n → Measure Ω`, `c : Fin n → ℝ≥0`, `Measurable f` in ES; add or drop `variance_le_sum_resample`.
- If truncation is ever done, do it in product form (P⊗P), not nested integrals.
- T8 add: for `g i x = ∫ f (update x i b) dμ_i`, T5 is an equality (tightness test).
- The BHH remark `c_i = 2√2` is valid but not sharp (observed max 1.74).

M2
- T2b: write `(1/(2+δ) − o(1)) log2 n`, NOT `1/2`; the `1/4` (k = ⌊m/4⌋) claim is fine. Sharp 1/2 needs Pritchard App. B (not covered).
- Fix typing of `IsNN`: use `∀ i j (h : i.1+1 < n), i < j → d (c i) (c ⟨i+1,h⟩) ≤ d (c i) (c j)` or ℕ-indexed `c` with `Set.BijOn`.
- State L3 without the superfluous hypotheses (`w ≥ 0`, `2|Small| ≤ m`).
- `cycLen_sublist_le`: expect 150-250 lines (head deletion, rotation invariance, internal deletion), or port O'Keefe's lemma.
- Layer facts (`L_i ⊆ L_{i+1}`, `|L_{i+1}| ≤ 1+(|L_i|−1)(m+1)`, ring distance = gap since gap ≥ 2 forces gap ≤ N/2) must be written out before Lean. Pritchard's printed `L_{i+1} ⊆ L_i` is a typo.
- Prove T1 per tour; OPT version is a corollary.

M3
- Freeze strip bound as `4√n + 4` (Route B, prior art), and G6 as `4√|q| + 4 + 2√2`; the `2√n + 7/2` constants hold only if optional Route A is done. Few's `√(2n)+7/4` is NOT reproduced (naive boustrophedon hits ~1.98√n).
- G8 remark fix: observed max of `∑Δ²` is 16 at n=2 (not 10); 32 is loose by 2x.
- Id clash with M4: M3 `G4/G5` (strip/cells) vs M4 `G4/G5` (cells/lower bound). Rename M4's to `H4/H5` (cells, `L ≥ ∑ r_i`). Add lower bound `L(x) ≥ ∑ nnDist(x_i)` (n ≥ 2) and measurability/continuity of `L` plus i-freeness of `x ↦ L(x ∘ succAbove i)` to M3.
- G0 scaling: prove via `cycleLength (s*x) = s*cycleLength x` and `Real.mul_iInf_of_nonneg`, not `tourLength_map_le`.
- Freeze G7 for all n (C = 8); G5 with `C = 2(1+√2)`. Add `tourOn x (s : Finset ι)` with bridge to `subTourLength`.

M4
- ES must be applied on `E = ↥S` (unit square subtype) with `μ` the restricted measure, or with a.e.-bounds: `L` is bounded only by `n√2` on `S^n`. Add a lemma lifting `E2`-valued iid `X_i` with law `U` to `S`-valued.
- State `bhh` universe-polymorphically (`Ω : Type u`); `β` independent of Ω.
- Fix names: `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp` / `PiLp.volume_preserving_toLp`.
- Define before freezing: `a n := ∫ L ∂(Measure.pi fun _ : Fin n => U)`, `centre`, `uniformFin`, `Phi`, and say T2 is `variance L (Measure.pi _) ≤ 8 C_d²` (n ≥ 2).
- Constants: take `C_d² = 6`, `C_1 = 2C_d`, `C_2 = 4C_d`, `C_bhh = 10`.
- P1: use the inscribed quarter-square (area r²/2, no π); `c_0` may use ball ⊂ square (4r²) and change the lower bound constant accordingly; freeze one choice.
- ACL: cast `(κ:ℝ)^(1/4:ℝ)`; no `a ≥ 0` hypothesis needed.
- P3 needs: for fixed J the `Z_i, i ∈ I_j` are iid U (independence + finite conditioning); P3a (coupling) is its own large item.
- ES induction note: step uses `E_0 g_i` (independent of x_i) plus Jensen.
