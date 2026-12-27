# M1: bounded-differences (McDiarmid) and Efron-Stein

Status: paper proofs, nothing compiled. Mathlib pin: v4.38.0-rc2 (`.lake/packages/mathlib`). Revised after critic review.
Conventions (FROZEN choice): `Ω` measurable space, `μ : Fin n → Measure Ω` with `[∀ i, IsProbabilityMeasure (μ i)]`, `P = Measure.pi μ` on `Fin n → Ω`,
`x^{i←b} = Function.update x i b`, `c : Fin n → ℝ≥0` (cast to ℝ inside `BD`), `E f = ∫ f dP`, `Var f = variance f P`.
Homogeneous type `Fin n → Ω`, varying `μ i`. The iid case is `μ := fun _ => ν` (every statement below specialises by `rfl`; `Measure.pi (fun _ => ν)`).
`f`, `g i` are `Measurable` throughout (no a.e.-measurable versions; see Pitfall 11).

## 1. Statements (to freeze)

**Def BD.** `def BD (f : (Fin n → Ω) → ℝ) (c : Fin n → ℝ≥0) : Prop := ∀ x i b, |f x − f (update x i b)| ≤ c i`.
Equivalent to the two-point form and to the one-sided form `f x − f x^{i←b} ≤ c i` (swap x and x^{i←b}); no separate one-sided McDiarmid.

**T1 (telescoping).** BD f c ⇒ ∀ x y, `|f x − f y| ≤ Σ_{i ∈ {i | x i ≠ y i}} c i` (≤ Σ_i c i). Hence f is bounded when Ω is nonempty.
`lemma BD.abs_sub_le (hf : BD f c) (x y) : |f x - f y| ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), (c i : ℝ)` (classical decidability)
`lemma BD.abs_sub_le_sum : |f x - f y| ≤ ∑ i, (c i : ℝ)`; `lemma BD.exists_bound [Nonempty Ω] : ∃ M, ∀ x, |f x| ≤ M`.

**T2 (McDiarmid, sub-Gaussian MGF form).** f measurable, BD f c ⇒ `f − E f` is sub-Gaussian under P with proxy `v = (Σ c_i²)/4` (Mathlib: `mgf ≤ exp(v t²/2)`), i.e. ∀ t, `E exp(t(f−Ef)) ≤ exp(t² Σ c_i²/8)`.
`theorem mcdiarmid_hasSubgaussianMGF {μ : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μ i)] {f : (Fin n → Ω) → ℝ} {c : Fin n → ℝ≥0} (hf : Measurable f) (hbd : BD f c) :
   HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂Measure.pi μ) ((∑ i, c i ^ 2) / 4) (Measure.pi μ)`  (proxy in ℝ≥0; `= ∑ (c i/2)^2` by `Finset.sum_div`/`div_pow`)

**T3 (McDiarmid tails).** Same hypotheses, `ε ≥ 0`, `S = Σ c_i²`:
 upper `P.real {x | ε ≤ f x − E f} ≤ exp(−2ε²/S)`; lower `P.real {x | ε ≤ E f − f x} ≤ exp(−2ε²/S)`; two-sided `P.real {x | ε ≤ |f x − E f|} ≤ 2 exp(−2ε²/S)`.
Lean `x/0 = 0`: S = 0 gives `exp 0 = 1`, true (weaker than the sharp trivial bound).
`theorem mcdiarmid_upper ... (hε : 0 ≤ ε) : (Measure.pi μ).real {x | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤ Real.exp (-2*ε^2 / ∑ i, (c i:ℝ)^2)` (`_lower`, `_two_sided` as in `Concentration.lean`).

**T4 (Efron-Stein, BOUNDED version; nested form).** f measurable, `∃ M, ∀ x, |f x| ≤ M`:
`Var f ≤ Σ_i ES_i f`, `ES_i f := (1/2) ∫ x, ∫ b, (f x − f x^{i←b})² ∂μ i ∂P`.
`theorem efronStein_bdd [∀ i, IsProbabilityMeasure (μ i)] (hf : Measurable f) (hb : ∃ M, ∀ x, |f x| ≤ M) :
   variance f (Measure.pi μ) ≤ ∑ i, (1/2) * ∫ x, ∫ b, (f x - f (update x i b))^2 ∂μ i ∂Measure.pi μ`
This is the bounded special case of the literature's L² Efron-Stein (Efron-Stein 1981; Steele 1986; BLM Thm 3.1); the L² statement is T4' below.

**E5 (bridge: independent-copy form).** For `resample i p = update p.1 i (p.2 i)` and `P ⊗ P`:
`∫ p, (f p.1 − f (resample i p))² ∂(P.prod P) = ∫ x, ∫ b, (f x − f x^{i←b})² ∂μ i ∂P` (for f bounded measurable, or f ∈ L²; both sides then finite).
Proof: `(x,x') ↦ (x, x' i)` maps `P⊗P` to `P⊗μ i` (`Measure.map_prod_map` + `(measurePreserving_eval μ i)`/`Measure.pi_map_eval`-type marginal, f∘ resample factors through it), then `integral_map` and `integral_prod`.

**T4' (Efron-Stein, L² version, independent-copy form; this is `Concentration.lean`'s `efronStein`).** f measurable, `MemLp f 2 P`:
`Var f ≤ (1/2) Σ_i ∫ p, (f p.1 − f (resample i p))² ∂(P⊗P)`.
Obtained from T4 + E5 for bounded f, then truncation (Section 2.9). `Measurable f` is added to the skeleton's hypotheses (MemLp alone gives only AEStronglyMeasurable).

**T5 (Efron-Stein, comparison form; the form BHH needs).** `μ`, f as in T4 (bounded measurable), and `g : Fin n → (Fin n → Ω) → ℝ` with each `g i` measurable, bounded (`∃ M, ∀ x, |g i x| ≤ M`) and i-free (`∀ x b, g i (update x i b) = g i x`). Then `Var f ≤ Σ_i ∫ (f − g i)² dP`.
`theorem efronStein_comparison [∀ i, IsProbabilityMeasure (μ i)] {f : (Fin n → Ω) → ℝ} (hf : Measurable f) (hfb : ∃ M, ∀ x, |f x| ≤ M)
   {g : Fin n → (Fin n → Ω) → ℝ} (hgm : ∀ i, Measurable (g i)) (hgb : ∀ i, ∃ M, ∀ x, |g i x| ≤ M) (hg : ∀ i x b, g i (update x i b) = g i x) :
   variance f (Measure.pi μ) ≤ ∑ i, ∫ x, (f x - g i x)^2 ∂Measure.pi μ`
(Use: `g i x = L_{n−1}` of the points other than i, which is i-free by construction; f − g i ∈ [0, 2·dist to nearest neighbour].) Without Measurable/bounded the statement is FALSE in Lean (junk integral 0).

**T5' (L² comparison form; what M4 consumes).** Same but `Measurable f`, `MemLp f 2 P`, `∀ i, Measurable (g i)`, `∀ i, MemLp (g i) 2 P`, i-free; same conclusion (named `efronStein` in M4 with `μ` iid; M4's text must add `Measurable f`, `Measurable (g i)`). Proof: truncation, Section 2.9.

**T6 (one-sided Efron-Stein).** f as in T4: `Var f ≤ Σ_i ∫∫ ((f x − f x^{i←b})₊)² ∂μ i ∂P` (same with negative part).
`theorem efronStein_oneSided [∀ i, IsProbabilityMeasure (μ i)] (hf : Measurable f) (hb : ∃ M, ∀ x, |f x| ≤ M) :
   variance f (Measure.pi μ) ≤ ∑ i, ∫ x, ∫ b, (max (f x - f (update x i b)) 0)^2 ∂μ i ∂Measure.pi μ`  (`_neg` with `max (f (update x i b) - f x) 0`).

**T7 (variance under BD).** `theorem variance_le_of_BD [∀ i, IsProbabilityMeasure (μ i)] (hf : Measurable f) (hbd : BD f c) :
   variance f (Measure.pi μ) ≤ (∑ i, (c i : ℝ)^2) / 4`.  (f is bounded by T1; n = 0 gives Var = 0.)

**T8 (non-vacuity / constant sanity, Bernoulli).** Ω = Bool, `μ i = (1/2)(δ_true + δ_false)`, `f x = #{i | x i = true}` (as ℝ), c ≡ 1. Then BD f c, `Var f = n/4` (so T7 is an equality), `E exp(t(f − n/2)) = cosh(t/2)^n ≤ exp(n t²/8)` (T2 with `Σ c²/4 = n/4`), ES_i f = 1/4 for each i (T4 equality). Guards constants and the 1/2 factor.

Remark (honest scope). T2/T3 give an O(1) tail for L_n/√n in BHH (c_i = 2√2, S = 8n, tail exp(−δ²/4) at ε = δ√n), so they do NOT give a.s. convergence; T5/T5' is the BHH-facing API (Var L_n ≤ C). T2/T3 are an independent deliverable (Mathlib lacks McDiarmid; auto-res/lean-rademacher has one, Lean ~4.32, usable as a cross-check). Not in M1: a.e.-measurable variants, Poisson/Poincaré, Bousquet/Kutin refinements.

## 2. Proofs

### 2.1 Common peeling setup
n+1 coordinates, `e := MeasurableEquiv.piFinSuccAbove (fun _ => Ω) 0 : (Fin (n+1) → Ω) ≃ᵐ Ω × (Fin n → Ω)`, `x ↦ (x 0, x ∘ succ)`.
`measurePreserving_piFinSuccAbove μ 0 : MeasurePreserving e (pi μ) ((μ 0).prod (pi (μ ∘ succ)))` (uses `Fin.succAbove_zero`).
Write μ₀ = μ 0, ν = pi(μ∘succ), `F(a,x') = f(Fin.cons a x')` (= f ∘ e.symm), `g(x') = ∫ F(a,x') dμ₀(a)`.
Facts: (i) `F(a, x'^{j←b}) = f((cons a x')^{j.succ←b})` (`Fin.cons_update`); so F, g inherit BD in the x' variables with c ∘ succ,
and in `a` with c 0. (ii) g is measurable (`StronglyMeasurable.integral_prod_right'`/`_left`; also needs joint measurability of `(x,b) ↦ update x i b`, `measurable_update`), bounded if f is.
(iii) `∫ F d(μ₀⊗ν) = ∫ g dν` (`integral_prod_symm`, F integrable as bounded measurable on a probability space).
(iv) |g(x') − g(x'^{j←b})| ≤ ∫|F(a,x') − F(a,x'^{j←b})| dμ₀ ≤ c(j.succ), i.e. BD g (c∘succ).

**General i.** `e_i := MeasurableEquiv.piFinSuccAbove (fun _ => Ω) i`, `x ↦ (x i, x ∘ i.succAbove)`, `measurePreserving_piFinSuccAbove μ i : MeasurePreserving e_i (pi μ) ((μ i).prod (pi (fun j => μ (i.succAbove j))))`; inverse is `Fin.insertNth i a x'` and `update x i b ↔ (b, x')` (`Fin.insertNth_update`/`Fin.update_insertNth`-type lemma; for i = 0, `Fin.succAbove_zero` is rfl and insertNth = cons). Write ν_i for the off-i product, `φ_{x'}(a) = f(insertNth i a x')`. All i-statements below (E3, T5, T6, T7) are done once in `Peel.lean` for general i; only the T4 induction (and T2) use i = 0.

### 2.2 T1
For s : Finset, define y_s = (i ↦ if i∈s then y i else x i). Claim `|f x − f y_s| ≤ Σ_{i∈s, x i ≠ y i} c i`, by `Finset.induction`: y_{insert i s} = (y_s)^{i←y i} for i∉s, so |f x − f y_{insert i s}| ≤ |f x − f y_s| + c i (and if x i = y i then y_{insert i s} = y_s, no cost). Take s = {i | x i ≠ y i}: y_s = y, giving the sharp sum; weaker Σ_i c i follows. Boundedness: fix x₀ (Ω nonempty because μ 0 is a probability measure;
n=0 case is trivial since `Fin 0 → Ω` is a singleton), then |f x| ≤ |f x₀| + Σc.

### 2.3 T2 (route A: direct induction, no martingales)
Claim(n): for all Ω, μ (prob.), measurable f with BD f c: `HasSubgaussianMGF (f − Ef) (Σ_{i<n}(c_i/2)²) P`.
* n = 0: domain `Fin 0 → Ω` is a singleton, `P = Measure.pi_of_empty` is the Dirac mass, so `∫ f dP = f x` for the unique x (`integral_dirac`) and `f − Ef = 0`; use `HasSubgaussianMGF.zero` and congr (`HasSubgaussianMGF.congr`).
* Step n → n+1. By 2.1 it suffices to show `F − ∫F` is sub-Gaussian w.r.t. μ₀⊗ν with proxy (c₀/2)² + v', where v' is the proxy for g−Eg from the IH (applied to g, which is measurable, BD g (c∘succ)); then pull back along e (`HasSubgaussianMGF.of_map` or `congr_identDistrib` with `MeasurePreserving.map_eq`).
  Slice step (Hoeffding). Fix x'. h(a) = F(a,x'). BD gives |h a − h b| ≤ c₀ for all a,b, so with m := ⨅ a, h a (bounded below by h a₀ − c₀) we get `h a ∈ [m, m+c₀]` for all a. Hoeffding (`hasSubgaussianMGF_of_mem_Icc`) on (Ω, μ₀) gives
  `∫ exp(t(h − ∫h)) dμ₀ ≤ exp((c₀/2)² t²/2)` for every t (here ‖(m+c₀)−m‖₊ = c₀). AEMeasurable h from `Measurable.of_uncurry_right`.
  Fubini step. EF = Eg by (iii), so F−EF = (F−g) + (g−Eg) pointwise and
  `E exp(t(F−EF)) = ∫_{x'} exp(t(g−Eg)(x')) ·[∫_a exp(t(F−g)(a,x')) dμ₀] dν ≤ exp((c₀/2)²t²/2) · ∫ exp(t(g−Eg)) dν ≤ exp((c₀/2)²t²/2)·exp(v' t²/2)`.
  Integrability of exp(t(F−EF)) on the product: bounded measurable on a finite measure. Tonelli/Fubini via `integral_prod_symm` (integrand integrable) and `integral_mono`.
  Sum of proxies: `(c₀/2)² + Σ_{j<n}(c_{j+1}/2)² = Σ_{i<n+1}(c_i/2)²` by `Fin.sum_univ_succ`.
Note `HasSubgaussianMGF.add_comp` / `add_compProd` do NOT directly fit: in `add_compProd` the second variable Y : Ω'' → ℝ cannot depend on the conditioning coordinate, whereas our F−g depends on x'. Hence the direct Fubini.

### 2.4 T3
`HasSubgaussianMGF.measure_ge_le` with ε≥0 gives `P.real{ε ≤ X} ≤ exp(−ε²/(2v))`, v = S/4, so exponent = −2ε²/S (if S=0 both sides equal exp 0).
Lower tail: apply upper tail to −f (BD (−f) c; E(−f) = −Ef) or `HasSubgaussianMGF.neg`. Two-sided: `{ε ≤ |X|} ⊆ {ε ≤ X} ∪ {X ≤ −ε}`, `measureReal_union_le`.

### 2.5 T4 (Efron-Stein by peeling)
**E1 (one-dimensional identity).** For h bounded measurable, μ prob.: `Var[h; μ] = (1/2) ∫∫ (h a − h b)² dμ dμ`.
Proof: expand (ha−hb)² = ha²+hb²−2 ha hb; Fubini: ∫∫ = 2∫h² − 2(∫h)² = 2 Var (`variance_eq_sub`/`variance_def'`).
**E2 (total variance on a product).** F bounded measurable on Ω×X, μ₀⊗ν: `Var F = ∫_{x'} Var[F(·,x'); μ₀] dν(x') + Var g`.
Proof: `Var F = ∫ (F − EF)²` (`variance_eq_integral`). Write F−EF = (F−g) + (g−Eg). Expand the square; the cross term `∫∫ (F−g)(g−Eg)` vanishes since ∫_a (F(a,x')−g(x')) dμ₀ = 0 for each x' (Fubini, bounded). The first square term is ∫_{x'} ∫_a (F−g)² = ∫ Var[F(·,x')]; the second is Var g.
**E3 (ES_i as an average variance, any i).** `ES_i f = ∫_{x'} Var[φ_{x'}; μ_i] dν_i(x')`. Proof: transport the outer integral along `e_i` (2.1): x = insertNth i a x', x^{i←b} = insertNth i b x', so `ES_i f = (1/2)∫_{x'}∫_a∫_b (φ_{x'}(a) − φ_{x'}(b))²`, then E1 inside for each x' (φ_{x'} bounded measurable). (Only after integrating over the x_i coordinate does the inner integral become a variance; for fixed x it is not one.)
**E4 (Jensen).** For each j and x', b: `(g x' − g x'^{j←b})² ≤ ∫_a (F(a,x') − F(a,x'^{j←b}))² dμ₀`. (∫h)² ≤ ∫h² since Var ≥ 0.
Hence by Fubini + invariance: `ES_j(g) ≤ ES_{j.succ}(f)` (ES_j(g) w.r.t. ν; the right side integrates over (a,x') ≅ x via e, and update of coordinate j.succ in cons a x' is update of j in x').
**Induction** on n (statement quantified over Ω, μ, f bounded measurable).
n = 0: Var of a function on a singleton space = 0 (`variance_dirac`/ae constant), RHS empty sum.
Step: `Var f = Var F` (`MeasurePreserving.variance_fun_comp`/`variance_map_equiv`) = ES_0 f + Var g (E2,E3) ≤ ES_0 f + Σ_j ES_j g (IH on g, measurable bounded) ≤ ES_0 f + Σ_j ES_{j.succ} f (E4) = Σ_{i : Fin(n+1)} ES_i f (`Fin.sum_univ_succ`).

### 2.6 T5
Fix i and x' (off-i coordinates), φ = φ_{x'}. Let k := g_i(insertNth i a₀ x') for any a₀ (Ω nonempty); since insertNth i a x' = update (insertNth i a₀ x') i a and g_i is i-free, `g_i(insertNth i a x') = k` for all a, so k is a function of x' only. By E3, `ES_i f = ∫_{x'} Var[φ_{x'}; μ_i]`. For each x', `Var[φ] ≤ ∫ (φ − k)² dμ_i` (`variance_sub_const`, then `variance_le_expectation_sq`). Hence `ES_i f ≤ ∫_{x'}∫_a (f − g_i)(insertNth i a x')² dμ_i dν_i = ∫ (f − g_i)² dP` (transport back along `e_i`, `MeasurePreserving.integral_comp'`). Sum over i and apply T4. (One peeling at coordinate i only; no separate resampling-invariance step.)

### 2.7 T6
Δ(x,b) = f x − f x^{i←b}. The map (x,b) ↦ (x^{i←b}, x i) preserves P⊗μ_i (transport along `e_i`: it becomes (a,x',b) ↦ (b,x',a); `Measure.prod_swap`/`measurePreserving_swap` + `Fubini`-commutation) and sends Δ ↦ −Δ. So ∫∫Δ₊² = ∫∫Δ₋², and Δ² = Δ₊²+Δ₋² gives `(1/2)∫∫Δ² = ∫∫Δ₊²`. Apply T4.

### 2.8 T7
T4 plus: ES_i f = ∫ Var_i-slice; each slice takes values in an interval of length c_i (as in the slice step), `variance_le_sq_of_bounded` ⇒ Var ≤ (c_i/2)². Sum.
(Uses E3 at general i from 2.5/2.1; each slice φ_{x'} has range in an interval of length c_i by BD.) Edge: n = 0 gives Var = 0 ≤ 0.

### 2.9 T4', T5' (L² extension by truncation) and E5
E5: see statement in §1; the pair map `(x,x') ↦ (x, x' i)` pushes `P⊗P` to `P⊗μ_i` (marginal of P at coordinate i is μ_i).
Truncation, for T5' (T4' is the case g_i := f's resampling form via E5; or argue identically): let `cl_M(t) = max(−M, min(t, M))`, 1-Lipschitz, `|cl_M| ≤ M`. Then `f_M = cl_M∘f`, `g_i^M = cl_M∘g_i` are measurable, bounded, and `g_i^M` is still i-free. T5 gives `Var f_M ≤ Σ∫(f_M − g_i^M)² ≤ Σ∫(f − g_i)²` (1-Lipschitz; RHS finite as f − g_i ∈ L²). As M → ∞, `f_M → f` pointwise with `|f_M| ≤ |f|` ∈ L², so `∫f_M → ∫f`, `∫f_M² → ∫f²` (dominated convergence), hence `Var f_M → Var f` (`variance_eq_sub`/`variance_def'`); pass to the limit (`le_of_tendsto`). For T4': for f ∈ L², f_M bounded, `ES_i f_M ≤ ES_i f` (1-Lipschitz), nested integrals for f ∈ L² are finite since (a−b)² ≤ 2a²+2b² and resampling preserves P (E5 marginal); T4 for f_M + limit as above. About 100 lines.

## 3. Lean plan (new dir `BHHLean/Concentration/`)

| file / lemma | statement sketch | Mathlib deps | size |
|---|---|---|---|
| `Basic.lean`: `BD`, `BD.abs_sub_le`, `BD.bounded`, `BD.neg`, `BD.comp_succ` (F, g inherit) | T1, 2.1(i),(iv) | `Function.update`, `Finset.induction`, `Fin.cons_update` | 90 |
| `Peel.lean`: `peel_integral`, `peel_measurable`, `integral_resample` | ∫ over P = ∫∫ over μ_i × rest, any i; resampling invariance `∫x∫a φ(x^{i←a}) = ∫φ` | `measurePreserving_piFinSuccAbove`, `MeasurePreserving.integral_comp'`, `integral_prod`, `integral_prod_symm`, `MeasurableEquiv.piFinSuccAbove` | 120 (the plumbing; biggest risk) |
| `Slice.lean`: `slice_subgaussian` | h with ∀a b |h a − h b| ≤ c ⇒ `HasSubgaussianMGF (h − ∫h) ((c/2)^2) μ₀` | `hasSubgaussianMGF_of_mem_Icc`, `Real.sInf`/`iInf`, `Measurable.of_uncurry_right` | 40 |
| `McDiarmid.lean`: `mgf_step`, `mcdiarmid_hasSubgaussianMGF`, `mcdiarmid_upper/lower/two_sided` | T2, T3 | `HasSubgaussianMGF.of_map`, `.measure_ge_le`, `.neg`, `integral_prod_symm`, `integral_mono`, `measureReal_union_le` | 150 |
| `EfronStein.lean`: `variance_eq_half` (E1), `variance_prod_split` (E2), `ES_zero_eq` (E3), `sq_integral_le` (E4), `ES_g_le`, `efronStein` | T4 | `variance_eq_integral`, `variance_eq_sub`, `variance_map_equiv`, `MeasurePreserving.variance_fun_comp`, `Fin.sum_univ_succ` | 250 |
| `EfronStein.lean`: `efronStein_comparison` (T5), `efronStein_oneSided` (T6), `variance_le_of_BD` (T7), T8 Bernoulli sanity | as above | `variance_le_expectation_sq`, `variance_sub_const`, `variance_le_sq_of_bounded`, `Measure.prod_swap` | 150 |

| `EfronStein.lean`: E5 bridge, `efronStein` (T4'), `efronStein'` (T5') via truncation | `integral_map`, `Measure.pi_map_eval`-type marginal, `tendsto_integral_of_dominated_convergence`, `le_of_tendsto` | 150 |

Total ≈ 950 lines (McDiarmid ≈ 300 incl. shared Basic/Peel/Slice, Efron-Stein ≈ 400 more). Estimates are judgment, not measured.
Suggested order: Basic → Peel → Slice → McDiarmid (self-contained, matches scout route A), in parallel EfronStein E1, E2, E4 (pure 1D/product lemmas with no Fin plumbing) → induction.
Dependency for BHH: only T5' (via T5, T4, truncation) is on the critical path; T2/T3 are independent deliverables.

## 4. Pitfalls
1. `Fin.succAbove`/`Fin.cons` rewriting: state everything for constant family `fun _ => Ω`; use `Fin.succAbove_zero`, `Fin.insertNth_zero'`, `Fin.cons_update` to turn `piFinSuccAbove … 0` into `Fin.cons`. Do the plumbing once in `Peel.lean`.
2. `HasSubgaussianMGF` proxy is `ℝ≥0` and Hoeffding's lemma gives `(‖b−a‖₊/2)^2`; keep c : ℝ≥0 and cast carefully. Mathlib's proxy convention is `exp(v t²/2)`: tail is `exp(−ε²/(2v))` with v = Σc²/4.
3. The slice interval must have width c₀ (use iInf `m`, range [m, m+c₀], proxy (c₀/2)²). A point-centred interval h(a₀) ± c₀ has width 2c₀ and proxy c₀², which is 4 times too large (loses a factor 4 in the exponent).
4. Existing `Kernel.HasSubgaussianMGF.add_comp` and Azuma-Hoeffding (`measure_sum_ge_le_of_hasCondSubgaussianMGF`, off-by-one: Y 0 unconditional) do not fit; they need StandardBorelSpace and `condExpKernel` on product spaces. Direct Fubini avoids all of it.
5. Integrability: f measurable + BD ⇒ bounded (needs Ω nonempty; true as μ 0 is a probability measure, n = 0 handled separately). Core T4/T5 are bounded; the L² forms T4'/T5' (what `Concentration.lean`/M4 state) are derived by truncation in 2.9, so they are NOT optional for the skeleton.
6. Measurability of g (parametric integral) and of x ↦ F(a,x) slices: `Measurable.of_uncurry_left/right`, `StronglyMeasurable.integral_prod_left`. Product `P` on `Fin 0 → Ω` is Dirac/`Measure.pi` over empty index (`Measure.pi_of_empty`).
7. `variance f P` is `ℝ` (toReal of evariance); finiteness needs MemLp 2, available from boundedness (`MemLp.of_bound`). `Var f ≤ …` is meaningless if f ∉ L²; hence the bounded hypothesis.
8. Variance is invariant under the measurable equiv `e` (`MeasurePreserving.variance_fun_comp`), which needs `AEMeasurable`.
9. E2 cross-term vanishing needs Fubini on a product of a bounded integrand: `integral_prod_symm` requires `Integrable` on `μ₀.prod ν`; supply via `Integrable.of_bound`.
10. Do not claim McDiarmid yields BHH a.s. convergence (see Remark in §1); keep T5 as the BHH-facing API.
11. Measurability: T4'/T5' need `Measurable f` and `Measurable (g i)`; `MemLp` gives only `AEStronglyMeasurable`, and an i-free g with only a.e. measurability cannot be replaced by a measurable modification without breaking i-freeness (open; not needed since L_n and L_{n-1}∘(drop i) are measurable). Lean's junk-value integral (0 for non-integrable) makes the statements false without these hypotheses.
12. `Concentration.lean` (skeleton) must be aligned to this document before freezing: `μ : Fin n → Measure Ω` (iid via `fun _ => ν`), `efronStein` gets `Measurable f`, `efronStein_comparison` as T5'/T5, proxy `(∑ c i ^ 2)/4` is already consistent.
