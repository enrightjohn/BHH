# D3 adversarial review (independent)

Reviewed: `D3_singular_unbounded.md` against `Dens/{Defs,TVCoupling,AlmostSureGen,VarianceGen,StratifyW,Future}.lean`, `TourGeom.lean`, `CellSubadd.lean`. Paper checks done by hand; no numerics were needed beyond the author's. Nothing found that makes a headline theorem false. Four statement/constant bugs, all fixable.

## Verdicts

| Item | Verdict |
|---|---|
| T_A (compact, any singular part, a.s. and L2) | TRUE (proof valid after fixes F1-F3 below) |
| T_A' (any compact square) | TRUE (translation invariance is NOT new: `euclidTourLength_translate` exists) |
| T_B^- (lower bound, no moment) | TRUE, but the "-> infinity" clause needs `0 < beta` (available: `bhhLower_pos`) |
| T_B (a.s. and L2, moment 2+delta) | TRUE |
| `int sqrt f < infinity` (3.5) | TRUE (counterexample `r^-4/log^2 r` is correct) |
| T_N | TRUE |
| Shell lemma W (`16A + 55 M`) | TRUE (recomputed: connectors `8 sqrt2 * sum 2^k R <= 16 sqrt2 M`, total constant `32+16 sqrt2 = 54.6 <= 55`) |
| C1 (null cover) | TRUE on paper; FALSE as formalized with the existing `cellSet` (F1) |
| C2 | TRUE |
| C3 | TRUE |
| C4 | TRUE with constant 16 instead of 8 (F2) |

## Findings

**F1 (real bug, item 2/5/7.5). Existing `cellSet` is `Ico x Ico` for ALL cells.** Doc 7.5 assumes "last cells closed, existing `cellMap` consistent". It is not: `cellSet m j = Ico(j1/m,(j1+1)/m) x Ico(j2/m,(j2+1)/m)`, so the lines `x=1`, `y=1` lie in no cell. Counterexample to item 2 as formalized: `nu` = uniform on `{1} x [0,1]` (Lebesgue null, `N` = that segment, `nu(S^c)=0`); every `Wc` has `nu((union Wc)^c) = 1 > eps`. Fix: do not reuse `cellSet` for covering. Define `cellIdx m : Pt -> Fin m x Fin m` (`min (floor (m x)) (m-1)` coordinatewise) and `cellSetC m j := cellIdx m ⁻¹' {j} ∩ S` (partition of S, last cells closed, nested for `m=2^k`). State items 2, 3, 4 with `cellSetC`/`cellIdx`. For the coupling use `cellMap`, which lands in the closed cell; so state "same cell" as a distance bound, not set membership (F4).

**F2 (constant, 2.4/item 4).** `E[L(X_D1)+L(Y_D1)+L(X_D2)+L(Y_D2)]`: D1 gives `2*4 sqrt(eps n)`, D2 gives `2*4 sqrt(eps n)`. Total `16 sqrt(eps n)`, not `8`. Then 2.5 reads `[beta int sqrt f - 16 sqrt eps, beta int sqrt f + (2 beta + 16) sqrt eps]`. Harmless. `C(m)` must be made explicit in item 4: `C(m) = 2*(4*card/m + cellSubaddConst*m) + 8 + 8 sqrt2` (use `card <= eps m^2`, or keep `card` in the statement). Check `+ 8 sqrt2`: two merges per direction, each `<= 2 sqrt2`.

**F3 (real gap, 2.3).** `stepMeasure_eq_dens` requires `IsWeight w` (sum `= 1`). The replacement mass has total `s <= 1`, so `nu_eps = f vol + (replacement part)` is NOT a `stepMeasure`. "No case split on s" is not available from the existing lemma. Fix: either (a) `s = 0` (then `mu = dens f`, take `kappa` = diagonal, `h = 0`) and `s > 0` with `w_j = (mu_s(c_j) 1_{c_j in Wc} + mu_s(N\W)/m^2) / s`, `stepMeasure m w = dens (stepFun m w)`, then `nu_eps = f vol + s * stepMeasure`, a short `withDensity` additivity lemma; or (b) prove directly that the pushforward of `(mu_s (x) U)` under `phi` equals `dens h` (one more cell-slice computation, not cheaper). Prefer (a). Add ~150 lines to A3.

**F4 (item 4 faithfulness).** `p.2 ∈ sameCell m p.1` is ill-defined as stated (sameCell undefined; with `Ico` cells `p.2` can sit on the closed edge). State it as `euclidDist p.2 (cellCentre m (cellIdx m p.1)) <= sqrt 2 / (2 m)`, and `p.1 ∈ W` as `cellIdx m p.1 ∈ Wc`. Item 3 (C2) should take the hypothesis in the same distance form (`hy : ∀ i, ∃ c ∈ Wc, euclidDist (y i) (cellCentre m c) <= sqrt 2/(2m)`), which is exactly what `euclidTourLength_cells_le` consumes (its hypothesis `hx`). Also in item 4 add `hmuS`-style a.e. facts only via `h1,h2,hmu,hnu` (they give `p.1,p.2 ∈ S` a.e.; needed for merge distances `<= sqrt2`).

**F5 (item 1).** Add the conclusion `mu.restrict N = mu.singularPart volume` (derivable: `sp(N^c)=0`, `mu_ac(N)=0`), since item 5 needs the law of `X` on `N`. Existence of `N`: `Mathlib` `MutuallySingular sp vol` gives `A` with `sp A = 0`, `vol A^c = 0`; take `N = A^c`. `mu.restrict N^c = vol.withDensity (ofReal (acDens mu))` is true (`rnDeriv_lt_top` a.e., `vol N = 0`). Item 1 as written is faithful.

**F6 (T_B^-, 7.1).** "`L_n/sqrt n -> infinity`" needs `beta > 0`; with `beta = 0` the product `0 * infinity` is ambiguous. Use `bhhLower_pos`. State junk-free (see list). `sqrtInt` is `int_S` and cannot express the Pt integral; do not reuse it.

**F7 (stale doc claims).** Effort table A7: "translation invariance of L is new" is false (`euclidTourLength_translate`, `euclidTourLengthOn_translate` exist). C2 also relies on scale + translate, so strip-in-a-cell is cheap. G2 handles duplicate-0 insertion in 3.1 (`nnDist = 0` when another copy exists), no new duplicate lemma is needed.

## Checked and fine (no change)

- C1 proof: dyadic nesting with `cellIdx` convention; `W_{2^k} ↑ U ∩ S ⊇ N ∩ S`; atoms on boundaries covered once F1 is fixed; area `card/m^2 <= vol U < eps`.
- Coupling: marginal 1 is `mu`; `phi = x` off `N` so `hdiff` holds; marginal 2 density `g = f + h` with `int_S g = (1-s)+s = 1`, `g >= f`, measurable. `mu(S^c)=0` gives `f = 0` a.e. off S, so `dens g` (restricted to S) loses nothing. `s = 1` is fine (`f = 0` a.e., `g = h`).
- C3: `sqrt(a+b) <= sqrt a + sqrt b`, Cauchy-Schwarz over `card <= eps m^2` cells gives `sqrt(eps s)`; `mu_s(N\W) <= eps`.
- C4 pointwise bookkeeping: index sets defined from `X_i` alone (correct; `Y_{D1}` is in the same Wc cells, `Y_{D2}, X_{D2}` in S, `Y_G = X_G`); two G3 merges each direction; `E sqrt|D1| <= sqrt n`, `E sqrt|D2| <= sqrt(n eps)` via AM-GM (needs `kappa{p.1 ∈ N\W} <= eps`). No off-by-one beyond F2. Empty-group cases are the only fiddly part.
- a.s./L2 for T_A: `ae_tendsto_of_expectation_limit_gen`/`tendsto_L2_of_expectation_limit_gen` need only `hmu : mu S^c = 0` and the expectation limit; correct. Existing `tendsto_lawTour_density` needs only `IsDens`, so unbounded `g` on S is fine.
- Measurability of the null set: `N` measurable from `MutuallySingular`; `phi` piecewise on measurable sets; truncation `Y_i = phi(X_i)` keeps iid (`iIndepFun.comp`).
- 3.1: lower bound uses only G1 + G2, no moment. `Y` has law `mu|_{Q_R} + mu(Q_R^c) delta_0`, a.c. density `f 1_{Q_R}`. Upper G3 split valid.
- 3.3/3.4: SLLN step, `M_n/sqrt n -> 0` needs `p > 2` (correct), countable intersection over `R in N`, `m_p(R) -> 0` by dominated convergence; L2 uses Jensen once for `E M^2`; `L <= C sum |X_i|` gives `L^2` integrable. Cross terms fine (`|T_n| <= upper + lower`).
- T_N: `L >= 2 d(X_n, X_1)`, second Borel-Cantelli on independent events `{|X_n| > K sqrt n}`, `sum_n P(|X|^2 > K^2 n) >= E|X|^2/K^2 - 1 = infinity`. Valid for any norm (equivalence).
- Bochner junk: `sqrt f` integrable on S always (`<= sqrt(int f)`), so all S-integrals are genuine; on Pt only under the moment (3.5) or via lintegral.

## Corrected skeleton statements (changes only)

Common: `def cellIdx (m) (x : Pt) : Fin m × Fin m` (clamped floor), `def cellSetC (m) (j) : Set Pt := {x | x ∈ unitSquare ∧ cellIdx m x = j}`, `def inCell (m) (j) (y : Pt) : Prop := euclidDist y (cellCentre m j) ≤ Real.sqrt 2 / (2 * m)`. Lemmas: `cellIdx` measurable, `x ∈ unitSquare → inCell m (cellIdx m x) x`, `cellMap` image satisfies `inCell`, `cellSetC` partition S, nested for `m = 2^k`.

1. `exists_null_split`: add conjunct `mu.restrict N = mu.singularPart volume`.
2. `exists_cells_cover`: replace `cellSet` by `cellSetC`; conclusion `nu ((⋃ c ∈ Wc, cellSetC m c)ᶜ) ≤ ofReal ε`.
3. `euclidTourLength_le_of_mem_cells`: hypothesis `hy : ∀ i, ∃ c ∈ Wc, inCell m c (y i)`; same bound.
4. `abs_lawTour_sub_le_of_null_coupling`: `W := cellIdx m ⁻¹' Wc`; `hcell : ∀ᵐ p ∂kappa, p.1 ∈ N → cellIdx m p.1 ∈ Wc → inCell m (cellIdx m p.1) p.2`; `hrest : kappa {p | p.1 ∈ N ∧ cellIdx m p.1 ∉ Wc} ≤ ofReal ε`; conclusion `|lawTour mu n - lawTour nu n| ≤ 16 * √(n*ε) + (8 * Wc.card / m + 2 * cellSubaddConst * m + 8 + 8 * √2)`.
5. `exists_nullReplace`: expose `N` (`∃ N, MeasurableSet N ∧ volume N = 0 ∧ ...`) and the item-4 hypotheses with that `N`; keep `IsDens g`, `acDens mu ≤ g`, `sqrtInt g ≤ sqrtInt (acDens mu) + √ε + √ε`. Proof must case-split `s = 0` (F3).
6. unchanged (item 6 is faithful, non-vacuous: `bhh_existence` gives `hbeta`).
7. (T_A') state directly: for `mu` with `mu (Metric.closedBall-in-sup-norm 0 R)ᶜ = 0` (`Set.Icc (-R) R ×ˢ Set.Icc (-R) R`), `R>0`, limit `β * ∫ x in Q_R, √(acDens mu x)` (no pushforward density lemma exposed to users; prove via scaling `x ↦ (x+R)/(2R)`).
8. (W) `shell_lemma`: `∀ points x : Fin n → Pt`, `euclidTourLength (out-subtuple) ≤ 16 * A + 55 * M_out` with explicit `A := ∑ k ∈ range K, 2^k * R * √(m_k)` and `A ≤ (1 - 2^(-δ))^(-1/2) * R^(-δ/2) * √(∑_{out} ‖x_i‖^(2+δ))`; state as two lemmas.
9. (T_B^-) `0 < β` hypothesis (or `∃ β, 0<β ∧ ...`); conclusion junk-free: `∀ c : ℝ, ENNReal.ofReal c < ENNReal.ofReal β * ∫⁻ x, ENNReal.ofReal (√(acDens mu x)) → ∀ᵐ ω ∂P, ∀ᶠ n in atTop, c < L_n(ω)/√n`.
10. (T_B) hypotheses `Integrable (fun x => ‖x‖^(2+δ)) mu`, `0<δ`; conclusions `Integrable (fun x => √(acDens mu x))` (volume on Pt), a.s. limit and L2 limit `β * ∫ x, √(acDens mu x)` (genuine integral now).
11. (T_N) `¬ Integrable (‖·‖^2) mu → ∀ K, ∀ᵐ ω, ∃ᶠ n in atTop, K * √n < euclidTourLength (X · ω ∘ Fin.mk n)`.

Effort adjustments: A3 +150 (F3), A1/A2 +100 (cellIdx/cellSetC partition and nesting lemmas), A7 −100 (translation exists).
