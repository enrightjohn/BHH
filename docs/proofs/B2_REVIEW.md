# B2 adversarial review (strip expectation route)

Reviewed: `B2_strip_expectation.md` (all sections), `B2_checks/*.py` (read, not reused). Independent checks: `/tmp/b2rev/rev.py`, `/tmp/b2rev/fin.py` (own code, `python3 -I`, numpy only). No Lean written, proof doc not edited.

## Verdict: the proof is correct. No FALSE claim found. Constants confirmed: `2/sqrt 3 = 1.1547` (L1) and `(4/3)^(1/4) = 1.074570` (Jensen/CS). Three FIXABLE presentation or Lean-plan points below, none mathematical.

## 1. Deterministic lemma D and the combinatorics: TRUE

* Walk bounds the real tour: TRUE. Virtual points `S_j, E_j` lie in the unit square, the augmented walk is a permutation of all `n+2k` indices, so `L(q) <= cycleLength`, and `L(p) <= L(q)` by `euclidTourLength_comp_le` (`x ∘ f`, `f : Fin m -> Fin n` injective, statement checked in `TourGeom.lean:243`). Shortcutting is inside that lemma.
* Test: 400 random instances, `n <= 7`, `k <= 5`, with injected degeneracies (X rounded to thirds so ties in x, Y on strip boundaries including `y = 0` and `y = 1`, coincident points, empty strips, `n = 1`). Brute-force optimal tour `<= Σ_P d + (k-1)w + sqrt 2` in every case. Also asserted: walk length equals `Σ_P d + (k-1)w + wrap` exactly, `|P| = n+k`, `Σ Δτ = k`, wrap `<= sqrt 2`.
* Connectors: strip `j` ends at the side where strip `j+1` starts (`τ=1` of an even strip is `x=1`, `τ=0` of an odd strip is `x=1`, and symmetrically), so they are vertical with length exactly `w`, `k-1` of them. TRUE. Wrap edge `E_{k-1} -> S_0` has length `sqrt(1 + (1-w)^2)` or `1-w`, both `<= sqrt 2`. For `k = 1` it is `E_0 -> S_0` of length 1. TRUE.
* Edge count `n+k` (each strip with `m_j` reals gives `m_j+1` consecutive pairs, singleton gives 2, empty gives the SE pair) and `Σ Δτ = k`: TRUE, asserted in all trials.
* Strip index on a boundary: `floor(kY)` assigns the lower edge to the upper strip, `y = 1` clipped to `k-1`. Strip `k-1` is `[1-w, 1]`, still of height `w`, so no region is ever clipped (see 2). TRUE.
* Ties in x: FIXABLE (Lean plan, not maths). Lemma D itself holds for EVERY input if the sort key is `(s, τ, index)`, i.e. a stable sort; the tie assumption `D` is needed only to identify the sorted-adjacent edges with the set `P` (strict `τ_a < τ < τ_b` regions). So state Lemma D deterministically (no a.e., no `D`) in the form "`L(p) <= Σ over successor edges of the key order + (k-1)w + sqrt 2`", and use `D` only for the identification `Σ_succ = Σ_P`. The doc's "keys pairwise distinct on `D`" works too but spreads the null-set bookkeeping over the hardest lemma.

## 2. Pair-expectation formula: TRUE (recomputed from scratch)

* F1 (labelled pairs, `(1-μR)^{n-2}`), and the one-point version `(1-μR)^{n-1}`: TRUE. Region `R(u,v) = {strip j, τ in (τ_u, τ_v)}` is a full rectangle `[x-interval] x [strip j]`, measure exactly `w·Δτ`. Because strips are inside the square and the x-interval `(τ_u, τ_v) ⊂ [0,1]`, NO clipping occurs for any region (RR, SR, RE, SE); the "clipped at the boundary" worry does not arise. SR region `{τ < τ_b}`: `w τ_b`; RE: `w(1-τ_a)`; SE: `w`. TRUE.
* `A`: `n(n-1) w ∫(1-t) t² (1-wt)^{n-2} + 2n ∫τ²(1-wτ)^{n-1} + k(1-w)^n`. Recomputed: the factor `k w² = w` comes from `Σ_j (strip area)²`, `(1-t)` from `{τ<τ'}`. TRUE.
* `H`: given same strip `E(Y_a-Y_b)² = 2·w²/12 = w²/6`, so `n(n-1)(w³/6)J_1`; singles `Σ_j ∫(y-c_j)² = k w³/12 = w²/12`. TRUE. `E V`: `E|Y-Y'| = w/3`, `∫|y-c| = w²/4` per strip, giving `n(n-1)(w²/3)J_1 + 2n(w/4)J_2`. TRUE.
* "Only independence of the y-offsets within a strip is used" for the L1 route: TRUE. The avoidance probability depends only on `(strip, τ)`; `Y mod w` is independent of `(strip, x)`; no counts `N_j` appear.
* Monte Carlo (my own, vectorised, odd and even `k`, `n = 3 .. 200`, up to 10^5 reps) vs exact quadrature (Gauss-Legendre) of `A`, `H`, `V`: agreement to MC error everywhere (e.g. `n=3,k=2`: `A` 1.2255±.0006 vs 1.2250, `H` .12518 vs .12500; `n=10,k=3`: `A` 1.2293 vs 1.2304; `n=200,k=9`: `V` 7.5746±.005 vs 7.5741). Includes `n = 3, k = 1` where `n-2 = 1`.
* Closed bounds `A*, H*, V*`: TRUE (all steps are `(1-u)^m <= e^{-mu}`, `∫_0^1 <= ∫_0^∞`, drop `(1-t) <= 1`, `∫t^r e^{-λt} = r!/λ^{r+1}`); checked `A* >= A`, `H* >= H`, `V* >= V` in every MC row. `A*` is badly loose only for tiny `n` (13.5 vs 0.40 at `n=3`), irrelevant to the limit.

## 3. Constants: TRUE (recomputed)

* `A*` ~ `2k²/n -> 2/c²` (k = sqrt n / c); `H*` ~ `n w²/6 -> c²/6`; `4nk³/(n-1)³`, `k e^{-n/k}`, `nw/(6(n-1))` are `O(n^{-1/2})`. TRUE.
* `d/dx (2/x + x/6) = 0` gives `x² = 12`, `c² = 2 sqrt 3`; value `1/sqrt 3 + 1/sqrt 3 = 2/sqrt 3`; sqrt `= (4/3)^(1/4) = 1.0745699`. Numeric argmin 3.46410, min 1.15470, sqrt 1.074570. TRUE.
* CS over exactly `M = n+k` edges then `E sqrt <= sqrt E` (AM-GM with `λ = sqrt(M E Z)`, `E Z > 0`): TRUE; `M` deterministic on a full-measure set, so no Jensen over counts.
* L1: `k + V*`, `k = sqrt n/c`, `V* ~ c sqrt n/3`: `1/c + c/3`, optimum `c² = 3`, value `2/sqrt 3 = 1.154701`. Numeric argmin 3.0000. TRUE.
* Finite-n bound with `k = ceil(sqrt n / c)`, bound/`sqrt n`: Jensen 1.1062 (n=10^4), 1.0777 (10^6), 1.07488 (10^8), 1.074601 (10^10); L1 1.1839, 1.1576, 1.15499, 1.15473. Matches the doc.
* G8 claim `E L_n <= 1.2 sqrt n + 5` for all `n >= 3`: checked numerically over `n = 3..20000` with best `k <= 400`, capped by the trivial `n sqrt 2`: worst excess over `1.2 sqrt n` is 4.06 (at `n=5`), 3.47 for the L1 form. TRUE up to 20000; beyond that follows from `1.0746 < 1.2` plus the `O(1)` term (note this still needs a proof of the `O(1)` for all large `n`; the `limsup` form avoids it).

## 4. Limit glue: TRUE, with one note

* `a_n/sqrt n -> β` from `Beta.tendsto_expectedTourLength_of_isBHHConstant` (exists twice: `Beta/Basic.lean:54`, `Dens/UpperDensity.lean:143`; pick the one actually imported, they have the same statement). Then `a_n/sqrt n <= b_n` eventually with `b_n -> const` gives `β <= const` by `le_of_tendsto_of_tendsto'`. No limsup needed in Lean at all: state `Tendsto b_n atTop (𝓝 const)` and `∀ n ≥ 3, a_n/√n ≤ b_n`.
* FIXABLE (cost note): `b_n` involves `k_n = ceil(sqrt n / c)`; proving `k_n/sqrt n -> 1/c`, `k_n²/n`, `k_n³/n²`, `k e^{-n/k} / sqrt n -> 0`, `(n-1)/(n-2) -> 1` etc. is ~100-150 lines of `Tendsto` algebra. Cheaper: bound with the loose `n >= 4`-type forms first (`n(n-1)/(n-2)³ <= 4/n`-style, eps-room) is NOT needed for the exact constant; do the honest `Tendsto` composition once with `k_n = ceil`, and use `Nat.ceil` bounds `x <= k_n < x+1`, squeeze.
* Real tour integrability: `integrable_euclidTourLength` exists; pointwise a.e. bound `L <= G` with `G` bounded measurable, so `integral_mono_ae` is the right tool.

## 5. Lean step list: realistic, order OK, with these amendments

* FIXABLE (removes parity from F2/F3): prove once that `Φ(x,y) = (τ_{s(y)}(x), y)` preserves `unitSquareMeasure` (piecewise reflection `x -> 1-x` on the odd strips), hence `Φ^{×n}` preserves `unitSquarePi n`. Define `P`, `Z`, `V` as functions of `Φ`-images (`τ` becomes the first coordinate), so F2/F3 never mention orientation or `j`-parity; only Lemma D (deterministic) sees the snake. This is cleaner than per-strip change of variables in each region measure.
* FIXABLE: use an index type `Fin n ⊕ (Fin k × Bool)` and `euclidTourLengthOn` plus an `On`-version of `comp_le` (check it exists; else `finSumFinEquiv`/`Fintype.equivFin` + `euclidTourLength_comp_equiv`), instead of hand-written `Fin (n+2k)` arithmetic.
* Hidden measure traps (none fatal): (i) `P`-sums must be `Measurable` as functions of `Fin n -> Pt`: finite sums of products of indicators of `s_a = s_b`, `τ_a < τ_b`, `¬∃ c ...`; the `∀ c ∉ {a,b}` indicator is a finite product, use `Finset.prod` of indicator functions to match `integral_fintype_prod_eq_prod`. (ii) F1 needs the product-measure peel to fix labels `a ≠ b`: do it by summing over ordered pairs and using exchangeability (`measurePreserving_piFinSuccAbove` twice, or `MeasurePreserving` of a transposition-like reindex), not by explicit `Fin n ≃ {a,b} ⊕ rest`. (iii) null sets: the event `D` (X-ties inside a strip) is the only a.e. fact needed; all `μ(τ = const)` and `y = boundary` events are inside it or are never used since `Φ` is defined everywhere. (iv) dependent types: `P` as a `Finset` of pairs of `Option`-augmented points is awkward; prefer to define the sums as `Σ a, Σ b` of indicator-weighted terms (as in F1) plus the SR/RE/SE sums, and prove `Σ_succ over the sorted walk = this indexed sum` on `D` as the one bridging lemma. Do not build `P` as a Finset.
* Step 3 (sorted walk to `P`) remains the dominant risk: estimate 450-600 lines is plausible, I would budget 600-800. Mitigation as in the doc (generic successor lemma in a linear order) plus the stable-sort tie-break above. Toy test first: `E |successor pairs| = n + k` and `E Σ Δτ = k`.
* Line estimates otherwise plausible (L1 1500-2100, Jensen +450); I would not go below the upper range.

## 6. Doc corrections (minor, no effect on results)

* Sec 7 L1 comparison "predicted upper `k + nw/3 + kw/2`" differs from the proved `V*` (`n(n-1)w/(3(n-2)) + n/(2(n-1))`) by the exact `(n-1)/(n-2)` factors; consistent.
* Sec 6 "`4k³/n²`" for the boundary horizontal term is `4nk³/(n-1)³`; same order.
* Sec 3 F3 "`P(s_a = s_b) = k w² = w`" is right; but the independence statement holds only after the `Φ` map or per-strip reflection (above).

## 7. Recommended skeleton statement list (dependency order)

1. `strip k y : ℕ := min ⌊k*y⌋₊ (k-1)`; `Φ_k : Pt → Pt` (snake reflection); `Φ_k_measurePreserving : MeasurePreserving Φ_k unitSquareMeasure unitSquareMeasure`; `unitSquarePi_map_Φ`.
2. `ae_distinct_x_in_strip : ∀ᵐ p ∂unitSquarePi n, ∀ a ≠ b, strip p_a = strip p_b → (Φ p_a).1 ≠ (Φ p_b).1`.
3. Combinatorial sums (functions of `Φ`-images, indexed sums, measurable): `pairSum`, `startSum`, `endSum`, `emptySum` with `f(Δτ, Δy)` generic; `Z`, `V` as instances.
4. `walk_le (deterministic, all inputs, stable tie-break)`: `euclidTourLength p ≤ Σ_succ d + (1 - 1/k) + sqrt 2`, with the augmented index type.
5. `succ_sum_eq_P (on D)`: `Σ_succ f = pairSum + startSum + endSum + emptySum`, and `card_P = n + k`, `Σ Δτ = k`.
6. `cs_bound (on D)`: `Σ_P d ≤ sqrt((n+k) Z)`; `l1_bound`: `Σ_P d ≤ k + V`.
7. F0/F1: `prob_avoid`, `expect_pair_avoid` (generic `F`, `R`), `expect_single_avoid`.
8. F2/F3: region measures `w·Δτ`, `w τ`, `w(1-τ)`, `w`; strip moments `w²/6, w/3, w²/12, w/4`; `∫∫_{τ<τ'} g(τ'-τ) = ∫ (1-t) g`.
9. 1-D bounds: `J_1 ≤ 1/((n-2)w)`, `J_2 ≤ 1/((n-1)w)`, `∫τ²(1-wτ)^{m} ≤ 2/(m w)³`.
10. `expect_V_le` (`V*`) then `expectedTourLength_le_L1 : n ≥ 3 → 1 ≤ k → a_n ≤ k + V* + 1 + sqrt 2`.
11. `beta_le_two_div_sqrt_three` (limit glue, `k_n = ceil(sqrt n / sqrt 3)`).
12. `expect_Z_le` (`A*+H*`), `amgm_integral : E sqrt(M Z) ≤ sqrt(M E Z)`, `expectedTourLength_le_J`.
13. `beta_le_four_thirds_pow_quarter` (`k_n = ceil(sqrt n / sqrt(2 sqrt 3))`).
