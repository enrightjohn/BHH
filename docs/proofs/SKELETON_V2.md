# SKELETON v2 (BHHLean): module DAG, frozen targets, critique of M4

Points are `Pt = ℝ×ℝ` + `euclidDist` (Defs), not `EuclideanSpace`; `Ω : Type*`. All modules compile (`lake build`), sorries only at targets below.
`Concentration`, `EfronSteinAux`, `Defs`, `NearestNeighbor`: untouched. Old `Geometry.lean`, `BHH.lean` deleted (`strip_bound ~ sqrt(2n)` was unprovable by M3's own remark).

| module | frozen target theorems (sorry unless "PROVED") | depends on | size (Lean lines) |
|---|---|---|---|
| TourGeom | G1 `euclidTourLength_comp_le`; G2 `euclidTourLength_le_succAbove_add`; G3 `euclidTourLength_append_le`; G5 `sum_nnDist_le_euclidTourLength`; `euclidTourLength_smul/_translate`; `euclidTourLengthOn_comp_equiv/_fin/_smul/_translate/_sum_le`; `memLp_euclidTourLength`; `measurable_euclidTourLength`, `measurable_nnDistTo`, `euclidTourLength_le_mul_sqrt_two`; REQUIRED prior-art `euclidTourLength_unitSquare_le` (4sqrt n+4; Main's `beta <= 4` and `expectedTourLength_le_strip` depend on it). PROVED: `_fin_zero/_one/_two`, `nnDist_zero/_last`, `nnDistTo_le`, `euclidTourLength_succAbove_le` | Defs | 700 |
| CellSubadd | G4 `euclidTourLength_cells_le` (const `cellSubaddConst = 2(1+sqrt2)`) | TourGeom | 400 |
| NNTail | P1 `integral_nnDistTo_sq_le`, `integral_nnDistTo_le`, lower `integral_nnDistTo_ge`, exchangeability `integral_nnDist_eq`, `integrable_nnDist`, `integrable_nnDist_sq` | TourGeom | 500 |
| Growth | P2 `expectedTourLength_succ_ge` (i), `_succ_le` (ii), `_ge` (iv), aux `integrable_euclidTourLength`, `unitSquarePi_map_comp`, `expectedTourLength_le_strip`. PROVED from them: `_mono`, `_add_le`, `_le_sqrt` (iii) | TourGeom, NNTail | 250 |
| Stratify | P3a `cellMap_map`, `cellMap_pi_map`; P3 `stratified_identity`; `expectedTourLength_le_stratified`; aux `integral_euclidTourLengthOn_pi`, `measurable_stratumTour`, `integrable_stratumTour`, `cellMap_near_centre`, `coe_cellProb`, `isProbabilityMeasure_cellUniform` | CellSubadd, Growth | 600 |
| Binomial | P4a `integral_binomial_le_of_growth` (abstract Chebyshev); PROVED glue: P4 `expectedTourLength_cell_ineq` (`C3=C1+C2+C'`) | Growth, Stratify | 300 |
| ACL | `tendsto_of_cell_ineq` (statement exactly as M4; imports only Mathlib) | Mathlib | 200 |
| Variance | PROVED (axioms: propext, choice, Quot.sound): `variance_le_sum_integral_sq_sub` (Var f <= sum int (f-g_i)^2, g_i i-free, MemLp 2), `ES.S_le_two_integral_sq`, `ES.mp_insertNth`. T2 `variance_euclidTourLength_le` (n>=2) | Concentration, TourGeom, NNTail | 100 + 100 |
| AlmostSure | `map_firstN_eq`, `tendsto_div_sqrt_of_monotone_sq`, `ae_tendsto_div_k_sq`, `tendsto_L2_of_expectation_limit`; PROVED glue `ae_tendsto_of_expectation_limit` (T3); def `IsBHHConstantL2`. T1 enters as hypothesis `hβ` | Growth, Variance | 350 |
| Main | PROVED from upstream: T1 `exists_tendsto_expectedTourLength_div_sqrt` (beta in [1/(2sqrt(2pi)), 4]), `bhh_existence` (`IsBHHConstant`+`IsBHHConstantL2`), `exists_iid_uniform_sequence` (non-vacuity, no sorry), `bhh_existence_canonical` | ACL, Binomial, AlmostSure | 0 left |

Sorry counts: TourGeom 12, CellSubadd 1, NNTail 4, Growth 6, Stratify 7, Binomial 1, ACL 1, Variance 1, AlmostSure 4, Main 0. Parallelisable: ACL, TourGeom (G1/G2/G3/G5 independently), NNTail, Binomial P4a, AlmostSure analysis pieces, Stratify P3a.

## Problems / corrections found in M4 (and in the task)
1. **ES bridge: `E(f-f^(i))^2 = 2E(f-g_i)^2` is FALSE.** True: `= 2E(f-g_i)^2 - 2E(E_i(f-g_i))^2 <= 2E(f-g_i)^2` (`ES.inner_identity`). Inequality suffices; M4 constant 1 recovered. M4's "bounded measurable" ES is unnecessary: `MemLp 2` + measurable (M1 T5') is what is proved.
2. **`beta <= C_bhh`**: with `C` existential it is vacuous; P2(iii) gives only `C2 = 4C_d`, non-explicit. Fixed by the prior-art strip bound `L <= 4sqrt n + 4` (REQUIRED module item) giving `beta <= 4`. M4's "strip bound unnecessary" holds only for existence.
3. **T3 before T1 in the DAG**: AlmostSure cannot import Main; T3 takes `a n/sqrt n -> beta` as hypothesis.
4. **G4/P3 need `L` on `{i // c i = j}`** but Defs `L` is `Fin n` only: added `euclidTourLengthOn` (+ reindex lemmas). G4 hypothesis is the disc `|x_i - centre| <= sqrt2/(2m)` (weaker than cell membership, so strictly stronger theorem, same proof).
5. P3 `n >= 1` is unnecessary (n=0 trivial) but kept as in M4; binomial law is Mathlib's `binomial n p` with `cellProb m` = `m^-2` clamped to `[0,1]` (no hypothesis needed to form it).
6. `nnDist` over an empty family is junk `0`; G2 and P1 keep M4's guards (`n>=1`, `k>=1`). G5 is stated on `Fin (n+2)`.
7. `IsBHHConstant` uses `Ω : Type`; AlmostSure is `Type*` (stronger); laws are `unitSquareMeasure = volume.restrict unitSquare` (Defs lemma).
## Checked and correct (directions and quantifiers)
ACL: `hcell` forces `n>=2`, so `a 0, a 1` never enter; `a>=0` is not a hypothesis but follows from `hlow`; the limsup/liminf step needs `g` bounded (`hup`) only. Coverage 2.6: `m=ceil(sqrt(n/kappa)) >= 2kappa` for `n>=4kappa^3` gives `n > kappa(m-1)^2 >= (kappa-1)m^2` (as `m^2-2 kappa m+kappa>=0`), so every large n is admissible for fixed kappa. P4: `Var N <= np <= kappa`, `P(N>kappa+q)<=kappa^{-1/2}`, `a(floor(kappa+q)) <= a(kappa)+C1 kappa^{1/4}`, bad event via Cauchy-Schwarz `<= C2 kappa^{1/4}`; `kappa^{1/4}>=1` absorbs C'. P1 layer cake, P2(iv) union bound `(n-1)pi r^2 < 1/2`, T2 `4nC_d^2/(n-1) <= 8C_d^2`, sandwich (needs `L>=0` and monotone) all verified. P3 identity `m^2 * (1/m) * E a(N)` correct.
