# SKELETON v2 statement review (adversarial)

Verdict: no sorry-statement found FALSE or vacuous; DAG closes. Required fixes are missing interface lemmas (provers would otherwise invent them) and doc inconsistencies.

## Checked true (edge cases n=0,1,2, empty subtypes, m=1, casts, quantifier order)
- TourGeom G1, G2 (n>=1), G3 (a,b>=1 by `i`,`j`), G5, smul (s=0 ok), translate, `le_mul_sqrt_two`, `_unitSquare_le`, `_comp_equiv/_fin`, measurability: true. Python brute force (`/tmp/bhhrev/t.py`, 3000 random tuples incl. repeated points, n<=8): G1, G2, G3, G5, strip, scaling, translation, G4 (disc hypothesis, random assignment) all hold, 0 violations.
- NNTail: `integral_nnDist_eq` true for every measurable phi (integral_map_equiv, no integrability needed). P1 / P1' MC (`p1.py`): `E d >= 1/(2 sqrt(2 pi (k+1)))` holds with factor ~3.7 slack for k=1..300; `E d sqrt k ~ 0.51-0.56`, `k E d^2 ~ 0.34-0.41`. `hk : 1 <= k` is needed (k=0 false).
- Growth P2(i)-(iv) true, constants consistent with Main (`bhhLower`).
- Stratify: cellMap_near_centre (|z-1/2|<=1/2 per coord), P3a, P3 true. MC (`p3.py`, m=2,n=4): LHS 0.602 vs `m E a(N)` 0.601. Identity is exact (no m>=1 slack issue; `cellUniform` prob iff m>=1, hypotheses present).
- Binomial P4a re-derived with constants: `Var N <= mu <= kappa`, `P(N>kappa+q) <= kappa^{-1/2}`, `j=floor(q) <= kappa^{3/4}` so `C1 j/sqrt kappa <= C1 kappa^{1/4}`, CS gives `C2 kappa^{1/4}`; needs `a kappa + C1 kappa^{1/4} >= 0` (from hnn). `binomial n p : Measure N` (Mathlib), integral finite-support so integrable. P4 glue (proved) is correct.
- ACL true as stated (re-derived: m>=2kappa gives n>kappa(m-1)^2>=(kappa-1)m^2; `m sqrt kappa/sqrt n <= rho` needs `g kappa >= 0`, from hlow; C3 sign irrelevant). Nat subtraction `kappa-1` safe (kappa>=2). hcell forces n>=2.
- AlmostSure: sandwich both directions (k>=1, l>=0), Chebyshev along k^2 (needs n=k^2>=2), L2 identity `E(L/sqrt n-b)^2 = Var/n+(a/sqrt n-b)^2`, glue (T1 hyp + T2 + G1): all fine. Main non-vacuity: `IsBHHConstantCanonical` pins beta uniquely and the sequence exists (proved), so `IsBHHConstant` is non-vacuous; true beta ~0.7124 lies in [0.1995,4].

## DAG sufficiency
- ACL <- P2(iii),(iv) + P4: yes. Binomial <- Stratify+Growth+CellSubadd: yes. AlmostSure <- T1(hyp)+T2+G1: yes. Main closes.
- GAPS (statements the proofs of upstream sorries silently need, none stated): see fixes below.

## Doc inconsistencies
- SKELETON/TourGeom call `euclidTourLength_unitSquare_le` "optional", but Main's `beta <= 4` and `expectedTourLength_le_strip` depend on it: mark REQUIRED (or Main loses `<= 4`).
- Sorry counts include docstring mentions; real counts differ (e.g. Main 0, Variance 1, TourGeom 12 ok).

## Required fixes (add to skeleton)
1. Defs/Growth: `ae_mem_unitSquare_pi n : ∀ᵐ x ∂unitSquarePi n, ∀ i, x i ∈ unitSquare` and `ae_mem_unitSquare`; `memLp_euclidTourLength n : MemLp L 2 (unitSquarePi n)` (Variance T2 needs MemLp 2 for f and each g_i).
2. NNTail: `integrable_nnDist k i : Integrable (fun x => nnDist x i) (unitSquarePi (k+1))` (+ sq); needed to split integrals in P2(ii), P2(iv), T2.
3. TourGeom: `euclidTourLengthOn_sum_le (A : ι1 → Pt) (B : ι2 → Pt) i j : L_on (Sum.elim A B) ≤ L_on A + L_on B + 2 d(A i, B j)` (G4 induction), plus `euclidTourLengthOn_smul/_translate`.
4. Stratify: `integral_euclidTourLengthOn_pi (ι) [Fintype ι] : ∫ L_on z ∂(Measure.pi fun _:ι => unitSquareMeasure) = expectedTourLength (Fintype.card ι)`; `measurable_stratumTour`/`integrable_stratumTour` for `ω ↦ L_on (fun i:{i//(ω i).1=j} => cellMap m (ω i))` (statement of P3 integrates a function whose index type depends on ω; a non-measurable integrand would make it junk 0).
5. SKELETON_V2: mark `euclidTourLength_unitSquare_le` REQUIRED.
