# REVIEW_F2: lower half of BHH for densities (Dens/Future.lean)

Scope: the 6 sorry statements, the 2 glue theorems, D2 doc 2.5-2.6 and 5. `Future.lean` compiles (sorries only).
Numerics: /tmp/f2/chk.py (python3 -I).

## Verdict: every statement is TRUE as stated, the DAG closes, no statement change is required.

| Statement | Edge cases checked | Result |
|---|---|---|
| `exists_closing` | r=1 (no merges, bound = pc + closing edge <= sqrt2 s); singleton runs (2 slots at one point); s=0; k=2 gives g=1; duplicates. `0<=s` follows from nonempty box. | TRUE. Slot count: `2k > 2g^2` since `g^2 <= k-1`. Greedy implemented on 400 random instances (r<=60): bound holds, max slack -1.49. `sum_{u<r} 1/floor sqrt u <= 2.09 sqrt r <= 3 sqrt r` for r<2e5 (exact: (2t+1)/t <= 3 per block). |
| `sum_tour_le_tour_add_of_separated` | empty iota; one present class (equality, uses `s>=0`); empty classes (only weaken, M counts all kappa); different classes at distance >= gamma > 0 so no coincident points across classes; 2-point tour (2 change edges). | TRUE. Re-derived: K change edges, `sum pc <= L - gamma K`, PS per class, CS `sum sqrt r_k <= sqrt(MK)`, `a sqrt K - gamma K <= a^2/(4 gamma)` with a^2 = 18 s^2 M gives 9 s^2 M/(2 gamma). Brute force with exact tours, 1500 clustered instances n<=9, M<=4: max(lhs-rhs) = -0.17 <= 0. |
| `integral_sqrt_binomial_ge` | n=0, p=0, p=1, np<=1 (RHS<=0<=LHS). | TRUE. Exact sums n<=1000, p grid: min slack of `E sqrt N - sqrt(np) + 1` is 0.73. Proof: `|sqrt N - sqrt mu| <= |N-mu|/sqrt mu`, `E|N-mu| <= sqrt(np(1-p)) <= sqrt mu`. |
| `lawTour_stepMeasure_ge` | m=1; w_j=0 (cell empty, N_j=0, `cellProbW` clamp is identity on IsWeight); n=0 (LHS = -Cm/eta <= 0); C quantified BEFORE m,w,eta,n (absolute, as the proof gives). | TRUE. Core separation: `(i'+z')/m - (i+z)/m >= (1-(1-2eta))/m = 2eta/m` since eta<1/2. SA constants: 9 m/(4 eta) + sqrt2 m; G3+strip per cell: (2 sqrt2+4)/m each, m^2 cells give <= 7m; CS gives `(4/m) sum sqrt R_j <= 4 sqrt R`; ER = n(4eta-4eta^2) <= 4 eta n, so `4 E sqrt R <= 8 sqrt(eta n)`. Using `m <= m/(2 eta)` (eta<1/2): C = 9/4 + (7+sqrt2)/2 ~ 6.5 works. |
| `liminf_step_ge` | beta=0 (trivial, lawTour>=0); w_j=0 (binomial bound holds at p=0); n=0 junk `/0` is only at n=0, `LiminfGE` is eventual. | TRUE, FOLLOWS from `lawTour_stepMeasure_ge` + `integral_sqrt_binomial_ge` + one missing helper (below). Limit order: n->inf, then eta, eps->0, using S_m<=1. |
| `liminf_lawTour_density_ge` | zero-density regions (stepDens m f has zero cells; fine); f with sqrt f integrable (`integrableOn_sqrt`). | TRUE, FOLLOWS: `abs_lawTour_sub_le` (g_f >= g_{f_m} - 4 sqrt T - 7/sqrt n), `stepMeasure_eq_dens`, `sqrtInt_stepFun`, and `abs_sqrtInt_sub_le` gives `sqrtInt f_m >= sqrtInt f - sqrt(2T)`; `tendsto_tvDens_stepDens` picks m. Exact mirror of `limsup_lawTour_density_le`. |
| glue `tendsto_lawTour_density`, `bhh_density` | types match `LimsupLE`/`LiminfGE` and the `_gen` lemmas (hc is a full Tendsto, same c). | OK, compile. |

## Notes (non-blocking)
1. Missing helper (not a sorry in Future.lean): `expectedTourLength_ge_affine_sqrt`:
   `0<epsilon -> exists B>=0, forall N, (beta-epsilon)*sqrt N - B <= expectedTourLength N`
   (for N>=N0 from hbeta; for N<N0 use `a>=0` and `beta>=0`; take eps<=beta, else beta-eps<0 and the claim is `a>=0`).
   Mirror of `expectedTourLength_le_affine_sqrt`; then `(beta-eps) E sqrt N_j >= (beta-eps)(sqrt(n w_j)-1)` needs `beta-eps>=0`.
2. `lawTour_stepMeasure_ge` bundles G3, strip, PS, SA, S1 and the ring binomial; prove a pointwise lemma
   `sum_j L(x^j) <= L(x) + 4 sqrt R + C m/eta` (deterministic, any points in cells with a core predicate) separately from the expectation wrapper.
3. Doc: 2.6 is the a.s./L2 step (already proved in AlmostSureGen); the ring-removal argument is in 2.5, inside `lawTour_stepMeasure_ge`.
   Doc D-SA statement (section 1) still omits `0 <= s`; Future.lean already corrects this.
4. Doc 2.5 "`a(N) >= (beta-eps) sqrt N - beta sqrt N0`" is right only for eps<=beta; state it that way.

## Required fixes
None to any sorry statement. Only the helper in note 1 must be added before proving `liminf_step_ge`.
