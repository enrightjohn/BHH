# M4: Beardwood-Halton-Hammersley existence (paper proof + Lean plan)

Route chosen: **no Poisson process, no McDiarmid, no Talagrand, no strip-bound constant.**
Ingredients: monotone/insertion/merge geometry (M3), a binomial cell-splitting inequality, an
elementary real-analysis lemma (ACL), one-sided Efron-Stein (M1), Chebyshev + Borel-Cantelli
along n = k^2, monotone sandwich. Self-derived from the scout's outline; every step below is
checked at the level of constants (and numerically by the critic). It is a Poisson-free variant of
Steele's argument (Steele 1981 / 1997 monograph: subadditivity + Efron-Stein-type variance bound +
Borel-Cantelli along k^2 + monotone sandwich); not line-by-line compared with the text. Literature BHH
is for compactly supported densities f (limit beta * int sqrt f); we state ONLY the uniform-square case.

## 0. Notation

U = uniform probability on [0,1]^2. For x : Fin n -> R^2 (a tuple, repeats allowed),
L(x) = min over permutations s of Fin n of sum_i |x_{s i} - x_{s(i+1)}| (indices mod n);
L = 0 for n <= 1; L = 2|x_0-x_1| for n = 2. L is permutation invariant, continuous.
X_1,X_2,... iid U; L_n = L(X_1..X_n); a(n) = E L_n (a(0)=a(1)=0); g(n) = a(n)/sqrt n.
d(z; x) = min_i |z - x_i|. C, C_i denote absolute constants.

## 1. Precise statements

**T (BHH, M4 target).** Points live in EuclideanSpace R (Fin 2) (Euclidean norm; NOT R x R, which has the sup metric).
U := volume.restrict S, S = {x | forall i, x i in Icc 0 1}, volume S = 1 (a probability measure). There is
beta in (0,inf) such that for every probability space (Omega,P) and iid U-distributed X_1,X_2,... : Omega -> S,
L(X_1..X_n)/sqrt n -> beta  P-a.s., and in L^2 (hence L^1 and in probability).
Moreover 1/(2 sqrt(2 pi)) <= beta <= C.
Lean (E2 := EuclideanSpace ℝ (Fin 2)): `theorem bhh : ∃ β : ℝ, 1/(2*√(2*π)) ≤ β ∧ β ≤ C_bhh ∧ ∀ {Ω} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → E2), (∀ i, Measurable (X i)) → iIndepFun X P → (∀ i, P.map (X i) = U) → (∀ᵐ ω ∂P, Tendsto (fun n => L (fun i : Fin n => X i ω) / √n) atTop (𝓝 β)) ∧ Tendsto (fun n => ∫ ω, (L (fun i : Fin n => X i ω) / √n - β)^2 ∂P) atTop (𝓝 0)`
with C_bhh an explicit absolute constant (if the upper bound is deferred, state it as a separate lemma `beta_le`; both bounds come from T1).
**T_exists (non-vacuity corollary).** There exist (Omega,P,X) as in T: Omega = ℕ → E2, P = Measure.infinitePi (fun _ => U), X i ω = ω i (needs `IsProbabilityMeasure U`; `iIndepFun_infinitePi`).

Stages (each is a standalone theorem):
- **T1** lim a(n)/sqrt n = beta exists in [1/(2 sqrt(2 pi)), C]. (deterministic limit of expectations)
- **T2** Var(L_n) <= 8 C_d^2 for n >= 2 (guard: d_i = d(x_i;x_{-i}) needs n-1 >= 1). Hence L_n/sqrt n - a(n)/sqrt n -> 0 in L^2.
- **T3** a.s. along n = k^2, then along all n (monotone sandwich).

Supporting statements (frozen candidates, each with Lean sketch):

- **G1 monotone.** For injective i : Fin m -> Fin n, L(x o i) <= L(x). `tourLength_comp_le`
- **G2 insertion.** n >= 1 (d over an empty tuple is undefined): L(x, z) <= L(x) + 2 d(z;x). (x,z = Fin.snoc / Fin.cons.)
- **G3 merge.** For tuples A,B and indices with points a in A, b in B: L(A ++ B) <= L(A)+L(B)+2|a-b|. (n=0,1 conventions make this hold for singletons.)
- **G4 cell subadditivity (arbitrary assignment).** m >= 1, n >= 0, c : Fin n -> Fin m x Fin m ANY assignment, x : Fin n -> E2 with x_i in the CLOSED cell c(i) (centre ((j1+1/2)/m,(j2+1/2)/m), |x_i - centre| <= sqrt2/(2m)); x^j = (x_i)_{i: c i = j}. Then
  L(x) <= sum_j L(x^j) + C' m, C' = 2(1+sqrt 2).
  Lean: `theorem tourLength_cells_le (m n : ℕ) (hm : 0 < m) (c : Fin n → Fin m × Fin m) (x : Fin n → E2) (hx : ∀ i, dist (x i) (centre m (c i)) ≤ √2/(2*m)) : L x ≤ ∑ j, L (fun i : {i // c i = j} => x i) + 2*(1+√2)*m`.
  No floor clipping or null-set argument is needed; covers m = 1 and r = 1 nonempty cell (trivial, same induction).
- **G5 lower bound.** n >= 2: L(x) >= sum_i d(x_i; x_{-i}).
- **P1 NN tail.** k >= 1 (k = n-1; n >= 2 guard), x_1..x_n iid U: E d(x_1; x_2..x_n)^2 <= C_d^2/(n-1); in particular E d <= C_d/sqrt(n-1).
- **P2 growth of a.** (i) a(k) <= a(k+1); (ii) a(k+1) - a(k) <= C_1/sqrt k (k>=1), hence a(k+j) <= a(k) + C_1 j/sqrt k; (iii) a(k) <= C_2 sqrt k; (iv) a(n) >= c_0 sqrt n, c_0 = 1/(2 sqrt(2 pi)).
- **P3a coupling lemma (own item, measure theory).** m >= 1. The map Phi : (Fin m x Fin m) x S -> S, Phi(J,z) = (J+z)/m (coordinatewise) satisfies Phi_*(Unif{0..m-1}^2 (x) U) = U. (Decompose Lebesgue on S over the m^2 cells, rescale by m.) Lean: `MeasurePreserving`-style `Measure.map Phi (uniformFin.prod U) = U`. Hence for n iid copies, (X_i) =_d ((J_i+Z_i)/m) with (J_i,Z_i) iid; since T-level statements only use laws, a(n) is unchanged (transfer via `Measure.pi` of the map).
- **P3 stratified cell identity.** m >= 1, p = m^-2, n >= 1: sum over cells of E L(x^j) = m * E[a(N)], N ~ Bin(n,p), where x^j is the subtuple whose cell index J_i = j in the P3a coupling (cell assignment c = J, a legitimate arbitrary assignment for G4 since (J+Z)/m lies in the closed cell J). Consequently a(n) <= m E a(N) + C' m (from P3a, P3, G4).
- **P4 binomial inequality (star).** kappa : N, kappa >= 2, m,n : N, m,n >= 1 with (kappa-1) m^2 < n <= kappa m^2:
  a(n) <= m a(kappa) + C_3 m kappa^{1/4}, C_3 = C_1 + C_2 + C'.
- **ACL (abstract convergence lemma, pure analysis).** Let a : N -> R_{>=0}, g(n)=a(n)/sqrt n, with g(n) <= C_2 for all n >= 1 and c_0 <= g(n) for all n >= 2 (c_0 > 0; a(1)=0 so no bound at n=1; the lower bound is used only for beta > 0), such that for every kappa : N, kappa >= 2, and all n,m : N, n,m>=1 with (kappa-1)m^2 < n <= kappa m^2: a(n) <= m a(kappa) + C_3 m kappa^{1/4}. Then g(n) converges.
  Lean: `lemma tendsto_of_cell_ineq (a : ℕ → ℝ) (C₃ c₀ C₂ : ℝ) (hc₀ : 0 < c₀) (hup : ∀ n ≥ 1, a n / √n ≤ C₂) (hlow : ∀ n ≥ 2, c₀ ≤ a n / √n) (hcell : ∀ κ : ℕ, 2 ≤ κ → ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → (κ-1)*m^2 < n → n ≤ κ*m^2 → a n ≤ m * a κ + C₃ * m * κ^(1/4:ℝ)) : ∃ β, c₀ ≤ β ∧ β ≤ C₂ ∧ Tendsto (fun n => a n / √n) atTop (𝓝 β)`. (Convergence alone needs only hup and a >= 0; hlow gives c₀ <= beta.)
- **ES (Efron-Stein, one-sided; M1 deliverable; FROZEN version = bounded measurable).** mu prob. on E, f : (Fin n -> E) -> R measurable and bounded, g_i : (Fin n -> E) -> R measurable and bounded with g_i(update x i y) = g_i(x) all x,y,i. Then Var_{mu^n} f <= sum_i integral (f - g_i)^2 d mu^n.
  Lean: `theorem efronStein (μ) [IsProbabilityMeasure μ] (f : (Fin n → E) → ℝ) (hfm : Measurable f) (hfb : ∃ B, ∀ x, |f x| ≤ B) (g : Fin n → (Fin n → E) → ℝ) (hg : ∀ i x y, g i (update x i y) = g i x) (hgm : ∀ i, Measurable (g i)) (hgb : ∀ i, ∃ B, ∀ x, |g i x| ≤ B) : variance f (Measure.pi fun _ => μ) ≤ ∑ i, ∫ x, (f x - g i x)^2 ∂(Measure.pi fun _ => μ)`.
  (BHH use: f = L <= n sqrt2 on the square, g_i = L(x_{-i}) bounded, measurable, i-free. A MemLp-generalisation may come later but is not the frozen statement.)
  (Weaker McDiarmid does NOT suffice: bounded differences are O(1), giving no useful decay. Please make sure M1 delivers ES, not only McDiarmid.)

## 2. Proofs

### 2.1 Geometry (M3 interface)

G1: given a tour of x, delete the vertices not in the image of i; triangle inequality shortens it (cut-and-shortcut; prior art `cycleLen_sublist_le`, `walkCost_shortcut_closed_le`). Tuples with repeats cause no trouble because we shortcut positions, not points.
G2: take an optimal tour, y = nearest x_j to z; the closed walk "tour, then y->z->y" has length L(x)+2d and visits all points; shortcutting the repeated y gives a tour of (x,z) no longer (triangle inequality). For the Lean statement define L as min over perms and prove the insertion directly by inserting z after position of y in the permutation: new edge pair |y z| + |z y'| <= |y y'| + 2|yz|.
G3: same insertion trick with a whole tour B: splice B (cyclically opened at b) into A's tour at a: cost <= L(A)+L(B)+2|ab| (edges a->b, B-tour from b, back b->a; a->a' replaced: |a b| + L(B)' ... use |b a'| <= |b a| + |a a'|). Standard.
G4: Order the nonempty cells in boustrophedon (snake) order j_1 < ... < j_r. Pick representative x^{(k)} in cell j_k; let S_k be the subtuple in cell j_k. Merge S_1, then S_2 at (x^{(1)},x^{(2)}), ... by G3:
L(x) <= sum L(S_k) + 2 sum_{k<r} |x^{(k)} - x^{(k+1)}|.
Each representative is within sqrt2/(2m) of its cell centre; consecutive snake centres are at distance exactly 1/m, so by the triangle inequality along the snake |c_{j_k} - c_{j_{k+1}}| <= (j_{k+1}-j_k)/m. Summing, sum_k |x^{(k)}-x^{(k+1)}| <= (m^2-1)/m + (r-1) sqrt2/m <= (1+sqrt2) m. Hence C' = 2(1+sqrt2). (Cells with 0 or 1 points contribute L=0 consistently.)
G5: in a tour sum_i |x_{s i} - x_{s(i+1)}|, s(i+1) != s(i) (n>=2), so the term is >= d(x_{s i}; x_{-s i}); sum over i.

### 2.2 Nearest-neighbour distances (P1)

Fix z in [0,1]^2 and r <= 1/2. Pick signs toward the farther side in each coordinate: the quarter disc {z + (s1 u, s2 v): u,v>=0, u^2+v^2<=r^2} lies in the square, so area(B(z,r) cap [0,1]^2) >= pi r^2/4. For k iid points, P(d(z;x)>r) <= (1 - pi r^2/4)^k <= e^{-c r^2}, c = pi k/4. With s = r^2: P(d^2>s) <= e^{-c s} for s <= 1/4; for s in (1/4, 2], <= e^{-c/4}; =0 beyond (d^2<=2). Layer cake: E d^2 = int_0^2 P(d^2>s) ds <= 1/c + 2e^{-c/4} <= C_d^2/k. (Averaging over z by Fubini.) For n points, d(x_1; x_2..x_n) uses k = n-1. Cauchy-Schwarz gives E d <= C_d/sqrt k.

### 2.3 Growth of a (P2)

(i) G1. (ii) G2 plus exchangeability: a(k+1) <= a(k) + 2E d(X_{k+1}; X_1..X_k) <= a(k) + 2C_d/sqrt k; so C_1 = 2C_d; monotonicity of 1/sqrt gives a(k+j) <= a(k) + C_1 j/sqrt k. (iii) sum: a(k) <= sum_{i<k} C_1/sqrt i <= 2C_1 sqrt k (a(1)=0), C_2 = 2C_1. (iv) n >= 2: by G5 and exchangeability a(n) >= n E d(X_1;X_2..X_n). With r = 1/sqrt(2 pi n): P(d<r) <= (n-1) pi r^2 < 1/2 (union bound, P(|X_j - z|<r) <= pi r^2), so E d >= r/2, a(n) >= n r/2 = sqrt n /(2 sqrt(2 pi)).
NB: this makes the strip bound L_n <= C sqrt n unnecessary everywhere (only expectations needed).

### 2.4 Stratified cell identity (P3)

Realise U via X = (J+Z)/m, J uniform on {0..m-1}^2 (cell index), Z ~ U independent of J (change of variables x -> (floor(mx), mx - floor(mx))). So X_i = (J_i+Z_i)/m with (J_i,Z_i) all independent. For fixed J, let I_j = {i : J_i = j}. The cell-j subtuple is ((j+Z_i)/m)_{i in I_j}; by scaling L(lambda x + v) = lambda L(x),
E[L(x^j) | J] = (1/m) a(|I_j|), because (Z_i)_{i in I_j} is iid U (marginal of the product measure). N_j = |I_j| ~ Bin(n,m^-2). Summing over the m^2 cells (each has the same N-law) and averaging over J:
sum_j E L(x^j) = m^2 (1/m) E a(N) = m E a(N).
With G4: a(n) <= m E a(N) + C' m. Only the marginal law of ONE cell count is used; no independence across cells. This is the Poisson-free replacement for Poisson thinning.
(The statements are about laws, so passing from the abstract sequence X_i to the coupling X_i = (J_i+Z_i)/m is free: a(n) = integral of L against U^{otimes n} = pushforward.)

### 2.5 The binomial inequality (P4)

Let mu = n/m^2, kappa = ceil(mu) : N (integer, >= 2), so mu in (kappa-1, kappa]. N ~ Bin(n, m^-2): EN = mu <= kappa, Var N <= mu <= kappa. Put q = kappa^{3/4}, A = {N > kappa+q}.
Chebyshev: P(A) <= P(|N-mu|>q) <= kappa/q^2 = kappa^{-1/2}.
Off A: a(N) <= a(floor(kappa+q)) (monotone) <= a(kappa) + C_1 q/sqrt kappa = a(kappa) + C_1 kappa^{1/4} (P2 ii).
On A: a(N) <= C_2 sqrt N and E[sqrt N 1_A] <= sqrt(EN P(A)) <= kappa^{1/2} kappa^{-1/4}. So E a(N) <= a(kappa) + (C_1+C_2) kappa^{1/4}; plug into P3: a(n) <= m a(kappa) + (C_1+C_2+C') m kappa^{1/4}.

### 2.6 ACL and T1

Let l = liminf g, g in [c_0, C_2] for n >= 2 (so 0 < l <= limsup < inf; only n large matters). Dividing P4 by sqrt n = m sqrt mu >= m sqrt(kappa-1) gives, for every integer kappa >= 2 and all admissible (n,m):
g(n) <= rho_kappa g(kappa) + eps_kappa, rho_kappa = sqrt(kappa/(kappa-1)), eps_kappa = C_3 kappa^{1/4}/sqrt(kappa-1) (using sqrt n >= m sqrt(kappa-1); and m sqrt(kappa)/sqrt n <= sqrt(kappa/(kappa-1))... note a(n)/sqrt n <= (m sqrt kappa/sqrt n) g(kappa) + C_3 m kappa^{1/4}/sqrt n, and m/sqrt n = 1/sqrt mu < 1/sqrt(kappa-1)).
Coverage: fix kappa >= 2, n >= 4 kappa^3. Let m = ceil(sqrt(n/kappa)) (least m with kappa m^2 >= n). Then n > kappa (m-1)^2 >= (kappa-1) m^2 because m^2 - 2 kappa m + kappa >= 0 for m >= 2 kappa. So every large n is admissible for kappa. Hence limsup_n g(n) <= rho_kappa g(kappa) + eps_kappa for all kappa >= 2. Take kappa -> infinity along integers with g(kappa) -> l (exists, liminf over N): rho -> 1, eps -> 0, so limsup g <= l. Thus beta = lim g exists, c_0 <= beta <= C_2. QED T1. (This is where classical proofs use Poisson scaling plus Fekete on a doubling family; the monotone increment bound P2(ii) is what lets us replace the continuous parameter and avoid exact subadditivity.)

### 2.7 Variance (T2)

n >= 2. Apply ES with f = L (on tuples, E = [0,1]^2, mu = U) and g_i(x) = L(x_{-i}) (tour of the other n-1 points; independent of x_i). By G1, G2: 0 <= f - g_i <= 2 d_i, d_i = d(x_i; x_{-i}). So
Var L_n <= sum_i E(2 d_i)^2 = 4 n E d_1^2 <= 4 n C_d^2/(n-1) <= 8 C_d^2 =: V.
Proof of ES (paper, Fubini only; Lean route in 3): let f_i = E[f | x_1..x_i] = integrate coordinates i+1..n; D_i = f_i - f_{i-1}; E D_i D_j = 0 (i<j) by Fubini, so Var f = sum E D_i^2. Let E^i h = integral over x_i. Then D_i = E_{>i}[f - E^i f] (integrating out later coordinates; E_{>i}E^i f = f_{i-1}), so E D_i^2 <= E(f - E^i f)^2 (Jensen/Cauchy-Schwarz for an average). Finally E^i f is the L^2-projection of f onto functions not depending on x_i, so E(f-E^i f)^2 <= E(f-g_i)^2.

### 2.8 Almost sure convergence (T3)

By T1 g(n)=a(n)/sqrt n -> beta. Chebyshev: P(|L_{k^2} - a(k^2)| > eps k) <= V/(eps^2 k^2), summable; Borel-Cantelli (Mathlib `MeasureTheory.measure_limsup_atTop_eq_zero`; `ae_eventually_notMem` in OuterMeasure/BorelCantelli) for eps = 1/j, j in N, gives L_{k^2}/k -> beta a.s. Since L_n is pathwise monotone (G1), for k^2 <= n < (k+1)^2:
L_{k^2}/(k+1) <= L_n/sqrt n <= L_{(k+1)^2}/k,
and both ends -> beta, so L_n/sqrt n -> beta a.s. L^2: E(L_n/sqrt n - beta)^2 <= 2V/n + 2(g(n)-beta)^2 -> 0.
The statements involve only laws of (X_1..X_n) = U^{otimes n} (transfer by `iIndepFun_iff_map_fun_eq_pi_map`), so a(n), Var are computed on Measure.pi; only the final Borel-Cantelli uses the abstract (Omega,P). The theorem then holds for every such sequence, in particular for `Measure.infinitePi`.

Cautions where classical expositions are sloppy/heavy:
- Poissonisation is used to get exact independence across cells and a continuous scaling parameter; both are unnecessary: we need only one cell's marginal count (binomial) and the 1/sqrt k Lipschitz-type growth of a.
- Complete convergence via Azuma/McDiarmid or Talagrand is not needed; Var = O(1) plus monotonicity along n=k^2 suffices (Steele's own observation that variance is bounded). Plain McDiarmid with worst-case differences (2 sqrt2) gives only a constant tail bound.
- Many texts quietly assume distinct points; our tuples allow ties and G1-G3 hold with L(x)=0 conventions for n<=1.
- The subtle point is uniform-in-n control: the argument needs admissibility of (n,m,kappa) for ALL large n at fixed kappa (done in 2.6), not just n = m^2 kappa.

## 3. Lean plan per lemma

DAG: G1,G2,G3 -> G4; G1,G5 -> P2(iv); P1 -> P2(ii,iii); P2,G4,P3 -> P4 -> ACL -> T1; ES,G1,G2,P1 -> T2; T1,T2,G1 -> T3 -> T.

| Lemma | Lean sketch | Mathlib deps | Size |
|---|---|---|---|
| L def, perm invariance, continuity, scaling | reuse O'Keefe `tourLength` (EuclideanSpace bridge) | Equiv.Perm, finRotate | medium (reuse) |
| G1 tourLength_comp_le | delete positions via `List.Sublist`-style or Equiv extension | | medium (reuse Mahdi walkCost_shortcut) |
| G2 insertion | explicit perm insertion | Fin.insertNth / Perm.decomposeFin | medium |
| G3 merge | same | | medium |
| G4 cell subadditivity | induction on number r of nonempty cells in snake order (r=0,1 and m=1 trivial base). Bookkeeping: state G3 for `Fin.append`-free form (L of a tuple indexed by a Finset/subtype union), use order-invariance of L (`tourLength_comp_equiv`) to reindex `{i // c i ∈ J ∪ {j}}` ≃ `{i // c i ∈ J} ⊕ {i // c i = j}`; centre telescoping | Finset.sum, Equiv.sumCongr | large |
| G5 NN lower bound | per-edge | | small |
| P1 NN tail | quarter-disc area, (1-A)^k, layer cake | `Integrable.integral_eq_integral_meas_lt` (Layercake.lean), Measure.pi product probability | large |
| P2 growth | exchangeability (`measurePreserving_piFinSuccAbove`), sums | | medium |
| P2(iv) lower bound | union bound | | medium |
| P3a coupling | Lebesgue on S split over cells + rescale; `Measure.map Phi (uniform.prod U) = U` | `MeasureTheory.Measure.pi`, `volume_preserving_...` / `Measure.map_smul`-style scaling | large |
| P3 stratification | map (J,Z) -> X, Fubini over discrete J, marginal of pi to subtype, scaling of L | `measurePreserving_piEquivPiSubtypeProd`, `Measure.map_apply` | large |
| P4 binomial ineq | Chebyshev, CS | `meas_ge_le_variance_div_sq`, `IndepFun.variance_sum`, `Probability/Distributions/Binomial.lean` (binomial measure, mean) | medium |
| ACL | liminf/limsup epsilon-management | Filter.liminf, rpow | medium |
| ES | induction on n with `piFinSuccAbove` + tensorization Var = E Var_0 + Var E_0 | Fubini, `variance_def'` | large |
| T2 | G1,G2,P1,ES | | medium |
| T3 | Chebyshev, Borel-Cantelli, sandwich | `MeasureTheory.measure_limsup_atTop_eq_zero`, `ae_eventually_notMem` | medium |
| law transfer (Omega->pi) | | `iIndepFun_iff_map_fun_eq_pi_map`, `infinitePi_eq_pi` | medium |

Staged fallbacks (all new in Lean, each already a clean theorem):
- **F1** (smallest): ACL as pure analysis with hypotheses P2/P4 as assumptions. Small-medium, doable in one night. Proof as in 2.6.
- **F2**: T1 = lim E L_n/sqrt n = beta (needs G1-G4, P1-P4). Hardest parts G4, P3. Large; plausibly 1-3 nights.
- **F3**: ES alone (M1). Independent of everything; also mathematically useful as a Mathlib contribution.
- **F4**: T2 + L^2 convergence in probability: needs F2 + F3.
- **F5**: full a.s. T. After F4 the extra work (2.8) is medium.
Without M3's G4/P3 nothing above F1/F3 can close. Honest estimate for one night of agent work: F1 and F3 plausible, P1/P2/G5 plausible, G2/G3 plausible, G4/P3 doubtful; the full T is a multi-night project (about 3000-5000 Lean lines).

## 4. Pitfalls

- Metric: `ℝ×ℝ` carries the sup metric; the frozen statement uses EuclideanSpace ℝ (Fin 2) with U := volume.restrict {x | ∀ i, x i ∈ Icc 0 1} (volume = 1; prove `IsProbabilityMeasure` by hand, via `EuclideanSpace.volume_preserving_measurableEquiv` to the pi measure). O'Keefe's euclidDist needs a bridge.
- Cells: G4 is stated for an arbitrary assignment into closed cells, so no half-open/floor-clipping issue; P3 uses the coupling index J.
- G3 with empty/singleton tuples and the n<=2 conventions; prove G2/G3 uniformly via `Fin` insertion, not via graph-theoretic Hamiltonian cycles.
- ES needs integrability: L is bounded by n sqrt2 on the square, so all L^2 hypotheses are free.
- Toolchain: O'Keefe code is v4.31, Mahdi v4.36; ours v4.38.0-rc2: port-check each copy; Apache-2.0 notices.
- Real power bookkeeping: kappa^{1/4}, sqrt, ceil; prefer stating ACL with explicit rpow constants and an inequality chain proved by `nlinarith`/`gcongr` rather than asymptotics.
- Azuma/McDiarmid in Mathlib has an off-by-one quirk (not used on this route).
- Literature: route is a Poisson-free variant of Steele; constants in P1 verified by direct computation and Monte Carlo (critic). Only the uniform-square case is claimed.
