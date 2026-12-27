# T1: moment ladder, complete convergence, sub-exponential tail of L_n (paper proof + Lean plan)

Route A of `ThesisNotes/projects/BHHLean/scout_F1_tail.md`: Efron-Stein (comparison form, already proved) applied to powers of Z-m. No new probability theory. Self-derived; every constant below is explicit and was checked numerically (`T1_pointwise_check.py`, see Section 5).

## 0. Notation

S = unit square, mu any probability law with mu(S^c) = 0 (uniform is a special case). n >= 2, X_1..X_n iid mu, L = `euclidTourLength`, Z = L(X), m = EZ, a = Z - m.
Z_i = L(X_{-i}) (`x o i.succAbove`; i-free), d_i = `nnDist x i`, delta_i = Z - Z_i, b = 2 sqrt 2.
Z is bounded (<= n sqrt 2), so every moment is finite.

## 1. Statements

**S0.** For every mu on S and n >= 2: E(Z-m)^4 <= C_4 := 10240.
**S0'** (complete convergence). Let beta with E_mu L_n/sqrt n -> beta (`hbeta`; for uniform this is `bhh_existence`, for densities `Dens` D-main with beta*int sqrt f). Then for every eps > 0, sum_n P(|L_n/sqrt n - beta| > eps) < infinity, where P is the law mu^n of the n-sample alone. Consequently for ANY probability space and ANY array X^(n) : Omega -> S^n (n = 1,2,..., no nesting, no independence between different n) with each X^(n) ~ mu^n: L(X^(n))/sqrt n -> beta a.s.
**S1.** For every mu on S, n >= 2, k >= 1: ||Z-m||_{2k} <= 7k. Hence for all t >= 0 (two-sided, uniform in n, mu):
P(|Z-m| >= t) <= 4 * 2^(-t/7) = 4 exp(-t/C), C = 7/ln 2 < 10.1.
Corollary: P(|L_n/sqrt n - beta| > eps) <= 4 * 2^(-eps sqrt n/14) for n >= n_0(eps), summable too.

Not claimed: Gaussian tail (see Section 6).

## 2. Deterministic inputs (all in the repo)

(D1) 0 <= delta_i <= 2 d_i (`euclidTourLength_succAbove_le`, `euclidTourLength_le_succAbove_add`, needs n-1 >= 1).
(D2) d_i <= sqrt 2 on S, so delta_i <= b.
(D3) sum_i d_i^2 <= 8 (`sum_nnDist_sq_le`, pointwise on S^n), so **sum_i delta_i^2 <= 32 pointwise**.
(D4) Z_i - m = a - delta_i, with delta_i in [0,b].

## 3. Proofs

### 3.1 Pointwise inequality (P)
Claim: a real, k >= 1, delta_i in [0,b], sum delta_i^2 <= 32. Then sum_i (a^k - (a-delta_i)^k)^2 <= 32 k^2 (|a|+b)^(2k-2).
Proof. x^k - y^k = (x-y) sum_{j<k} x^j y^(k-1-j), each of the k terms has modulus <= M^(k-1), M = max(|x|,|y|). With x = a, y = a - delta_i: |x-y| = delta_i and M <= |a| + delta_i <= |a|+b. So (a^k-(a-delta_i)^k)^2 <= k^2 delta_i^2 (|a|+b)^(2k-2); sum over i. (k=1: exponent 0, reads sum delta_i^2 <= 32.) QED

### 3.2 One ladder step (E)
Apply `variance_le_sum_integral_sq_sub mu` with f = a^k (as a function of the sample, measurable, bounded) and g_i = (Z_i - m)^k (measurable, bounded, i-free). Using (D4),(P):
Var(a^k) <= sum_i E(a^k - (a-delta_i)^k)^2 <= 32 k^2 E(|a|+b)^(2k-2).
Var(a^k) = E a^(2k) - (E a^k)^2. Hence for all k >= 1:
(E) E a^(2k) <= (E a^k)^2 + 32 k^2 E(|a|+b)^(2k-2).

### 3.3 S0
k = 1: E a^2 = Var Z <= 32 (this is `variance_euclidTourLength_le_gen`; D-Var). So N_1 := ||a||_2 <= sqrt 32 = 2b.
k = 2: (E a^2)^2 <= 1024, and by Minkowski (probability measure, ||1||_2 = 1) E(|a|+b)^2 <= (N_1+b)^2 <= (6 sqrt 2)^2 = 72. So E a^4 <= 1024 + 128*72 = 10240. QED

### 3.4 S0' (complete convergence)
m_n := E L_n. Fix eps > 0; by hbeta pick n_0 with |m_n/sqrt n - beta| <= eps/2 for n >= n_0. For n >= max(n_0,2):
{|L_n/sqrt n - beta| > eps} subset {|L_n - m_n| > eps sqrt n/2}, so by Markov with S0
P <= E a^4 / (eps sqrt n/2)^4 <= 16 C_4/(eps^4 n^2) = 163840/(eps^4 n^2).
Summable (finitely many earlier terms are <= 1). Array statement: Borel-Cantelli, first lemma (`measure_limsup_atTop_eq_zero`, as in `AlmostSure.lean`), which needs no independence and no relation between different n: for each eps = 1/j, a.s. only finitely many n have |L(X^(n))/sqrt n - beta| > 1/j; intersect over j. QED
(Law transfer: P(L(X^(n)) in A) = mu^n(L in A) since X^(n) ~ mu^n; same `Measure.map` step as in `AlmostSureGen`.)

### 3.5 S1
N_k := ||a||_{2k} = (E a^(2k))^(1/(2k)).
**Ladder.** For k >= 2: (E a^k)^2 <= (E|a|^k)^2 <= N_{k-1}^(2k), by Lyapunov (probability measure; k <= 2k-2 iff k >= 2). And E(|a|+b)^(2k-2) <= (N_{k-1}+b)^(2k-2) by Minkowski. So (E) gives
(*) N_k^(2k) <= N_{k-1}^(2k) + 32 k^2 (N_{k-1} + b)^(2k-2), k >= 2; N_1 <= 2b = 4 sqrt 2 < 7.
**Induction: N_k <= 7k.** Base k = 1 above. Step k >= 2: assume N_{k-1} <= C(k-1), C = 7 (>= 2b = 5.66, so b <= C/2). The right side of (*) is increasing in N_{k-1}, so
N_k^(2k) <= (C(k-1))^(2k) + 32k^2 (C(k-1) + C/2)^(2k-2) = C^(2k-2) [ C^2 (k-1)^(2k) + 32 k^2 (k-1/2)^(2k-2) ].
Need [..] <= C^2 k^(2k), i.e. (K): 32 k^2 (k-1/2)^(2k-2) <= C^2 (k^(2k) - (k-1)^(2k)).
Proof of (K): LHS = 32 k^(2k) (1-1/(2k))^(2k-2) <= 32 k^(2k). For the right: (1-1/k)^(k-1) = (1+1/(k-1))^(-(k-1)) <= 1/2 (Bernoulli: (1+1/(k-1))^(k-1) >= 2), so (1-1/k)^(2k) <= (1/4)(1-1/k)^2 <= 1/4, hence k^(2k) - (k-1)^(2k) >= (3/4) k^(2k). Then C^2 * 3/4 = 36.75 >= 32. QED(K), so N_k <= Ck.
**Tail.** Markov on a^(2k): P(|a| >= t) <= (N_k/t)^(2k) <= (7k/t)^(2k). If t < 14 the claimed bound 4*2^(-t/7) > 1. If t >= 14 take k = floor(t/14) >= 1: 7k/t <= 1/2 so P <= 4^(-k) < 4^(1 - t/14) = 4 * 2^(-t/7), since k > t/14 - 1. QED
(Choosing k = floor(t/(7e)) gives e^2 exp(-2t/(7e)), C = 7e/2 = 9.51, marginally better; not worth the exp in Lean.)
Remark: the same bound holds for the n=1 and n=0 trivial cases (Z = 0).

## 4. Lean plan (new folder `BHHLean/Tail/`; one import line per top module appended to `BHHLean.lean`)

Reused: `variance_le_sum_integral_sq_sub`, `variance_euclidTourLength_le_gen`, `memLp_euclidTourLength_gen`, `ae_mem_unitSquare_pi_gen`, `euclidTourLength_succAbove_le`, `_le_succAbove_add`, `sum_nnDist_sq_le`, `nnDist_nonneg`; Mathlib `eLpNorm_add_le`, `eLpNorm_le_eLpNorm_of_exponent_le`, `mul_meas_ge_le_integral_of_nonneg`, `one_add_mul_le_pow`, `geom_sum₂_mul`, `measure_limsup_atTop_eq_zero`.

1. `Tail/Pointwise.lean` (pure reals, ~120 lines).
 - `abs_pow_sub_pow_le (x y : ℝ) (k : ℕ) : |x^(k+1) - y^(k+1)| ≤ (k+1) * |x-y| * (max |x| |y|)^k`
 - `sum_sq_pow_sub_le {ι} [Fintype ι] (a b : ℝ) (hb : 0 ≤ b) (δ : ι → ℝ) (h0 : ∀ i, 0 ≤ δ i) (hb' : ∀ i, δ i ≤ b) (hV : ∑ i, δ i ^ 2 ≤ 32) (k : ℕ) (hk : 1 ≤ k) : ∑ i, (a^k - (a - δ i)^k)^2 ≤ 32 * k^2 * (|a| + b)^(2*k-2)`
 - `key_numeric (k : ℕ) (hk : 2 ≤ k) : 32 * (k:ℝ)^2 * ((k:ℝ) - 1/2)^(2*k-2) ≤ 49 * ((k:ℝ)^(2*k) - ((k:ℝ)-1)^(2*k))` (via the Bernoulli step above; cast-heavy but elementary)
 - `ladder_le (N : ℕ → ℝ) (h0 : ∀ k, 0 ≤ N k) (h1 : N 1 ≤ 4 * √2) (hstep : ∀ k, 2 ≤ k → N k ^ (2*k) ≤ N (k-1) ^ (2*k) + 32 * k^2 * (N (k-1) + 2*√2) ^ (2*k-2)) : ∀ k, 1 ≤ k → N k ≤ 7 * k` (strong form: induction using `pow_le_pow_left`, `le_of_pow_le_pow_left`)
2. `Tail/Moments.lean` (~200 lines). With `cen μ n x := euclidTourLength x - ∫ y, euclidTourLength y ∂(Measure.pi fun _ : Fin n => μ)`:
 - `lyapunov_integral`, `minkowski_shift`: for bounded measurable f on a probability space, `(∫ |f|^p)^(1/p) ≤ (∫ |f|^q)^(1/q)` (1 ≤ p ≤ q) and `(∫ (|f|+b)^p)^(1/p) ≤ (∫ |f|^p)^(1/p) + b` (via `MemLp.eLpNorm_eq_integral_rpow_norm`; this conversion is the only Lp bookkeeping).
 - `moment_step (μ) (hμ : μ unitSquareᶜ = 0) (hn : 2 ≤ n) (hk : 1 ≤ k) : ∫ cen^(2k) ≤ (∫ cen^k)^2 + 32 k^2 ∫ (|cen| + 2√2)^(2k-2)` (the ES application; copy the `g_i`, `hgm`, `hgL`, `hg`, `hae` boilerplate of `variance_euclidTourLength_le_gen`; pointwise step via `sum_sq_pow_sub_le` with `δ i = euclidTourLength x - euclidTourLength (x ∘ i.succAbove)`, valid on the a.e. set `ae_mem_unitSquare_pi_gen`).
 - `fourth_moment_le : ∫ (cen μ n x)^4 ∂(pi μ) ≤ 10240`.
 - `lpNorm_cen_le (k ≥ 1) : (∫ |cen|^(2k))^(1/(2k)) ≤ 7k`.
3. `Tail/Tail.lean` (~100 lines): `tail_le (t : ℝ) (ht : 0 ≤ t) : (Measure.pi μ).real {x | t ≤ |cen μ n x|} ≤ 4 * 2^(-t/7)`; choice `k = ⌊t/14⌋₊`, the t < 14 case trivial.
4. `Tail/CompleteConv.lean` (~120 lines): 
 `theorem summable_prob_dev (μ) (hμ) (β) (hβ : Tendsto (fun n => (∫ x, euclidTourLength x ∂Measure.pi (fun _ : Fin n => μ)) / √n) atTop (𝓝 β)) (ε : ℝ) (hε : 0 < ε) : Summable fun n => (Measure.pi fun _ : Fin n => μ).real {x | ε < |euclidTourLength x / √n - β|}`
 `theorem ae_tendsto_array (…) {Ω} (P) [IsProbabilityMeasure P] (X : ∀ n, Ω → (Fin n → Pt)) (hX : ∀ n, Measurable (X n)) (hlaw : ∀ n, P.map (X n) = Measure.pi fun _ => μ) : ∀ᵐ ω ∂P, Tendsto (fun n => euclidTourLength (X n ω) / √n) atTop (𝓝 β)`
 Instances: `μ = unitSquareMeasure` with `bhh_existence`; `μ = dens f` with `bhh_density_unconditional` (hbeta from D-main).
Size: S0 + S0' about 250-300 lines; S1 adds about 250. One swarm-day total, as in the scout.

## 5. Numerical check (`docs/proofs/T1_pointwise_check.py`, exact TSP by brute force, n <= 8)
- 1500 point sets (uniform, 2-cluster, 4 corners with ties, close pairs): (D1) 0 <= delta_i <= 2 d_i, delta_i <= b, packing sum d_i^2 <= 8 all hold; max sum delta_i^2 observed = 16 (bound 32).
- (P): 90000 (point set, a in [-30,30], k <= 12) checks plus 300000 adversarial (delta_i in [0,b], sum <= 32, including four delta_i = b where sum = 32 exactly): 0 violations.
- (K) exact rational arithmetic for k = 2..2000: 0 violations; max (1-1/k)^(2k) = 0.135 <= 1/4. Iterating the recursion (*) with equality from N_1 = 4 sqrt 2: N_k/k <= 5.657 for k <= 400 (so 7 has slack); E a^4 bound 10240.
- Tail rounding (4 * 2^(-t/7) vs (7k/t)^(2k), k = floor(t/14)): 0 violations on t in (0,1000).
- Monte Carlo n = 7 uniform: E a^2 = 0.13, E a^4 = 0.05, so C_4 is far from sharp (only the form matters).

## 6. Pitfalls and honesty
- Use the SAME m for Z and Z_i (g_i = (Z_i - m)^k); centring Z_i at E Z_i breaks (D4).
- n >= 2 guard (G2 and packing need n-1 >= 1); n <= 1 trivial.
- k odd: E a^k can be negative; use |E a^k| <= E|a|^k before Lyapunov.
- Lyapunov step k -> 2k-2 needs k >= 2; k = 2 is equality-type (E a^2 = N_1^2). The base k = 1 must come from D-Var, not from (*).
- Minkowski with the constant b needs a PROBABILITY measure (||b||_p = b).
- The ladder loses a factor k per step (ES on a^k gives k^2 where a Gaussian would need k): the honest ceiling is exp(-t/C), NOT exp(-t^2/C). Gaussian upper tail needs the entropy method (scout Route B, 2-4 days); two-sided Gaussian is Rhee-Talagrand (multi-week). If the thesis cites a Gaussian tail, S1 is a weaker substitute and needs approval (no-deviation rule).
- S0'/S1 are for the sample alone; the array statement uses only Borel-Cantelli, hence no coupling between n's. For nested samples the existing a.s. theorem already holds.
- hbeta is a hypothesis of S0' (and of the corollary of S1): the tail concerns L_n - E L_n; centring at beta*sqrt n needs |E L_n - beta sqrt n| = o(sqrt n) only, no rate.
- Dimension d (not proved here): delta_i <= 2d_i, sum delta_i^2 <= 4 (sum d_i^d)^(2/d) n^(1-2/d) <= C n^(1-2/d) =: v_n (Holder + packing); same ladder with 32 -> v_n gives E a^4 <~ v_n^2 (b is lower order for v_n >= 1), P(|L_n/n^((d-1)/d) - beta| > eps) <~ n^(-2): summable. Needs the Dim packing lemma (`sum d_i^d <= C`), check before relying on it.

## 7. Verdict
Paper proofs complete with explicit constants: S0 (C_4 = 10240, any law on S), complete convergence (needs only hbeta), S1 (||Z-m||_{2k} <= 7k, P(|Z-m| >= t) <= 4*2^(-t/7)). All reduce to the proved `variance_le_sum_integral_sq_sub`, the proved deterministic inputs D1-D3, and elementary real inequalities. No Mathlib gap. Feasible in one swarm-day (about 500 Lean lines); main risk is `eLpNorm`/`rpow` bookkeeping, not mathematics. Not a path to Gaussian concentration.
