# REVIEW D: adversarial statement review, Track D (BHH in dimension d >= 2)

Scope: `BHHLean/Dim/*` (11 modules + Defs). `grep` finds exactly 3 `sorry` (CellSubadd x2, NNTail x1), no `axiom`/`admit`/`native_decide`.
`#print axioms bhh_existence_dim` = {propext, sorryAx, choice, Quot.sound}; `exists_iid_uniform_sequence` is sorry-free.
Dens/Dim cross-imports: none (Dens untouched here; see REVIEW_F). Scratch: `/tmp/revD/{psi,p1}.py` (`python3 -I`).

## Verdict: no required fixes. All 3 sorry-statements are true as stated; the DAG closes; nothing vacuous.

## Per-statement checks
- `exists_cell_index` (d>=1, m>=1): TRUE. Edge cases: m=1 (single cell, psi=0), d=1 (psi=j/m, range (m-1)/m<=2) fine; real index so no
  injectivity needed (equal psi forces centre distance 0, impossible for distinct cells). Weights w_d=1/m, w_i=1/m+(d-i)(m-1)/m+(m-1)sum_{l>i}w_l.
  Lipschitz (proof sketch, exact): first differing coord i, step delta>=1: psi diff >= (delta-1)w_i+1/m+(d-i)(m-1)/m >= l1 >= l2.
  Range, CLOSED FORM (new, handy for Lean): with t=d-1, R_t:=psi_max=(m-1)sum w = 2m^t - (m-1)t/m - (m+1)/m <= 2 m^t
  (induction R_t = m R_{t-1} + (m-1)(1+t(m-1))/m; R_0=(m-1)/m). Numerics: exhaustive d<=5,m<=6 (exact Fractions) Lipschitz+range; range d<=12, m<=1000;
  200k random pairs d,m<=9: 0 violations. Quantifier order (exists psi, then forall j j') is the strong one and holds.
- `euclidTourLength_unitCube_le` (d>=2, all n, points everywhere in `unitCube`): TRUE. n=0: L=0<=c*0^alpha=0 (alpha>0, so 0^alpha=0, fine); n=1: L=0;
  n=2: L=2|x-y|<=2 sqrt d << c_S 2^alpha. Proof route consistent: m=ceil(n^(1/d))<=2n^(1/d) for n>=1; `cellOf_near_centre` is proved (hypothesis of G4 is
  satisfied everywhere, no a.e. needed); `euclidTourLength_le_card_mul` valid for k=0,1,2 (cycle with sigma=1). Constant arithmetic:
  sqrt d n/m <= sqrt d n^alpha and C' m^(d-1) <= 2(2+sqrt d) 2^(d-1) n^alpha, sum = sqrt d + 2^d(2+sqrt d) = stripConst. Matches `stripConst` exactly.
- `integral_nnDistTo_sq_le` (d>=2, k>=1, `nnLaw` = uniform z x k iid): TRUE, with C=d(4d+2). k=1: E d^2<=d fine. Re-derived layer cake: s<=1/4 part
  d/(d-1) c^(-2/d); s in (1/4,d] uses tail monotone at r=1/2 and e^(-y)<=y^(-2/d) (sup y^q e^-y=(q/e)^q<=1 for q<=1); total (2+4d)c^(-2/d), c^(-2/d)=d k^(-2/d).
  Numeric: integral of the exact tail bound vs d(4d+2)k^(-2/d), d=2..8, k=1..1e12: max ratio 0.43 (never exceeded); MC d=2,3,5, k<=200: true E d^2 is 50-100x below.
  Measurability/integrability of `nnDistTo` already proved (`integrable_nnDistTo_sq`); real exponent `-(2/(d:ℝ))` is cast before dividing; k>=1 hypothesis avoids the empty-inf junk.

## DAG closure
- Consumers of P1: `integral_nnDistTo_le` (proved from sq via AM-GM), Growth succ/add bounds (a(k+1)-a(k)<=2E d), Variance (Efron-Stein, n>=2). Consumers of S:
  `expectedTourLength_le_strip` -> `expectedTourLength_le_pow` -> P4/ACL, and the upper end `beta <= stripConst d` in `exists_tendsto_expectedTourLength_div_pow`.
  G4 (`euclidTourLength_cells_le`, proved from `exists_cell_index` + `cells_induction`): merge cost 2(psi_b + #S sqrt d/m) <= 2(2+sqrt d) m^(d-1) using psi_b<=2m^(d-1), #S<=m^d;
  empty-cell and n=0 cases handled; hypotheses `hx` only need closeness to centres. Lower bound `bhhLower` and the L2/a.s. glue (`bhh_existence_dim`) are sorry-free modulo these 3.
- Statement faithfulness: `IsBHHConstant d`/`IsBHHConstantL2 d` quantify over all probability spaces with law `volume.restrict (unitCube d)`, exponent `((d:ℝ)-1)/d` cast first,
  `euclidDist` (not the sup `dist`) used throughout, bridge `toE` proved. Non-vacuity proved (`exists_iid_uniform_sequence`, `infinitePi`). d=1 and d=0 are excluded by `hd : 2 <= d`
  where it matters; `exists_cell_index`/G4 accept d>=1 and remain true.

## Notes (non-blocking)
1. `beta <= stripConst d` is weaker than a "C_d" thesis constant; SKELETON_D already flags it. Any later statement of the thesis upper bound needs a separate lemma.
2. `BHHLean.lean` imports `Dim.CellSubadd`/`Dim.NNTail`, so root build carries sorry warnings until the 3 are closed (same as Dens.Future).
3. Lean hints: for `exists_cell_index` define psi by `Fin.cons`-style recursion on d or via `∑ i, w i * j i` with `w` from a `Finset.sum`-over-tail recursion; use the closed form above for the range.
