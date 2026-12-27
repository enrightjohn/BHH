import BHHLean.Defs
import BHHLean.TourGeom
import BHHLean.CellSubadd
import BHHLean.Growth

/-!
# P3a, P3: the coupling `X = (J + Z)/m` and the stratified cell identity (M4 §2.4)

SKELETON v2.
* `cellMap m (J, z) = (J + z)/m` coordinatewise; **P3a** `Φ_*(Unif ⊗ U) = U`.
* **P3** `∑ⱼ E L(x^j) = m · E a(N)`, `N ∼ Bin(n, m⁻²)`, where `x^j` is the subtuple with cell index
  `J_i = j`; only the marginal law of ONE cell count is used (no independence across cells).
* Consequence `a n ≤ m E a(N) + C' m` (P3a + P3 + G4 with `c = J`).

The binomial law is Mathlib's `ProbabilityTheory.binomial n p` (`p : unitInterval`); `cellProb m`
is `m⁻²` clamped to `[0,1]` so that no hypothesis is needed to form it.
-/

open MeasureTheory ProbabilityTheory

namespace BHHLean

noncomputable section

/-- The coupling map `Φ(J, z) = (J + z)/m` (coordinatewise), `J ∈ {0..m-1}²`, `z ∈ [0,1]²`. -/
def cellMap (m : ℕ) (q : (Fin m × Fin m) × Pt) : Pt :=
  (((q.1.1 : ℕ) + q.2.1) / m, ((q.1.2 : ℕ) + q.2.2) / m)

/-- Uniform probability on the `m²` cell indices (`m⁻² · counting`; a probability iff `m ≥ 1`). -/
def cellUniform (m : ℕ) : Measure (Fin m × Fin m) :=
  (((m : ENNReal) ^ 2)⁻¹) • Measure.count

/-- Law of the pair `(J, Z)`: uniform cell index times uniform point of the square. -/
def cellPair (m : ℕ) : Measure ((Fin m × Fin m) × Pt) :=
  (cellUniform m).prod unitSquareMeasure

/-- `m⁻²` as an element of the unit interval (clamped, so `cellProb 0 = 1` is junk). -/
def cellProb (m : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (((m : ℝ) ^ 2)⁻¹)

lemma coe_cellProb {m : ℕ} (hm : 0 < m) : (cellProb m : ℝ) = ((m : ℝ) ^ 2)⁻¹ := by
  sorry

lemma isProbabilityMeasure_cellUniform {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (cellUniform m) := by
  sorry

/-- For `z` in the square, `Φ(J, z)` lies within `√2/(2m)` of the centre of cell `J`
(so `J` is a legitimate assignment for G4). -/
lemma cellMap_near_centre {m : ℕ} (hm : 0 < m) (J : Fin m × Fin m) {z : Pt}
    (hz : z ∈ unitSquare) :
    euclidDist (cellMap m (J, z)) (cellCentre m J) ≤ Real.sqrt 2 / (2 * m) := by
  sorry

/-- **P3a (coupling lemma).** `Φ_*(Unif{0..m-1}² ⊗ U) = U` for `m ≥ 1`. -/
theorem cellMap_map {m : ℕ} (hm : 0 < m) :
    (cellPair m).map (cellMap m) = unitSquareMeasure := by
  sorry

/-- **P3a for `n` iid copies**: `(Φ(ω i))ᵢ ∼ unitSquarePi n` when `ω ∼ pi (cellPair m)`;
hence `a n = ∫ L (Φ ∘ ω)`. -/
theorem cellMap_pi_map {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (Measure.pi fun _ : Fin n => cellPair m).map (fun ω i => cellMap m (ω i)) =
      unitSquarePi n := by
  sorry

/-- Interface for P3 (and its consumers): the mean of `L_on` over iid uniform points indexed by a
finite type `ι` is `a (card ι)` (reindex `ι ≃ Fin (card ι)`, measure preserving, then
`euclidTourLengthOn_fin`). -/
theorem integral_euclidTourLengthOn_pi (ι : Type*) [Fintype ι] :
    ∫ z : ι → Pt, euclidTourLengthOn z ∂(Measure.pi fun _ : ι => unitSquareMeasure) =
      expectedTourLength (Fintype.card ι) := by
  sorry

/-- The integrand of P3 is measurable in `ω` (its index type `{i // (ω i).1 = j}` depends on `ω`;
without this the Bochner integral in `stratified_identity` could be junk `0`). -/
theorem measurable_stratumTour {m n : ℕ} (j : Fin m × Fin m) :
    Measurable (fun ω : Fin n → (Fin m × Fin m) × Pt =>
      euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i))) := by
  sorry

/-- The integrand of P3 is integrable (measurable and `≤ n √2` a.e.). -/
theorem integrable_stratumTour {m : ℕ} (n : ℕ) (hm : 0 < m) (j : Fin m × Fin m) :
    Integrable (fun ω : Fin n → (Fin m × Fin m) × Pt =>
      euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i)))
      (Measure.pi fun _ : Fin n => cellPair m) := by
  sorry

/-- **P3 (stratified cell identity).** `m ≥ 1`, `n ≥ 1`,
`∑ⱼ E L((Φ(ω i))_{i : J_i = j}) = m · E a(N)`, `N ∼ Bin(n, m⁻²)`. -/
theorem stratified_identity {m : ℕ} (n : ℕ) (hm : 0 < m) (hn : 1 ≤ n) :
    ∑ j : Fin m × Fin m,
      ∫ ω, euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i))
        ∂(Measure.pi fun _ : Fin n => cellPair m) =
      m * ∫ k, expectedTourLength k ∂(binomial n (cellProb m)) := by
  sorry

/-- **P3 consequence.** `a n ≤ m · E a(N) + C' m` (`C' = cellSubaddConst`),
for `N ∼ Bin(n, m⁻²)`. -/
theorem expectedTourLength_le_stratified {m : ℕ} (n : ℕ) (hm : 0 < m) (hn : 1 ≤ n) :
    expectedTourLength n ≤
      m * ∫ k, expectedTourLength k ∂(binomial n (cellProb m)) + cellSubaddConst * m := by
  sorry

end

end BHHLean
