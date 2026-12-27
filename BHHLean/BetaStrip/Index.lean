import BHHLean.Defs
import BHHLean.TourGeom
import BHHLean.Growth

/-!
# BetaStrip, module 1: strips, the snake reflection `Phi`, the augmented index type

Independent strip-expectation route (`docs/proofs/B2_strip_expectation.md`, `B2_REVIEW.md`,
`SKELETON_BS.md`).  NOTHING in `BHHLean/BetaStrip` may use `TourGeomAux_strip`,
`euclidTourLength_unitSquare_le(_aux)` or `expectedTourLength_le_strip`
(checked by `docs/proofs/strip_independence_check.lean`).

* `strip k y` = strip number of height `1/k` containing height `y` (top strip clipped);
* `Phi k (x, y) = (tau, y)` where `tau` is the orientation-corrected abscissa; `Phi` is an
  involution preserving `unitSquareMeasure`, so after applying `Phi` to all points the strip
  parity never appears again;
* `Ix n k = Fin n ⊕ (Fin k × Bool)`: real points plus virtual start/end points of each strip.
-/

open MeasureTheory

namespace BHHLean

namespace BetaStrip

noncomputable section

open scoped Classical

/-- Strip number of height `y` among `k` strips of height `1/k` (top strip clipped). -/
def strip (k : ℕ) (y : ℝ) : ℕ := min ⌊(k : ℝ) * y⌋₊ (k - 1)

/-- Centre height of strip `j`. -/
def cen (k j : ℕ) : ℝ := ((j : ℝ) + 1 / 2) / k

/-- Orientation-corrected abscissa: `x` on even strips, `1 - x` on odd strips. -/
def tau (k : ℕ) (p : Pt) : ℝ := if Even (strip k p.2) then p.1 else 1 - p.1

/-- Snake reflection `(x, y) ↦ (tau, y)`. -/
def Phi (k : ℕ) (p : Pt) : Pt := (tau k p, p.2)

lemma strip_lt {k : ℕ} (hk : 1 ≤ k) (y : ℝ) : strip k y < k := by
  unfold strip; omega

lemma strip_cen {k j : ℕ} (hj : j < k) : strip k (cen k j) = j := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 : (k : ℝ) * cen k j = (j : ℝ) + 1 / 2 := by
    unfold cen; field_simp
  unfold strip
  rw [h1]
  have : ⌊(j : ℝ) + 1 / 2⌋₊ = j := by
    rw [Nat.floor_eq_iff (by positivity)]; constructor <;> linarith
  rw [this]; omega

lemma cen_mem {k j : ℕ} (hj : j < k) : cen k j ∈ Set.Icc (0 : ℝ) 1 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
  unfold cen
  constructor
  · positivity
  · rw [div_le_one hk]; linarith

lemma Phi_Phi (k : ℕ) (p : Pt) : Phi k (Phi k p) = p := by
  unfold Phi tau
  simp only
  split_ifs <;> simp

lemma measurable_strip (k : ℕ) : Measurable (strip k) := by
  unfold strip
  exact (Nat.measurable_floor.comp (measurable_const.mul measurable_id)).min measurable_const

lemma measurable_tau (k : ℕ) : Measurable (tau k) := by
  unfold tau
  refine Measurable.ite ?_ measurable_fst (measurable_const.sub measurable_fst)
  exact ((measurable_strip k).comp measurable_snd) (MeasurableSet.of_discrete (s := {m : ℕ | Even m}))

lemma measurable_Phi (k : ℕ) : Measurable (Phi k) :=
  (measurable_tau k).prodMk measurable_snd

lemma Phi_mem_unitSquare (k : ℕ) {p : Pt} (hp : p ∈ unitSquare) : Phi k p ∈ unitSquare := by
  unfold Phi tau unitSquare at *
  simp only [Set.mem_prod, Set.mem_Icc] at *
  refine ⟨?_, hp.2⟩
  split_ifs
  · exact hp.1
  · constructor <;> linarith [hp.1.1, hp.1.2]

lemma map_one_sub_restrict_Icc :
    Measure.map (fun x : ℝ => 1 - x) (volume.restrict (Set.Icc (0 : ℝ) 1)) =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have h := (volume : Measure ℝ).measurePreserving_sub_left (1 : ℝ)
  have hm : MeasurableEmbedding (fun x : ℝ => 1 - x) :=
    (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding
  have hs : (fun x : ℝ => 1 - x) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
  have := hm.restrict_map (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1)
  rw [hs, h.map_eq] at this
  exact this.symm

/-- `Phi` preserves the uniform measure on the square (reflection `x ↦ 1 - x` on odd strips). -/
theorem Phi_measurePreserving (k : ℕ) :
    MeasurePreserving (Phi k) unitSquareMeasure unitSquareMeasure := by
  set ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1) with hν
  let g : ℝ → ℝ → ℝ := fun y x => if Even (strip k y) then x else 1 - x
  have hgm : Measurable (Function.uncurry g) := by
    unfold Function.uncurry
    refine Measurable.ite ?_ measurable_snd (measurable_const.sub measurable_snd)
    exact ((measurable_strip k).comp measurable_fst)
      (MeasurableSet.of_discrete (s := {m : ℕ | Even m}))
  have hg : ∀ᵐ y ∂ν, Measure.map (g y) ν = ν := by
    refine Filter.Eventually.of_forall fun y => ?_
    by_cases h : Even (strip k y)
    · simp only [g, h, ite_true]; exact Measure.map_id
    · simp only [g, h, ite_false]; exact map_one_sub_restrict_Icc
  have hsk := (MeasurePreserving.id ν).skew_product hgm hg
  have hsw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) unitSquareMeasure (ν.prod ν) :=
    Measure.measurePreserving_swap
  have hsw' : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (ν.prod ν) unitSquareMeasure :=
    Measure.measurePreserving_swap
  have := hsw'.comp (hsk.comp hsw)
  convert this using 1
  funext p
  simp [Phi, tau, g]

/-- Applying `Phi` coordinatewise preserves the iid law. -/
theorem unitSquarePi_map_Phi (n k : ℕ) :
    MeasurePreserving (fun (p : Fin n → Pt) i => Phi k (p i)) (unitSquarePi n) (unitSquarePi n) :=
  measurePreserving_pi _ _ (fun _ => Phi_measurePreserving k)

/-- Expectations of `Phi`-images equal expectations of the iid sample. -/
theorem integral_comp_Phi (n k : ℕ) (g : (Fin n → Pt) → ℝ) (hg : Measurable g) :
    ∫ p, g (fun i => Phi k (p i)) ∂(unitSquarePi n) = ∫ q, g q ∂(unitSquarePi n) :=
  by
  have hm := (unitSquarePi_map_Phi n k)
  have hmeas : Measurable (fun (p : Fin n → Pt) i => Phi k (p i)) :=
    measurable_pi_iff.mpr fun i => (measurable_Phi k).comp (measurable_pi_apply i)
  conv_rhs => rw [← hm.map_eq]
  exact (integral_map hmeas.aemeasurable hg.aestronglyMeasurable).symm

theorem integrable_comp_Phi (n k : ℕ) {g : (Fin n → Pt) → ℝ}
    (hg : Integrable g (unitSquarePi n)) :
    Integrable (fun p => g (fun i => Phi k (p i))) (unitSquarePi n) := by
  have hm := unitSquarePi_map_Phi n k
  have hmeas : Measurable (fun (p : Fin n → Pt) i => Phi k (p i)) :=
    measurable_pi_iff.mpr fun i => (measurable_Phi k).comp (measurable_pi_apply i)
  rw [← hm.map_eq] at hg
  exact (integrable_map_measure hg.aestronglyMeasurable hmeas.aemeasurable).1 hg

/-! ## The augmented index type -/

/-- Real points `inl i` and the virtual start `inr (j, false)` / end `inr (j, true)` of strip `j`. -/
abbrev Ix (n k : ℕ) : Type := Fin n ⊕ (Fin k × Bool)

/-- Points of the augmented family in `Phi`-coordinates (`x`-coordinate is `tau`):
real points as given, start `(0, cen j)`, end `(1, cen j)`. -/
def augPt {n : ℕ} (k : ℕ) (q : Fin n → Pt) : Ix n k → Pt
  | Sum.inl i => q i
  | Sum.inr (j, false) => (0, cen k j)
  | Sum.inr (j, true) => (1, cen k j)

/-- Strip of an augmented point. -/
def augStrip {n : ℕ} (k : ℕ) (q : Fin n → Pt) : Ix n k → ℕ
  | Sum.inl i => strip k (q i).2
  | Sum.inr (j, _) => j

/-- Rank inside a strip: start `0`, real `1`, end `2`. -/
def augRank {n k : ℕ} : Ix n k → ℕ
  | Sum.inl _ => 1
  | Sum.inr (_, false) => 0
  | Sum.inr (_, true) => 2

/-- Injective tie-break index. -/
def augIdx {n k : ℕ} : Ix n k → ℕ
  | Sum.inl i => i
  | Sum.inr (j, b) => n + 2 * j + (if b then 1 else 0)

lemma augIdx_injective {n k : ℕ} : Function.Injective (augIdx (n := n) (k := k)) := by
  rintro (i | ⟨j, b⟩) (i' | ⟨j', b'⟩) h
  · simp only [augIdx] at h; rw [Fin.ext h]
  · have := i.2; cases b' <;> simp [augIdx] at h <;> omega
  · have := i'.2; cases b <;> simp [augIdx] at h <;> omega
  · cases b <;> cases b' <;> simp [augIdx] at h ⊢ <;> omega

/-- Within-strip sort key `(rank, tau, idx)`, lexicographic; injective. This is the stable-sort
key of the review (ties in `tau` among real points are broken by the index). -/
def augKey {n : ℕ} (k : ℕ) (q : Fin n → Pt) (a : Ix n k) : Lex (ℕ × Lex (ℝ × ℕ)) :=
  toLex (augRank a, toLex ((augPt k q a).1, augIdx a))

/-- Global sort key `(strip, key)`. -/
def augGKey {n : ℕ} (k : ℕ) (q : Fin n → Pt) (a : Ix n k) :
    Lex (ℕ × Lex (ℕ × Lex (ℝ × ℕ))) :=
  toLex (augStrip k q a, augKey k q a)

lemma augKey_injective {n : ℕ} (k : ℕ) (q : Fin n → Pt) : Function.Injective (augKey k q) := by
  intro a b h
  unfold augKey at h
  have h2 := congrArg (fun z => (ofLex (ofLex z).2).2) h
  simp only [ofLex_toLex] at h2
  exact augIdx_injective h2

lemma augGKey_injective {n : ℕ} (k : ℕ) (q : Fin n → Pt) : Function.Injective (augGKey k q) := by
  intro a b h
  unfold augGKey at h
  have h2 := congrArg (fun z => (ofLex z).2) h
  simp only [ofLex_toLex] at h2
  exact augKey_injective k q (by simpa using h2)

/-- `a'` is the immediate successor of `a` for an injective key. -/
def IsSucc {ι K : Type*} [LinearOrder K] (key : ι → K) (a b : ι) : Prop :=
  key a < key b ∧ ∀ c, ¬ (key a < key c ∧ key c < key b)

/-- Within-strip immediate successor (the edges of Lemma D, type (a)). -/
def IsSuccIn {n : ℕ} (k : ℕ) (q : Fin n → Pt) (a b : Ix n k) : Prop :=
  augStrip k q a = augStrip k q b ∧ augKey k q a < augKey k q b ∧
    ∀ c, ¬ (augStrip k q c = augStrip k q a ∧ augKey k q a < augKey k q c ∧
      augKey k q c < augKey k q b)

/-- Edge weight `f (Δτ, Δy)` for an augmented pair, in `Phi`-coordinates. -/
def augEdge {n : ℕ} (k : ℕ) (q : Fin n → Pt) (f : ℝ → ℝ → ℝ) (a b : Ix n k) : ℝ :=
  f ((augPt k q b).1 - (augPt k q a).1) ((augPt k q b).2 - (augPt k q a).2)

/-- **Successor sum**: `∑` over within-strip successor pairs of `f (Δτ, Δy)`. -/
def succSum {n : ℕ} (k : ℕ) (f : ℝ → ℝ → ℝ) (q : Fin n → Pt) : ℝ :=
  ∑ a, ∑ b, if IsSuccIn k q a b then augEdge k q f a b else 0

/-- Euclidean edge length in `Phi`-coordinates. -/
def dEdge (t u : ℝ) : ℝ := Real.sqrt (t ^ 2 + u ^ 2)

/-- `L(p)` is bounded by the tour of the augmented family (`inl` is an injective subfamily). -/
theorem euclidTourLength_le_aug {n k : ℕ} (p : Fin n → Pt) (x : Ix n k → Pt)
    (hx : ∀ i, x (Sum.inl i) = p i) : euclidTourLength p ≤ euclidTourLengthOn x := by
  set e := Fintype.equivFin (Ix n k) with he
  set y : Fin (Fintype.card (Ix n k)) → Pt := x ∘ e.symm with hy
  have h1 : euclidTourLengthOn x = euclidTourLength y := by
    rw [← euclidTourLengthOn_fin, ← euclidTourLengthOn_comp_equiv e.symm x]
  have h2 : p = y ∘ (fun i => e (Sum.inl i)) := by
    funext i; simp [hy, hx]
  rw [h1, h2]
  exact euclidTourLength_comp_le y _ (fun i j hij => by
    have := e.injective hij
    exact Sum.inl_injective this)

end

end BetaStrip

end BHHLean
