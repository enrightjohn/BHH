import BHHLean.RandMST.Defs
import BHHLean.ClarkEvans.Cone

/-!
# Random Euclidean MST, degree-8 counting (R1 §2.2, `Cone`)

Pure planar algebra.  If nonzero vectors `p_u`, `u ∈ N`, satisfy the pairwise MST condition
`|p_u| ≤ |p_u'| ⟹ |p_u'| ≤ |p_u - p_u'|` then `|N| ≤ 8` (angles `≥ 60°` pairwise; Lean uses the
trig-free 8 classes `coneClass` of `ClarkEvans/Cone.lean`, so `K = 8`, not `6`).  NOTE `coneSet`
there is NOT the neighbour set; only `cone_same_class` is reused.
-/

namespace BHHLean

noncomputable section

/-- **Counting (R1 §2.2).** Squared form of the pairwise condition; `|N| ≤ 8`. -/
theorem card_le_eight_of_pair {ι : Type*} (N : Finset ι) (p : ι → ℝ × ℝ)
    (hp : ∀ u ∈ N, p u ≠ 0)
    (hpair : ∀ u ∈ N, ∀ u' ∈ N, u ≠ u' →
      (p u).1 ^ 2 + (p u).2 ^ 2 ≤ (p u').1 ^ 2 + (p u').2 ^ 2 →
      (p u').1 ^ 2 + (p u').2 ^ 2 ≤ ((p u').1 - (p u).1) ^ 2 + ((p u').2 - (p u).2) ^ 2) :
    N.card ≤ 8 := by
  classical
  have key : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → coneClass (p a) = coneClass (p b) →
      (p a).1 ^ 2 + (p a).2 ^ 2 ≤ (p b).1 ^ 2 + (p b).2 ^ 2 → False := by
    intro a ha b hb hab hc hle
    have h1 := hpair a ha b hb hab hle
    have h2 := cone_same_class (p a) (p b) (hp a ha) (hp b hb) hc
    have h3 : (p a).1 ^ 2 + (p a).2 ^ 2 ≤
        Real.sqrt (((p a).1 ^ 2 + (p a).2 ^ 2) * ((p b).1 ^ 2 + (p b).2 ^ 2)) := by
      apply Real.le_sqrt_of_sq_le
      have : 0 ≤ (p a).1 ^ 2 + (p a).2 ^ 2 := by positivity
      nlinarith
    nlinarith
  have hinj : Set.InjOn (fun u => coneClass (p u)) N := by
    intro u hu u' hu' h
    by_contra hne
    rcases le_total ((p u).1 ^ 2 + (p u).2 ^ 2) ((p u').1 ^ 2 + (p u').2 ^ 2) with hle | hle
    · exact key u hu u' hu' hne h hle
    · exact key u' hu' u hu (Ne.symm hne) h.symm hle
  calc N.card = (N.image (fun u => coneClass (p u))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Bool × Bool × Bool) := Finset.card_le_univ _
    _ = 8 := by simp

end

end BHHLean
