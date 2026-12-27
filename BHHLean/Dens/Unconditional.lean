import BHHLean.Dens.UpperDensity
import BHHLean.Main

/-!
# Unconditional upper bound for densities

`bhh_existence` supplies `β` with `IsBHHConstant β`; `Dens.bhh_density_upper` then gives, for every
density `f` and every iid sequence of law `dens f`, a.s. `limsup L_n/√n ≤ β ∫_S √f`.
Also: `√f` is integrable on `S`, so `sqrtInt f` is a genuine integral (not the junk value `0`).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

namespace Dens

noncomputable section

/-- `sqrtInt f` is the integral of an integrable nonnegative function (not a junk `0`). -/
theorem sqrtInt_isIntegral {f : Pt → ℝ} (hf : IsDens f) :
    IntegrableOn (fun x => Real.sqrt (f x)) unitSquare ∧
    (∀ x, 0 ≤ Real.sqrt (f x)) ∧
    sqrtInt f = ∫ x in unitSquare, Real.sqrt (f x) :=
  ⟨integrableOn_sqrt hf, fun _ => Real.sqrt_nonneg _, rfl⟩

theorem sqrtInt_nonneg (f : Pt → ℝ) : 0 ≤ sqrtInt f :=
  setIntegral_nonneg measurableSet_unitSquare fun _ _ => Real.sqrt_nonneg _

/-- `∫_S √f ≤ (area S + ∫_S f)/2 = 1`, from `√f ≤ (1+f)/2`. -/
theorem sqrtInt_le_one {f : Pt → ℝ} (hf : IsDens f) : sqrtInt f ≤ 1 := by
  have hfin := volume_unitSquare_lt_top
  have h1 : IntegrableOn (fun x => (1 + f x) / 2) unitSquare :=
    ((integrableOn_const hfin.ne).add hf.integrableOn).div_const 2
  have hle : sqrtInt f ≤ ∫ x in unitSquare, (1 + f x) / 2 :=
    setIntegral_mono_on (integrableOn_sqrt hf) h1 measurableSet_unitSquare fun x _ => by
      have h0 := hf.nonneg x
      nlinarith [Real.sq_sqrt h0, sq_nonneg (Real.sqrt (f x) - 1)]
  have hvol : volume.real unitSquare = 1 := by
    rw [Measure.real, unitSquare, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have : ∫ x in unitSquare, (1 + f x) / 2 = 1 := by
    rw [integral_div, integral_add (integrableOn_const hfin.ne) hf.integrableOn, hf.integral_eq_one]
    simp [hvol]
  linarith

/-- **Unconditional D-up.**  There is a BHH constant `β > 0` such that for every density `f`
and every iid sequence of law `dens f`, a.s. `limsup L_n/√n ≤ β ∫_S √f`. -/
theorem bhh_density_upper_unconditional :
    ∃ β : ℝ, 0 < β ∧ IsBHHConstant β ∧ ∀ f : Pt → ℝ, IsDens f →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Pt), (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = dens f) →
        ∀ᵐ ω ∂P, limsup
          (fun n : ℕ => euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n) atTop
            ≤ β * sqrtInt f := by
  obtain ⟨β, hlow, -, h, -⟩ := bhh_existence
  refine ⟨β, lt_of_lt_of_le ?_ hlow, h, fun f hf Ω _ P _ X hX hind hlaw =>
    bhh_density_upper h hf P X hX hind hlaw⟩
  exact bhhLower_pos

/-- Junk-free (`LimsupLE`) form of the unconditional bound. -/
theorem bhh_density_upper_unconditional_limsupLE :
    ∃ β : ℝ, 0 < β ∧ IsBHHConstant β ∧ ∀ f : Pt → ℝ, IsDens f →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Pt), (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = dens f) →
        ∀ᵐ ω ∂P, LimsupLE
          (fun n : ℕ => euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n)
            (β * sqrtInt f) := by
  obtain ⟨β, hlow, -, h, -⟩ := bhh_existence
  refine ⟨β, lt_of_lt_of_le ?_ hlow, h, fun f hf Ω _ P _ X hX hind hlaw =>
    ae_limsupLE_density (tendsto_expectedTourLength_of_isBHHConstant h) hf P X hX hind hlaw⟩
  exact bhhLower_pos

end

end Dens

end BHHLean
