import BHHLean.Dim.Defs
import BHHLean.Dim.ACL
import BHHLean.Dim.Binomial
import BHHLean.Dim.AlmostSure

/-!
# Main: `T1_d`, `T_d` (existence of the BHH constant in dimension `d ≥ 2`), non-vacuity (D1 §0, §1.10)

No direct `sorry` in this file; everything is proved from the upstream statements:
* `exists_tendsto_expectedTourLength_div_pow` (T1_d) = ACL + P2 + P4 + the strip bound S for
  `β ≤ stripConst d`;
* `bhh_existence_dim` (T_d) = T1_d + T3_d (a.s. and `L²`);
* `exists_iid_uniform_sequence` (non-vacuity): the canonical sequence on `ℕ → Pt d` with
  `Measure.infinitePi`.

Statement of T_d: for every `d ≥ 2` there is `β_d ∈ [2^(-2-1/d), c_S(d)]` (`(0, C_d]` of the task) with
`L_n / n^((d-1)/d) → β_d` a.s. (`IsBHHConstant d β`) and in `L²` (`IsBHHConstantL2 d β`) for every
iid uniform sequence in `[0,1]^d` on every probability space.  The exponent is
`(n:ℝ)^(((d:ℝ)-1)/d)` (cast before dividing).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean
namespace Dim

noncomputable section

variable {d : ℕ}

/-- Lower bound constant `c₀(d) = 2^(-2-1/d)` for `β_d` (D1 P1'). -/
def bhhLower (d : ℕ) : ℝ := (2 : ℝ) ^ (-2 - 1 / (d : ℝ))

lemma bhhLower_pos (d : ℕ) : 0 < bhhLower d := Real.rpow_pos_of_pos (by norm_num) _

/-- **T1_d.** `a n/n^α → β` for some `β ∈ [2^(-2-1/d), stripConst d]`. -/
theorem exists_tendsto_expectedTourLength_div_pow (hd : 2 ≤ d) :
    ∃ β : ℝ, bhhLower d ≤ β ∧ β ≤ stripConst d ∧
      Tendsto (fun n : ℕ => expectedTourLength d n / (n : ℝ) ^ alpha d) atTop (𝓝 β) := by
  obtain ⟨C₃, hC₃, hcell⟩ := expectedTourLength_cell_ineq hd
  exact tendsto_of_cell_ineq hd (expectedTourLength d) C₃ (bhhLower d) (stripConst d) hC₃.le
    (bhhLower_pos d)
    (fun n hn => by
      have hs : 0 < (n : ℝ) ^ alpha d := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
      rw [div_le_iff₀ hs]; exact expectedTourLength_le_strip hd n)
    (fun n hn => by
      have hs : 0 < (n : ℝ) ^ alpha d :=
        Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
      rw [le_div_iff₀ hs]; exact expectedTourLength_ge (by omega) n hn)
    hcell

/-- **T_d (BHH existence, uniform cube, dimension `d ≥ 2`).**  There is
`β ∈ [2^(-2-1/d), stripConst d]` such that for every probability space and iid uniform
`X₀, X₁, …` in `[0,1]^d`: `L(X₀..X_{n-1})/n^((d-1)/d) → β` a.s. (`IsBHHConstant d β`) and in `L²`
(`IsBHHConstantL2 d β`). -/
theorem bhh_existence_dim (hd : 2 ≤ d) :
    ∃ β : ℝ, bhhLower d ≤ β ∧ β ≤ stripConst d ∧ IsBHHConstant d β ∧ IsBHHConstantL2 d β := by
  obtain ⟨β, hlow, hup, hlim⟩ := exists_tendsto_expectedTourLength_div_pow hd
  refine ⟨β, hlow, hup, ?_, ?_⟩
  · intro Ω _ P _ X hX hind hlaw
    exact ae_tendsto_of_expectation_limit hd hlim P X hX hind
      (fun i => (hlaw i).trans (cubeMeasure_eq_restrict d).symm)
  · intro Ω _ P _ X hX hind hlaw
    exact tendsto_L2_of_expectation_limit hd hlim P X hX hind
      (fun i => (hlaw i).trans (cubeMeasure_eq_restrict d).symm)

/-- **T_exists (non-vacuity).** The canonical sequence `X i ω = ω i` on `(ℕ → Pt d, cubeInf d)`
satisfies the hypotheses of `IsBHHConstant`/`IsBHHConstantL2`. -/
theorem exists_iid_uniform_sequence (d : ℕ) :
    (∀ i : ℕ, Measurable (fun ω : ℕ → Pt d => ω i)) ∧
    iIndepFun (fun (i : ℕ) (ω : ℕ → Pt d) => ω i) (cubeInf d) ∧
    ∀ i : ℕ, (cubeInf d).map (fun ω : ℕ → Pt d => ω i) = volume.restrict (unitCube d) := by
  refine ⟨fun i => measurable_pi_apply i, ?_, fun i => ?_⟩
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
    simp only [cubeInf, Measure.infinitePi_map_eval, Measure.map_id']
  · simp only [cubeInf, Measure.infinitePi_map_eval]
    exact cubeMeasure_eq_restrict d

/-- Canonical-space corollary of `bhh_existence_dim`, on `cubeInf d`. -/
theorem bhh_existence_canonical (hd : 2 ≤ d) :
    ∃ β : ℝ, bhhLower d ≤ β ∧ β ≤ stripConst d ∧ IsBHHConstantCanonical d β := by
  obtain ⟨β, hlow, hup, h, -⟩ := bhh_existence_dim hd
  exact ⟨β, hlow, hup, h.canonical⟩

end

end Dim

end BHHLean
