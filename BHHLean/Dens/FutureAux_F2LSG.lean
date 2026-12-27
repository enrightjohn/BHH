import BHHLean.Dens.Defs

/-!
# Aux for `liminf_step_ge` (F2_LSG): an affine lower bound with slack `ε √n` gives `LiminfGE`.
-/

open Filter Topology

namespace BHHLean

namespace Dens

/-- If for every `ε > 0` there is `K` with `(c - ε) √n - K ≤ u n` for all `n`, then
`u n / √n` is eventually `≥ c - e` for every `e > 0`. -/
theorem liminfGE_of_affine {u : ℕ → ℝ} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ n : ℕ, (c - ε) * Real.sqrt n - K ≤ u n) :
    LiminfGE (fun n : ℕ => u n / Real.sqrt n) c := by
  intro e he
  obtain ⟨K, hK⟩ := h (e / 2) (by linarith)
  have hlim : Tendsto (fun n : ℕ => K / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < e / 2)),
    eventually_gt_atTop 0] with n hn hn0
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  have h2 : K / Real.sqrt (n : ℝ) < e / 2 := hn
  rw [div_lt_iff₀ hs] at h2
  rw [le_div_iff₀ hs]
  have := hK n
  nlinarith

end Dens

end BHHLean
