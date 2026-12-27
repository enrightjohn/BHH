import Mathlib

/-!
# ACL: abstract convergence lemma (M4 §1, §2.6)

SKELETON v2.  PURE ANALYSIS: no probability, no TSP.  Self-contained (imports only Mathlib).

Proof (M4 §2.6): dividing the cell inequality by `√n = m √μ`, `μ = n/m² ∈ (κ-1, κ]`, gives
`g n ≤ ρ_κ g κ + ε_κ`, `ρ_κ = √(κ/(κ-1))`, `ε_κ = C₃ κ^{1/4}/√(κ-1)`, valid for every integer
`κ ≥ 2` and every `n ≥ 4κ³` (take `m = ⌈√(n/κ)⌉ ≥ 2κ`, so `n > κ (m-1)² ≥ (κ-1) m²`).
Hence `limsup g ≤ ρ_κ g(κ) + ε_κ`; let `κ → ∞` along a sequence with `g κ → liminf g`.

Quantifier structure (checked): the hypothesis `hcell` is for ALL `κ ≥ 2` and ALL `n, m ≥ 1`
with `(κ-1) m² < n ≤ κ m²`; this forces `n ≥ 2` so `a 0`, `a 1` never enter `hcell`.
-/

open Filter Topology

namespace BHHLean

/-- **ACL.**  If `a n/√n ≤ C₂` (`n ≥ 1`), `c₀ ≤ a n/√n` (`n ≥ 2`, `c₀ > 0`) and
`a n ≤ m a κ + C₃ m κ^{1/4}` whenever `κ ≥ 2`, `(κ-1) m² < n ≤ κ m²`, then `a n/√n` converges to a
`β ∈ [c₀, C₂]`. -/
lemma tendsto_of_cell_ineq (a : ℕ → ℝ) (C₃ c₀ C₂ : ℝ) (hc₀ : 0 < c₀)
    (hup : ∀ n : ℕ, 1 ≤ n → a n / Real.sqrt n ≤ C₂)
    (hlow : ∀ n : ℕ, 2 ≤ n → c₀ ≤ a n / Real.sqrt n)
    (hcell : ∀ κ : ℕ, 2 ≤ κ → ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → (κ - 1) * m ^ 2 < n → n ≤ κ * m ^ 2 →
      a n ≤ m * a κ + C₃ * m * (κ : ℝ) ^ (1 / 4 : ℝ)) :
    ∃ β : ℝ, c₀ ≤ β ∧ β ≤ C₂ ∧ Tendsto (fun n : ℕ => a n / Real.sqrt n) atTop (𝓝 β) := by
  sorry

end BHHLean
