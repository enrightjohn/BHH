import BHHLean.Main

/-!
# Prior-art transport of the numeric BHH bounds

Published bounds: `0.650928770 ≤ β ≤ 0.8549326`, from
`devinokeefe/travelling-salesman-constant-bounds` (Lean 4, MIT licence; theorem `bhh_bounds`,
stated for any `β` with their `IsBHHConstant`, which is definitionally the same statement as
ours: a.s. convergence of `L(X₀..X_{n-1})/√n` for iid uniform points in the unit square).
Commit/version: the repository's default branch as read by the scout; pin the exact commit
before any port (not recorded here, nothing was copied).

This file does NOT prove the numeric bounds. It only transports them: assuming the prior-art
result in the form `h`, our existence theorem `bhh_existence` yields a `β` in the numeric interval.
The same transport works for their expectation-form bounds (`expectedTourLength_lower_bound`,
`expectedTourLength_upper_bound`) via `exists_tendsto_expectedTourLength_div_sqrt`
(the limit of `expectedTourLength n / √n` is `β`).
-/

namespace BHHLean

/-- Hypothesis-form transport: if every BHH constant lies in `[0.650928770, 0.8549326]`
(prior art, see module docstring), then a BHH constant exists in that interval. -/
theorem bhh_bounds_of_prior_art
    (h : ∀ β, IsBHHConstant β → (650928770 / 10 ^ 9 : ℝ) ≤ β ∧ β ≤ 8549326 / 10 ^ 7) :
    ∃ β : ℝ, (650928770 / 10 ^ 9 : ℝ) ≤ β ∧ β ≤ 8549326 / 10 ^ 7 ∧ IsBHHConstant β := by
  obtain ⟨β, -, -, hβ, -⟩ := bhh_existence
  exact ⟨β, (h β hβ).1, (h β hβ).2, hβ⟩

#print axioms bhh_bounds_of_prior_art

end BHHLean
