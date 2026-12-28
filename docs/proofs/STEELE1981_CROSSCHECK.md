# Cross-check against Steele (1981)

Source: J. M. Steele, *Subadditive Euclidean functionals and nonlinear growth in geometric probability*, Ann. Probab. 9 (1981) 365–376 (`docs/refs/Steele.1981.pdf`, local only). I read all 12 pages and compared its theorems with our Lean statements and the swarm's proof docs.

## Statement match
| Steele | Content | Ours | Verdict |
|---|---|---|---|
| Thm 1 (d≥2) | iid uniform on [0,1]^d: L/n^((d−1)/d) → β(L) a.s. | `bhh_existence` (d=2), `bhh_existence_dim` (d≥2) | Same statement. We add L² convergence and explicit bounds on β. |
| Thm 2 | iid, bounded support, density part f: limit β(L)∫f^((d−1)/d), singular part contributes 0 | `bhh_density_general_unconditional` (square), `bhh_moment_ae` | Same, with `acDens` = Radon–Nikodym derivative w.r.t. Lebesgue (matches his Lebesgue decomposition). Same β for all μ, as in his Lemma 3.2. |
| Lemma 3.1 | singular support: L(X ∩ E) = o(n^((d−1)/d)) | `Dens/NullCover`, `NullCoupling`, `NullReplace` | Corresponds. |
| Lemma 4.1, A5 | L ≤ c·t·n^((d−1)/d) on [0,t]^d and the cell inequality | `TourGeom`, `CellSubadd`, `expectedTourLength_cell_ineq` | Corresponds. |
| §4C | Steiner: Thm 1 applies directly | `steiner_existence` | Ours is stronger: also β_T/2 ≤ β_S ≤ β_T. |
| §4B, Thm 3 | matching, weakened monotonicity | not formalized | Gap (outside BHH proper). |
| Thm 4 | uniform convergence over convex sets (Karp) | not formalized | Gap. |
| §6 | rates open; constants unknown | `Rates.lean` (one-sided), `bhh_bounds_hat` 5/8 ≤ β ≤ 0.946 | Consistent. |

## Route differences (not errors)
- Steele passes through a Poisson process, assumes A4 (finite variance) and A3 (monotone). We avoid Poisson: ACL on E L_n, then Efron–Stein for Var L_n ≤ C (A4 is proved, not assumed), Chebyshev along n = k², and a monotone sandwich. His (2.6)–(2.8) are the same variance-summation and monotone-interpolation idea.
- Our β-bounds and moment extension (E‖X‖^(2+δ) < ∞, `bhh_moment_ae`) go beyond Steele. Steele's Thm 2 needs bounded support. The moment result should be checked against Redmond–Yukich (1994) and Yukich (1998), which are not in hand.

## Points to be aware of
1. Closed tour vs path: Steele's L₀ and BHH's original concern the shortest path. We formalize the closed tour (`cycleLength`). The two differ by at most one edge (≤ √2 in the unit square), so the limit is the same, but we have not formalized that equivalence.
2. Moment hypothesis uses `‖x‖` on `ℝ × ℝ` (sup norm). It is equivalent to the Euclidean norm for the finiteness condition.
3. The distance is explicit `euclidDist = √(dx²+dy²)`, not the `ℝ × ℝ` default sup metric, so the theorem is the Euclidean one.
4. Non-vacuity holds: `exists_iid_uniform_sequence` builds the iid uniform sequence the hypotheses quantify over.
5. Sanity: the literature value of β for the plane is about 0.7124 (from memory, unverified). It lies inside our proved bracket [5/8, 0.946].

## Conclusion
The headline results are the theorems Steele proves (Thm 1, Thm 2, Steiner case), stated with the same quantification, so the formalization is faithful. The only substantive gaps relative to this paper are the matching functional (Thm 3) and convex-set uniform convergence (Thm 4).
