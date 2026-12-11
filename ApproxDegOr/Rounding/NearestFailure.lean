import ApproxDegOr.Rounding.FiveFailureCount
import ApproxDegOr.Rounding.NearestDensity
import ApproxDegOr.Rounding.NearestLowerCount
import ApproxDegOr.Rounding.NearestCandidates
import ApproxDegOr.Rounding.NearestExplicitWindow

/-! # The nearest-rounding failure laws of Problem 40

The general results are `FiveFailure.nearest_fails_iff_fibonacci_lucas`,
`FiveFailure.logarithmic_count`, `Nearest.finite_mesh_failure_witness`,
`Nearest.off_progression_count`, `Nearest.unavoidable_count`, `Nearest.arbitrarily_large_unavoidable`,
`Nearest.unavoidable_count_div_loglog`, and the two fixed-tie density laws.
The examples below specialize them to the two cubic degrees in the paper.
-/

namespace ApproxDegOr.Nearest
open Finset Filter Real Topology
noncomputable section

/-- The degree-seven failure set is infinite and subpolynomial. The upper
bound takes the classical Roth theorem for algebraic irrationals as input. -/
theorem degree_seven_failure_law
    (roth : ∀ α : ℝ, IsAlgebraic ℤ α → Irrational α → RothBound α) {ε : ℝ} (ep : 0 < ε) :
    (∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧ Unavoidable N 7) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ X : ℕ, 1 ≤ X →
        (countThrough (fun N => ∃ t, NearestSupport N 7 t ∧ GridFails N 7 t) X : ℝ) ≤
          B * (X : ℝ) ^ ε := by
  classical
  refine ⟨arbitrarily_large_unavoidable (d := 7) (by decide), ?_⟩
  obtain ⟨B, bp, h⟩ := off_progression_count (d := 7) (by decide)
    (fun _ _ _ irr => roth_at_extrema roth irr) ep
  refine ⟨B, bp, fun X xp => ?_⟩
  simpa [countThrough, show ¬3 ∣ 7 by decide] using h X xp

/-- In degree nine either uniform tie convention has failure density one
quarter, with relative density one on `N ≡ 2 mod 4`. -/
theorem degree_nine_failure_law :
    TieDensityLaw (fun N => GridFails N 9 (upward N 9)) ∧
    TieDensityLaw (fun N => GridFails N 9 (downward N 9)) :=
  ⟨upward_tie_density (by decide) (by decide), downward_tie_density (by decide) (by decide)⟩

end
end ApproxDegOr.Nearest
