import ApproxDegOr.Scaling.InverseDegree
import ApproxDegOr.Scaling.ResonanceContact

/-!
# The critical scaling limit for OR

The statements of `sec:criticalscaling` of [Lee] are in the namespace
`ApproxDegOr.Scaling`.

* `thm:critical-limit` uses `CriticalSequence.exterior_limit`, `CriticalSequence.orError_limit`,
  `entireMax_attained`, `criticalError_continuousOn`, and `criticalError_strictAntiOn`.
* `thm:critical-res` uses `criticalError_eq_chebyshev_iff` and `nonresonant_entireMax_sharp_bound`.
* `thm:critical-round` uses `separated_weight_minimum`, `separated_phase_minimum`,
  `truncation_attained`, `truncationValue_mono`, and `truncation_rate`.
* `thm:critical-small` uses `small_scale_error_expansion`, `small_scale_extrema`, and
  `correction_half_limit`.
* `thm:critical-contact` uses `criticalError_contact_limit` and `contactIntegral_pos`.
* `cor:critical-degree` uses `existsUnique_criticalScale` and `signApproxDegree_limit`.

The numerical example at `γ = 1/√2` has a separate exact-arithmetic
certificate, which is not part of this library.
-/
