import ApproxDegOr

set_option linter.style.header false
set_option linter.hashCommand false

/-!
# Axiom checks for the main results

Each `#guard_msgs` block fails the build unless the theorem depends on exactly the standard axioms
`propext`, `Classical.choice` and `Quot.sound`. A `sorry` anywhere beneath a theorem would add
`sorryAx`, and a new axiom would add its name.
-/

/-- info: 'ApproxDegOr.approxDegree_OR_lower_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.approxDegree_OR_lower_explicit

/-- info: 'ApproxDegOr.approxDegree_OR_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.approxDegree_OR_lower

/-- info: 'ApproxDegOr.approxDegree_ORf_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.approxDegree_ORf_third

/-- info: 'ApproxDegOr.prop_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.prop_exact

/-- info: 'ApproxDegOr.best_iff_alternation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.best_iff_alternation

/-- info: 'ApproxDegOr.best_approx_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.best_approx_unique

/-- info: 'ApproxDegOr.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.main_theorem

/-- info: 'ApproxDegOr.main_theorem_eventual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.main_theorem_eventual

/-- info: 'ApproxDegOr.small_degrees_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.small_degrees_full

/-- info: 'ApproxDegOr.separated_rounding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.separated_rounding

/-- info: 'ApproxDegOr.PairedMoments.separated_faceSigns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.PairedMoments.separated_faceSigns

/-- info: 'ApproxDegOr.PairedMoments.lowDegree_faceSigns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.PairedMoments.lowDegree_faceSigns

/-- info: 'ApproxDegOr.separated_minimizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.separated_minimizer

/-- info: 'ApproxDegOr.separated_minimax_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.separated_minimax_finset

/-- info: 'ApproxDegOr.card_floorCeilSupports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.card_floorCeilSupports

/-- info: 'ApproxDegOr.PairedMoments.degree_seven_thirty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.PairedMoments.degree_seven_thirty

/-- info: 'ApproxDegOr.pairing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.pairing_iff

/-- info: 'ApproxDegOr.certify_imp_localmin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.certify_imp_localmin

/-- info: 'ApproxDegOr.localmin_imp_certify_Bval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.localmin_imp_certify_Bval

/-- info: 'ApproxDegOr.Bval_strictConvexOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.Bval_strictConvexOn

/-- info: 'ApproxDegOr.certify_iff_adjacentmin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.certify_iff_adjacentmin

/-- info: 'ApproxDegOr.one_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.one_closed_form

/-- info: 'ApproxDegOr.two_closed_form_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.two_closed_form_odd

/-- info: 'ApproxDegOr.two_closed_form_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.two_closed_form_even

/-- info: 'ApproxDegOr.rounding_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.rounding_identity

/-- info: 'ApproxDegOr.cheb_lower_bound_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.cheb_lower_bound_phase

/-- info: 'ApproxDegOr.cheb_lower_bound_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.cheb_lower_bound_tail

/-- info: 'ApproxDegOr.cheb_lower_bound_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.cheb_lower_bound_constant

/-- info: 'ApproxDegOr.sharp_constant_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.sharp_constant_gt

/-- info: 'ApproxDegOr.exact_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.exact_mirror

/-- info: 'ApproxDegOr.mirror_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.mirror_margin

/-- info: 'ApproxDegOr.nearest_rounding_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.nearest_rounding_fails

/-- info: 'ApproxDegOr.alpha_five_or_ninety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.alpha_five_or_ninety

/-- info: 'ApproxDegOr.six_orbit_complete_neg3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.six_orbit_complete_neg3

/-- info: 'ApproxDegOr.six_orbit_complete_neg11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.six_orbit_complete_neg11

/-- info: 'ApproxDegOr.six_orbit_complete_neg12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.six_orbit_complete_neg12

/-- info: 'ApproxDegOr.five_golden_orbit_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.five_golden_orbit_complete

/-- info: 'ApproxDegOr.Forced.solve_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.Forced.solve_correct

/-- info: 'ApproxDegOr.Forced.solve_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.Forced.solve_certificate

/-- info: 'ApproxDegOr.Forced.changed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.Forced.changed_iff

/-- info: 'ApproxDegOr.Scaling.CriticalSequence.orError_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.Scaling.CriticalSequence.orError_limit

/-- info: 'ApproxDegOr.Scaling.existsUnique_criticalScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.Scaling.existsUnique_criticalScale

/-- info: 'ApproxDegOr.Scaling.signApproxDegree_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.Scaling.signApproxDegree_limit

/-- info: 'ApproxDegOr.alpha_two_or_ten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.alpha_two_or_ten

/-- info: 'ApproxDegOr.cubeMinimaxError_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.cubeMinimaxError_eq

/-- info: 'ApproxDegOr.exists_univariate_of_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.exists_univariate_of_cube

/-- info: 'ApproxDegOr.exists_cube_of_univariate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.exists_cube_of_univariate

/-- info: 'ApproxDegOr.cube_lower_bound_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.cube_lower_bound_tail

/-- info: 'ApproxDegOr.cube_lower_bound_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.cube_lower_bound_constant

/-- info: 'ApproxDegOr.cube_upper_bound_pm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.cube_upper_bound_pm

/-- info: 'ApproxDegOr.cubeCert_orth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.cubeCert_orth

/-- info: 'ApproxDegOr.cubeCert_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.cubeCert_corr

/-- info: 'ApproxDegOr.dualWitness_of_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.dualWitness_of_lower

/-- info: 'ApproxDegOr.dualWitness_OR_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.dualWitness_OR_tail

/-- info: 'ApproxDegOr.exists_dualWitness_OR_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ApproxDegOr.exists_dualWitness_OR_sqrt
