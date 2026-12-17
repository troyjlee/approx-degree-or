import ApproxDegOr.CubeReduction
import ApproxDegOr.Rounding.ForcedBits

/-! # Rounding Chebyshev extrema: checking the headline theorem statements

Each `check_…` theorem below restates a theorem shown in `README.md` in this folder, word for
word, and proves it by citing the library. If this file compiles, the library proves exactly
these statements. After each theorem, `#print axioms`, checked by `#guard_msgs`, confirms that
its proof uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):
no `sorry` and no extra assumption.

The last section proves the small facts that the reader relies on: the minimax error is a
genuine infimum; each of the paper's three theorems in the paper's own form, on the cube and
with `B_P = D_P(n)`; `B_P = D_P(n)` for every set of `d + 1` integers below `n`; and the
example of the reading guide.

Run from the root of the repository, after building the library (see `README.md` in this
folder):

    lake env lean papers/Lee26-chebyshev-rounding/VerifyHeadlineTheorems.lean
-/

set_option autoImplicit false

namespace Lee26ChebyshevRoundingHeadlineVerification

/-! ## `ApproxDegOr/Rounding/OneTwoCase.lean` -/

section OneTwoCase
open ApproxDegOr
open Real Finset Polynomial

theorem check_BP_eq_DP_eval {n d : ℕ} {t : ℕ → ℕ}
    (hadj : ∀ k, k < d → t k < t (k + 1)) (htn : ∀ k, k ≤ d → t k < n) :
    BP n (nodesP d t) = (DP d (fun i => ((t i : ℕ) : ℝ))).eval ((n : ℕ) : ℝ) :=
  ApproxDegOr.BP_eq_DP_eval hadj htn

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_BP_eq_DP_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_BP_eq_DP_eval

end OneTwoCase

/-! ## `ApproxDegOr/CubeReduction.lean` -/

section CubeReduction
open ApproxDegOr
open Polynomial Finset
variable {n : ℕ}

theorem check_cubeMinimaxError_eq (n d : ℕ) : cubeMinimaxError n d = orMinimaxError n d :=
  ApproxDegOr.cubeMinimaxError_eq n d

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_cubeMinimaxError_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_cubeMinimaxError_eq

theorem check_cube_upper_bound_pm (n d : ℕ) (hn : (1 : ℝ) < (n : ℝ)) :
    ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d ∧ ∀ x : Fin n → Bool,
      |ORpm x - evalB p x|
        ≤ 2 / (1 + Real.cosh ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))) :=
  ApproxDegOr.cube_upper_bound_pm n d hn

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_cube_upper_bound_pm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_cube_upper_bound_pm

theorem check_cube_lower_bound_tail {d : ℕ} (hd : 1 ≤ d) (hd2 : (d : ℝ) ^ 2 ≤ ((n : ℝ) - 1) / 2)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d) :
    ∃ x : Fin n → Bool, (1 - (d : ℝ) ^ 6 / (4 * (n : ℝ) ^ 3))
        * (2 / (1 + Real.cosh ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))))
      ≤ |ORpm x - evalB p x| :=
  ApproxDegOr.cube_lower_bound_tail hd hd2 p hp

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_cube_lower_bound_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_cube_lower_bound_tail

theorem check_cube_lower_bound_constant {d : ℕ} (hn : 8 ≤ n)
    (hd : (d : ℝ) ≤ Real.sqrt ((n : ℝ) / 2) - 1)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d) :
    ∃ x : Fin n → Bool, 44 / (21 + 23 * Real.cosh (Real.sqrt 2)) ≤ |ORpm x - evalB p x| :=
  ApproxDegOr.cube_lower_bound_constant hn hd p hp

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_cube_lower_bound_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_cube_lower_bound_constant

end CubeReduction

/-! ## `ApproxDegOr/Rounding/SeparatedSupports.lean` -/

section SeparatedSupports
open ApproxDegOr
open Finset Polynomial

theorem check_mem_floorCeilSupports {n d : ℕ} {P : Finset ℕ} :
    P ∈ floorCeilSupports n d ↔ ∃ t, FloorCeilRounding n d t ∧ nodesP d t = P :=
  ApproxDegOr.mem_floorCeilSupports

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_mem_floorCeilSupports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_mem_floorCeilSupports

theorem check_card_floorCeilSupports (n d : ℕ) : (floorCeilSupports n d).card ≤ 2 ^ (d - 1) :=
  ApproxDegOr.card_floorCeilSupports n d

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_card_floorCeilSupports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_card_floorCeilSupports

theorem check_separated_support {n d : ℕ} (hd : 1 ≤ d) (hn : d < n) (hs : 1 ≤ sNode n d 1) :
    ∃ t, FloorCeilRounding n d t ∧
      (∀ k ≤ d, |(t k : ℝ) - sNode n d k| ≤ 47 / 50) ∧
      ∀ z < n, |(DP d (fun i ↦ (t i : ℝ))).eval (z : ℝ)| ≤ 1 :=
  ApproxDegOr.separated_support hd hn hs

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_separated_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_separated_support

theorem check_separated_minimizer {n d : ℕ} (hd : 1 ≤ d) (hn : d < n) (hs : 1 ≤ sNode n d 1) :
    ∃ t, FloorCeilRounding n d t ∧
      (∀ k ≤ d, |(t k : ℝ) - sNode n d k| ≤ 47 / 50) ∧
      IsLeast ((BP n) '' (floorCeilSupports n d : Set (Finset ℕ))) (BP n (nodesP d t)) ∧
      (let ε := 2 / (1 + BP n (nodesP d t))
       orMinimaxError n d = ε ∧
       (∀ k ≤ d, ORu n (t k) - (gP n d t).eval (t k : ℝ) = -ε * (-1 : ℝ) ^ (d + k)) ∧
       ORu n n - (gP n d t).eval (n : ℝ) = ε) :=
  ApproxDegOr.separated_minimizer hd hn hs

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_separated_minimizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_separated_minimizer

theorem check_first_gap_iff_cos (n d : ℕ) :
    1 ≤ sNode n d 1 ↔ 2 ≤ ((n : ℝ) - 1) * (1 - Real.cos (Real.pi / d)) :=
  ApproxDegOr.first_gap_iff_cos n d

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_first_gap_iff_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_first_gap_iff_cos

end SeparatedSupports

/-! ## `ApproxDegOr/Rounding/MainTheorem.lean` -/

section MainTheorem
open ApproxDegOr
open Real Finset Polynomial
variable {n d : ℕ} {t : ℕ → ℕ}

theorem check_gP_eq_of_error_le (hadj : ∀ k, k < d → t k < t (k + 1))
    (htn : ∀ k, k ≤ d → t k < n)
    (hosc : ∀ z : ℕ, z < n →
      |(DP d (fun i => ((t i : ℕ) : ℝ))).eval ((z : ℕ) : ℝ)| ≤ 1)
    {q : ℝ[X]} (hqd : q.natDegree ≤ d)
    (hq : ∀ z ∈ Finset.range (n + 1),
      |ORu n z - q.eval (z : ℝ)| ≤ 2 / (1 + BP n (nodesP d t))) :
    q = gP n d t :=
  ApproxDegOr.gP_eq_of_error_le hadj htn hosc hqd hq

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_gP_eq_of_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_gP_eq_of_error_le

end MainTheorem

/-! ## `ApproxDegOr/Rounding/SeparatedRounding.lean` -/

section SeparatedRounding
open ApproxDegOr
open Polynomial Finset

theorem check_certifying_minimizes_BP {n d : ℕ} {t : ℕ → ℕ}
    (hadj : ∀ k < d, t k < t (k + 1)) (htn : ∀ k ≤ d, t k < n)
    (hgrid : ∀ z < n, |(DP d (fun k ↦ (t k : ℝ))).eval (z : ℝ)| ≤ 1)
    {P : Finset ℕ} (hP : ∀ z ∈ P, z < n) (hcard : P.card = d + 1) :
    BP n (nodesP d t) ≤ BP n P :=
  ApproxDegOr.certifying_minimizes_BP hadj htn hgrid hP hcard

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_certifying_minimizes_BP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_certifying_minimizes_BP

end SeparatedRounding

/-! ## `ApproxDegOr/Rounding/ForcedAlgorithm.lean` -/

section ForcedAlgorithm
open ApproxDegOr ApproxDegOr.Forced
open Finset Polynomial

theorem check_solve_correct {n d : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) :
    let s := solve n d
    let g := asPoly s.polynomial.coefficients
    let e := (s.polynomial.error : ℝ)
    orMinimaxError n d = e ∧ g.natDegree ≤ d ∧
      (∀ z ∈ range (n + 1), |ORu n z - g.eval (z : ℝ)| ≤ e) ∧
      (∀ q : ℝ[X], q.natDegree ≤ d →
        (∀ z ∈ range (n + 1), |ORu n z - q.eval (z : ℝ)| ≤ e) → q = g) ∧
      s.changes.length ≤ d - 1 ∧ s.visits ≤ 2 * (d - 1) ^ 2 :=
  ApproxDegOr.Forced.solve_correct hd h

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_solve_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_solve_correct

theorem check_solve_endpoints {n d : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) :
    let t := lookupNode (solve n d).nodes
    t 0 = 0 ∧ t d = n - 1 ∧ ∀ i < d, t i < t (i + 1) :=
  ApproxDegOr.Forced.solve_endpoints hd h

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_solve_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_solve_endpoints

theorem check_solve_certificate {n d : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) :
    let t := lookupNode (solve n d).nodes
    FloorCeilRounding n d t ∧ ∀ z < n, |(DP d (fun j => (t j : ℝ))).eval (z : ℝ)| ≤ 1 :=
  ApproxDegOr.Forced.solve_certificate hd h

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_solve_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_solve_certificate

theorem check_solve_forced {n d : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) {t : ℕ → ℕ}
    (ht : FloorCeilRounding n d t) (grid : ∀ z < n, |(DP d (fun j => (t j : ℝ))).eval (z : ℝ)| ≤ 1)
    {j : ℕ} (hj : j ∈ (solve n d).changes) :
    let f := DP d (fun i => (t i : ℝ))
    (f.eval ((integerCells n d).near j : ℝ) ≠ signAt d j) ∧
      f.eval ((integerCells n d).other j : ℝ) = signAt d j :=
  ApproxDegOr.Forced.solve_forced hd h ht grid hj

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_solve_forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_solve_forced

theorem check_changed_iff {n d j : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) (hj : j ≤ d) :
    let t := lookupNode (solve n d).nodes
    j ∈ (solve n d).changes ↔
      (DP d (fun i => (t i : ℝ))).eval ((integerCells n d).near j : ℝ) ≠ signAt d j :=
  ApproxDegOr.Forced.changed_iff hd h hj

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_changed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_changed_iff

theorem check_solve_zero {n : ℕ} (hn : 0 < n) :
    (solve n 0).polynomial = ⟨[0], 1⟩ ∧ orMinimaxError n 0 = 1 ∧
      ∀ q : ℝ[X], q.natDegree ≤ 0 →
        (∀ z ∈ range (n + 1), |ORu n z - q.eval (z : ℝ)| ≤ 1) → q = 0 :=
  ApproxDegOr.Forced.solve_zero hn

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_solve_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_solve_zero

theorem check_example_ninety :
    (solve 90 5).nodes.toList = [0, 9, 31, 58, 80, 89] ∧
      (solve 90 5).changes = [1, 4] ∧ (solve 90 5).polynomial.error = 2015761 / 2635825 :=
  ApproxDegOr.Forced.example_ninety

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_example_ninety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_example_ninety

end ForcedAlgorithm

/-! ## `ApproxDegOr/Rounding/ForcedInit.lean` -/

section ForcedInit
open ApproxDegOr ApproxDegOr.Forced
open Finset

theorem check_integerCells_valid {n d : ℕ} (hn : 1 < n) (hd : 1 ≤ d) :
    (integerCells n d).Valid n d :=
  ApproxDegOr.Forced.integerCells_valid hn hd

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_integerCells_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_integerCells_valid

end ForcedInit

/-! ## `ApproxDegOr/Rounding/ForcedWork.lean` -/

section ForcedWork
open ApproxDegOr ApproxDegOr.Forced
open Finset

theorem check_rationalWork_le (c : Cells) (d : ℕ) : rationalWork c d ≤ 9 * (d + 1) ^ 2 :=
  ApproxDegOr.Forced.rationalWork_le c d

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_rationalWork_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_rationalWork_le

theorem check_arithmeticWork_le (n d : ℕ) :
    arithmeticWork n d ≤ (d + 1) ^ 2 * (Nat.log 2 n + 12) :=
  ApproxDegOr.Forced.arithmeticWork_le n d

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_arithmeticWork_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_arithmeticWork_le

end ForcedWork

/-! ## `ApproxDegOr/Rounding/ForcedBits.lean` -/

section ForcedBits
open ApproxDegOr ApproxDegOr.Forced

theorem check_output_bits {n d : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) {q : ℚ}
    (hq : q = (solve n d).polynomial.error ∨ q ∈ (solve n d).polynomial.coefficients) :
    q.num.natAbs.size ≤ bitBound n d ∧ q.den.size ≤ bitBound n d :=
  ApproxDegOr.Forced.output_bits hd h hq

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_output_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_output_bits

end ForcedBits

/-! ## `ApproxDegOr/Upper.lean` -/

section Upper
open ApproxDegOr
open Polynomial Finset Real

theorem check_cheb_upper_bound (n d : ℕ) (hn : (1 : ℝ) < (n : ℝ)) :
    ∃ q : ℝ[X], q.natDegree ≤ d ∧ ∀ z ∈ range (n + 1),
      |ORu n z - q.eval (z : ℝ)|
        ≤ 2 / (1 + Real.cosh ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))) :=
  ApproxDegOr.cheb_upper_bound n d hn

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_cheb_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_cheb_upper_bound

end Upper

/-! ## `ApproxDegOr/Univariate/SharpPhase.lean` -/

section SharpPhase
open ApproxDegOr
open Polynomial Finset Real
variable (n d : ℕ)

theorem check_cheb_lower_bound_tail (hd : 1 ≤ d) (hd2 : ((d : ℝ)) ^ 2 ≤ ((n : ℝ) - 1) / 2)
    (q : ℝ[X]) (hq : q.natDegree ≤ d) :
    ∃ z ∈ range (n + 1),
      (1 - (d : ℝ) ^ 6 / (4 * (n : ℝ) ^ 3))
          * (2 / (1 + Real.cosh ((d : ℝ)
              * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))))
        ≤ |ORu n z - q.eval (z : ℝ)| :=
  ApproxDegOr.cheb_lower_bound_tail n d hd hd2 q hq

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_cheb_lower_bound_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_cheb_lower_bound_tail

theorem check_cheb_lower_bound_constant (hn : 8 ≤ n)
    (hd : (d : ℝ) ≤ Real.sqrt ((n : ℝ) / 2) - 1) (q : ℝ[X]) (hq : q.natDegree ≤ d) :
    ∃ z ∈ range (n + 1),
      44 / (21 + 23 * Real.cosh (Real.sqrt 2)) ≤ |ORu n z - q.eval (z : ℝ)| :=
  ApproxDegOr.cheb_lower_bound_constant n d hn hd q hq

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_cheb_lower_bound_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_cheb_lower_bound_constant

theorem check_sharp_constant_gt : (61 : ℝ) / 100 < 44 / (21 + 23 * Real.cosh (Real.sqrt 2)) :=
  ApproxDegOr.sharp_constant_gt

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.check_sharp_constant_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.check_sharp_constant_gt

end SharpPhase

/-! ## Small facts used in the reader

These short proofs back remarks in `README.md`. The set whose infimum defines
`orMinimaxError` contains `1` and is bounded below by `0`, so the infimum is a genuine one and
upper and lower bounds transfer to it. `sNode_eq_sin_sq` gives the paper's sine form of the
extrema, and `separated_of_sq_le` shows that they are separated whenever `d² ≤ n − 1`. The
three `_paper_form` theorems restate the paper's
three main theorems as the paper states them: with the error measured on the cube
(`cubeMinimaxError`), with `B_P` written as `D_P(n)`, and with every clause in one statement.
`BP_eq_DP_eval_of_card` extends `B_P = D_P(n)` from listed nodes to every set of `d + 1`
integers below `n`. `solve_lift_optimal` shows that the returned polynomial, lifted to the cube,
is optimal there, and an `#eval` pins down the algorithm's output at `(90, 5)`. The last
declaration is the example of the reading guide. -/

section SmallFacts
open ApproxDegOr
open Polynomial Finset

/-- The set whose infimum is `orMinimaxError n d` contains `1`, the error of the zero
polynomial, and `0` is a lower bound for it. So `sInf` is the true infimum. -/
theorem errorSet_one_mem_zero_lower (n d : ℕ) :
    (1 : ℝ) ∈ {ε : ℝ | ∃ q : ℝ[X], q.natDegree ≤ d ∧
      ∀ z ∈ range (n + 1), |ORu n z - q.eval (z : ℝ)| ≤ ε} ∧
    (0 : ℝ) ∈ lowerBounds {ε : ℝ | ∃ q : ℝ[X], q.natDegree ≤ d ∧
      ∀ z ∈ range (n + 1), |ORu n z - q.eval (z : ℝ)| ≤ ε} := by
  refine ⟨⟨0, by simp, fun z _ => ?_⟩, ?_⟩
  · unfold ORu; split_ifs <;> simp
  · rintro ε ⟨q, -, hq⟩
    exact (abs_nonneg _).trans (hq 0 (by simp))

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.errorSet_one_mem_zero_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.errorSet_one_mem_zero_lower

/-- A polynomial with error at most `ε` everywhere bounds the minimax error from above. -/
theorem orMinimaxError_le_of {n d : ℕ} {ε : ℝ} {q : ℝ[X]} (hq : q.natDegree ≤ d)
    (h : ∀ z ∈ range (n + 1), |ORu n z - q.eval (z : ℝ)| ≤ ε) : orMinimaxError n d ≤ ε :=
  csInf_le ⟨0, (errorSet_one_mem_zero_lower n d).2⟩ ⟨q, hq, h⟩

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.orMinimaxError_le_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.orMinimaxError_le_of

/-- If every polynomial of degree at most `d` has error at least `ε` somewhere, then the minimax
error is at least `ε`. -/
theorem le_orMinimaxError_of {n d : ℕ} {ε : ℝ}
    (h : ∀ q : ℝ[X], q.natDegree ≤ d →
      ∃ z ∈ range (n + 1), ε ≤ |ORu n z - q.eval (z : ℝ)|) :
    ε ≤ orMinimaxError n d := by
  apply le_csInf ⟨1, (errorSet_one_mem_zero_lower n d).1⟩
  rintro b ⟨q, hq, hb⟩
  obtain ⟨z, hz, hle⟩ := h q hq
  exact hle.trans (hb z hz)

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.le_orMinimaxError_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.le_orMinimaxError_of

/-- The paper's form of the Chebyshev extrema, `s_k = N sin²(kπ/(2d))`. -/
theorem sNode_eq_sin_sq (n d k : ℕ) :
    sNode n d k = ((n : ℝ) - 1) * Real.sin ((k : ℝ) * Real.pi / (2 * d)) ^ 2 := by
  have h2 : 2 * ((k : ℝ) * Real.pi / (2 * d)) = (k : ℝ) * Real.pi / d := by
    rcases eq_or_ne (d : ℝ) 0 with h | h
    · simp [h]
    · field_simp
  rw [Real.sin_sq, Real.cos_sq, h2, sNode]
  ring

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.sNode_eq_sin_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.sNode_eq_sin_sq

/-- The end extrema are `s_0 = 0` and, for `d ≥ 1`, `s_d = N`. -/
theorem sNode_ends (n d : ℕ) : sNode n d 0 = 0 ∧ (1 ≤ d → sNode n d d = (n : ℝ) - 1) :=
  ⟨by simp [sNode], fun hd => sNode_last n d hd⟩

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.sNode_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.sNode_ends

/-- The extrema are separated whenever `d² ≤ n − 1`, so Theorem 1 applies in the whole range of
Theorem 2. -/
theorem separated_of_sq_le {n d : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) : 1 ≤ sNode n d 1 := by
  have hn := Forced.size_nat hd h
  rcases eq_or_lt_of_le hd with rfl | hd2
  · rw [sNode_last n 1 le_rfl]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · linarith [Forced.two_first hd2 h]

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.separated_of_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.separated_of_sq_le

/-- The nodes of a floor/ceiling rounding lie below `n`. -/
theorem lt_of_floorCeilRounding {n d : ℕ} {t : ℕ → ℕ} (ht : FloorCeilRounding n d t) :
    ∀ k ≤ d, t k < n := by
  have step : ∀ j k, k + j ≤ d → t k ≤ t (k + j) := by
    intro j
    induction j with
    | zero => intro k _; simp
    | succ j ih =>
      intro k hk
      exact (ih k (by omega)).trans (ht.2.2.1 (k + j) (by omega)).le
  intro k hk
  have h := step (d - k) k (by omega)
  rw [show k + (d - k) = d by omega] at h
  have := ht.2.1
  omega

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.lt_of_floorCeilRounding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.lt_of_floorCeilRounding

/-- `B_P = D_P(n)` for every set `P` of `d + 1` integers below `n`, with `D_P` interpolating
`(-1)^(d+k)` at the `k`-th smallest element of `P`. -/
theorem BP_eq_DP_eval_of_card {n d : ℕ} {P : Finset ℕ} (hP : ∀ z ∈ P, z < n)
    (hcard : P.card = d + 1) :
    ∃ t : ℕ → ℕ, (∀ k < d, t k < t (k + 1)) ∧ nodesP d t = P ∧
      BP n P = (DP d (fun i => (t i : ℝ))).eval (n : ℝ) := by
  let e := P.orderEmbOfFin hcard
  let t : ℕ → ℕ := fun k => if hk : k < d + 1 then e ⟨k, hk⟩ else 0
  have hmem : ∀ k ≤ d, t k ∈ P := by
    intro k hk
    simp only [t, dif_pos (show k < d + 1 by omega)]
    exact P.orderEmbOfFin_mem hcard _
  have hadj : ∀ k < d, t k < t (k + 1) := by
    intro k hk
    simp only [t, dif_pos (show k < d + 1 by omega), dif_pos (show k + 1 < d + 1 by omega)]
    exact e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
  have hnodes : nodesP d t = P := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨k, hk, rfl⟩ := mem_nodesP.mp hp
      exact hmem k hk
    · rw [hcard, card_nodesP hadj]
  refine ⟨t, hadj, hnodes, ?_⟩
  have h := BP_eq_DP_eval hadj (fun k hk => hP _ (hmem k hk))
  rw [hnodes] at h
  exact h

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.BP_eq_DP_eval_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.BP_eq_DP_eval_of_card

/-- **Theorem 1 of the paper, in one statement.** One floor/ceiling rounding `t`, within `0.94`
of the extrema, certifies (`|D_P| ≤ 1` on `0, …, N`). The optimal error, on the cube and on
`{0, …, n}`, is `2/(1+B_P)`, with `B_P = D_P(n)`. `g_P` attains it, equioscillates on
`P ∪ {n}`, and is the only polynomial of degree at most `d` that attains it. `B_P` is least
among the at most `2^(d−1)` floor/ceiling roundings and among all sets of `d + 1` integers
below `n`. -/
theorem main_paper_form {n d : ℕ} (hd : 1 ≤ d) (hn : d < n) (hs : 1 ≤ sNode n d 1) :
    ∃ t, FloorCeilRounding n d t ∧
      (∀ k ≤ d, |(t k : ℝ) - sNode n d k| ≤ 47 / 50) ∧
      (∀ z < n, |(DP d (fun i ↦ (t i : ℝ))).eval (z : ℝ)| ≤ 1) ∧
      BP n (nodesP d t) = (DP d (fun i ↦ (t i : ℝ))).eval (n : ℝ) ∧
      cubeMinimaxError n d = 2 / (1 + BP n (nodesP d t)) ∧
      orMinimaxError n d = 2 / (1 + BP n (nodesP d t)) ∧
      (gP n d t).natDegree ≤ d ∧
      (∀ z ∈ range (n + 1),
        |ORu n z - (gP n d t).eval (z : ℝ)| ≤ 2 / (1 + BP n (nodesP d t))) ∧
      (∀ q : ℝ[X], q.natDegree ≤ d →
        (∀ z ∈ range (n + 1), |ORu n z - q.eval (z : ℝ)| ≤ 2 / (1 + BP n (nodesP d t))) →
        q = gP n d t) ∧
      (∀ k ≤ d, ORu n (t k) - (gP n d t).eval (t k : ℝ) =
        -(2 / (1 + BP n (nodesP d t))) * (-1 : ℝ) ^ (d + k)) ∧
      ORu n n - (gP n d t).eval (n : ℝ) = 2 / (1 + BP n (nodesP d t)) ∧
      IsLeast ((BP n) '' (floorCeilSupports n d : Set (Finset ℕ))) (BP n (nodesP d t)) ∧
      (floorCeilSupports n d).card ≤ 2 ^ (d - 1) ∧
      (∀ P : Finset ℕ, (∀ z ∈ P, z < n) → P.card = d + 1 → BP n (nodesP d t) ≤ BP n P) := by
  obtain ⟨t, ht, hclose, hgrid⟩ := separated_support hd hn hs
  have htn := lt_of_floorCeilRounding ht
  have hadj := ht.2.2.1
  have hval : orMinimaxError n d = 2 / (1 + BP n (nodesP d t)) :=
    le_antisymm (orMinimaxError_le_of (gP_natDegree_le hadj) (gP_error_le hadj htn hgrid))
      (le_orMinimaxError_of (value_halves_of_certified hadj htn hgrid).1)
  obtain ⟨herr, hn'⟩ := certifying_support_errors hadj htn
  refine ⟨t, ht, hclose, hgrid, BP_eq_DP_eval hadj htn, (cubeMinimaxError_eq n d).trans hval,
    hval, gP_natDegree_le hadj, gP_error_le hadj htn hgrid,
    fun q hq hb => gP_eq_of_error_le hadj htn hgrid hq hb, herr, hn', ⟨?_, ?_⟩,
    card_floorCeilSupports n d, fun P hP hcard => certifying_minimizes_BP hadj htn hgrid hP hcard⟩
  · exact ⟨_, mem_floorCeilSupports.mpr ⟨t, ht, rfl⟩, rfl⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨u, hu, rfl⟩ := mem_floorCeilSupports.mp hP
    exact certifying_minimizes_BP hadj htn hgrid (nodesP_lt (lt_of_floorCeilRounding hu))
      (card_nodesP hu.2.2.1)

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.main_paper_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.main_paper_form

/-- **Theorem 2 of the paper, the formula for the output.** The returned nodes form a
certifying floor/ceiling rounding, and with `D` the interpolant on them, the returned
polynomial is `2 D/(1 + D(n)) − 1` and the returned error is `2/(1 + D(n))`, the optimal error
on the cube. -/
theorem solve_paper_form {n d : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) :
    let t := Forced.lookupNode (Forced.solve n d).nodes
    let D := DP d (fun i => (t i : ℝ))
    FloorCeilRounding n d t ∧ (∀ z < n, |D.eval (z : ℝ)| ≤ 1) ∧
      Forced.asPoly (Forced.solve n d).polynomial.coefficients =
        C (2 / (1 + D.eval (n : ℝ))) * D - 1 ∧
      ((Forced.solve n d).polynomial.error : ℝ) = 2 / (1 + D.eval (n : ℝ)) ∧
      cubeMinimaxError n d = 2 / (1 + D.eval (n : ℝ)) := by
  dsimp only
  obtain ⟨ht, hgrid⟩ := Forced.solve_certificate hd h
  have htn := lt_of_floorCeilRounding ht
  have hpoly : (Forced.solve n d).polynomial =
      Forced.fromNodes n d (Forced.lookupNode (Forced.solve n d).nodes) := rfl
  obtain ⟨herr, hcoef⟩ := Forced.fromNodes_correct ht.2.2.1 htn
  have hB := BP_eq_DP_eval ht.2.2.1 htn
  have hcorr : orMinimaxError n d = ((Forced.solve n d).polynomial.error : ℝ) :=
    (Forced.solve_correct hd h).1
  refine ⟨ht, hgrid, ?_, ?_, ?_⟩
  · rw [hpoly, hcoef, gP, hB]
  · rw [hpoly, herr, hB]
  · rw [cubeMinimaxError_eq, hcorr, hpoly, herr, hB]

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.solve_paper_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.solve_paper_form

/-- The lift `g(n − Σ xᵢ)` of the returned polynomial `g` is an optimal approximation of OR on
the cube. -/
theorem solve_lift_optimal {n d : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) :
    let g := Forced.asPoly (Forced.solve n d).polynomial.coefficients
    (liftPoly n g).totalDegree ≤ d ∧
      (∀ x : Fin n → Bool, evalB (liftPoly n g) x = g.eval ((n : ℝ) - ∑ i, toReal x i)) ∧
      ∀ x : Fin n → Bool, |ORpm x - evalB (liftPoly n g) x| ≤ cubeMinimaxError n d := by
  dsimp only
  obtain ⟨hval, hdeg, herr, -⟩ := Forced.solve_correct hd h
  refine ⟨(totalDegree_liftPoly_le n _).trans hdeg, fun x => evalB_liftPoly n _ x, fun x => ?_⟩
  rw [cubeMinimaxError_eq, hval, evalB_liftPoly, sum_toReal, ← Nat.cast_sub (wt_le x)]
  exact herr (n - wt x) (mem_range.mpr (by omega))

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.solve_lift_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.solve_lift_optimal

-- Running the algorithm at `(n, d) = (90, 5)`, as shown in the reader.
/--
info: { nodes := #[0, 9, 31, 58, 80, 89],
  changes := [1, 4],
  visits := 16,
  polynomial := { coefficients := [(-4651586 : Rat)/2635825,
                                   (2042776 : Rat)/4744485,
                                   (-5508121 : Rat)/142334550,
                                   (86638 : Rat)/71167275,
                                   (-89 : Rat)/5693382,
                                   (1 : Rat)/14233455],
                  error := (2015761 : Rat)/2635825 } }
-/
#guard_msgs (whitespace := lax) in
#eval Forced.solve 90 5

/-- **Theorem 3 of the paper, as bounds on the optimal error on the cube.** -/
theorem explicit_paper_form (n d : ℕ) :
    let a := Real.cosh ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))
    (2 ≤ n → cubeMinimaxError n d ≤ 2 / (1 + a)) ∧
    (1 ≤ d → (d : ℝ) ^ 2 ≤ ((n : ℝ) - 1) / 2 →
      (1 - (d : ℝ) ^ 6 / (4 * (n : ℝ) ^ 3)) * (2 / (1 + a)) ≤ cubeMinimaxError n d) ∧
    (8 ≤ n → (d : ℝ) ≤ Real.sqrt ((n : ℝ) / 2) - 1 →
      44 / (21 + 23 * Real.cosh (Real.sqrt 2)) ≤ cubeMinimaxError n d ∧
        (61 : ℝ) / 100 < cubeMinimaxError n d) := by
  intro a
  rw [cubeMinimaxError_eq]
  refine ⟨fun hn => ?_, fun hd hd2 => ?_, fun hn hd => ?_⟩
  · obtain ⟨q, hq, hb⟩ := cheb_upper_bound n d (by exact_mod_cast (show 1 < n by omega))
    exact orMinimaxError_le_of hq hb
  · exact le_orMinimaxError_of (cheb_lower_bound_tail n d hd hd2)
  · have h := le_orMinimaxError_of (cheb_lower_bound_constant n d hn hd)
    exact ⟨h, sharp_constant_gt.trans_le h⟩

/-- info: 'Lee26ChebyshevRoundingHeadlineVerification.explicit_paper_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lee26ChebyshevRoundingHeadlineVerification.explicit_paper_form

/-- The example of the reading guide: on the cube, OR is `+1` at the all-zero point and `−1`
at a point with one bit set. -/
example : ORpm (fun _ : Fin 3 => false) = 1 ∧ ORpm (fun i : Fin 3 => decide (i = 0)) = -1 := by
  constructor
  · show ORu 3 (3 - wt fun _ : Fin 3 => false) = 1
    rw [show (wt fun _ : Fin 3 => false) = 0 by decide]
    simp [ORu]
  · show ORu 3 (3 - wt fun i : Fin 3 => decide (i = 0)) = -1
    rw [show (wt fun i : Fin 3 => decide (i = 0)) = 1 by decide]
    simp [ORu]

end SmallFacts

end Lee26ChebyshevRoundingHeadlineVerification
