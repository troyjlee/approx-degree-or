import ApproxDegOr.Rounding.SixExistence
import ApproxDegOr.Rounding.FiveExistence
import ApproxDegOr.Rounding.MainTheorem

set_option linter.style.header false

/-!
# Degree six: the full rounding conjecture (`prop:dsix`)

Combining the construction (`six_exists`), the certificate
(`six_certifies`) and the conversion (`full_of_certifying_rounding`): for
every `n ≥ 7` some symmetric floor/ceil rounding of the Chebyshev targets
certifies, `g_P` is the unique best degree-`6` approximation of `OR_n`, and
`α₆(OR_n) = 2/(1 + B_P)` exactly.

The targets halve: `sin²(kπ/12)` for `k = 1, …, 5` are
`(2−√3)/4, 1/4, 1/2, 3/4, (2+√3)/4`, so only `t₁` (and its mirror) needs
the `√3` legality window; `t₂, t₃` and their mirrors are windows around
the rational targets `N/4, N/2, 3N/4`.
-/

namespace ApproxDegOr

open Real Polynomial

/-! ## The Chebyshev targets at `d = 6` -/

lemma sin_sq_six_one : Real.sin (Real.pi / 12) ^ 2 = (2 - Real.sqrt 3) / 4 := by
  rw [sin_sq_eq, show (2 : ℝ) * (Real.pi / 12) = Real.pi / 6 from by ring,
    Real.cos_pi_div_six]
  ring

lemma sin_sq_six_two : Real.sin (Real.pi / 6) ^ 2 = 1 / 4 := by
  rw [sin_sq_eq, show (2 : ℝ) * (Real.pi / 6) = Real.pi / 3 from by ring,
    Real.cos_pi_div_three]
  norm_num

lemma sin_sq_six_three : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
  rw [sin_sq_eq, show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 from by ring,
    Real.cos_pi_div_two]
  norm_num

lemma sin_sq_six_four : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
  rw [sin_sq_eq, show (2 : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 from by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

lemma sin_sq_six_five : Real.sin (5 * Real.pi / 12) ^ 2 = (2 + Real.sqrt 3) / 4 := by
  rw [sin_sq_eq, show (2 : ℝ) * (5 * Real.pi / 12) = Real.pi - Real.pi / 6 from by ring,
    Real.cos_pi_sub, Real.cos_pi_div_six]
  ring

/-! ## The main theorem -/

set_option maxHeartbeats 1000000 in
-- Five rounding conversions, each through a cast-and-halve rewrite.
/-- **`prop:dsix`, full form.**  `conj:rounding` holds for `d = 6`: for every
`n ≥ 7` some symmetric floor/ceil rounding of the Chebyshev points certifies,
`g_P` is the unique best degree-`6` approximation of `OR_n`, and
`α₆(OR_n) = 2/(1 + B_P)` exactly. -/
theorem six_conjecture_full {n : ℕ} (hn : 7 ≤ n) : CertifiedOptimalRounding n 6 := by
  have hN6 : (6 : ℤ) ≤ (n : ℤ) - 1 := by
    have : (7 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    omega
  obtain ⟨t1, t2, t3, h1, h2, h3, h4, h5, hW, hin2, hout2, hin1, hout1, ht2w, hwin⟩ :=
    six_exists hN6
  set N : ℤ := (n : ℤ) - 1 with hNdef
  have hNr : ((N : ℤ) : ℝ) = (n : ℝ) - 1 := by rw [hNdef]; push_cast; ring
  have hcert := six_certifies h1 h2 h3 h4 h5 hW hin2 hout2 hin1 hout1
  have ht2c : |((4 * t2 - N : ℤ) : ℝ)| ≤ 2 := by exact_mod_cast ht2w
  refine full_of_certifying_rounding (d := 6) (tz := sixNodes N t1 t2 t3) ?_ rfl rfl ?_ hcert
  · intro i hi
    interval_cases i <;>
      simp only [Nat.reduceAdd, sixNodes_zero, sixNodes_one, sixNodes_two, sixNodes_three,
        sixNodes_four, sixNodes_five, sixNodes_six] <;> omega
  · -- the nodes are floor/ceil roundings of the targets
    have hpi : ∀ k : ℕ,
        ((k : ℝ) * Real.pi / (2 * ((6 : ℕ) : ℝ))) = (k : ℝ) * Real.pi / 12 := by
      intro k; push_cast; ring
    intro k hk0 hk6
    interval_cases k
    · rw [sixNodes_one, hpi 1,
        show ((1 : ℕ) : ℝ) * Real.pi / 12 = Real.pi / 12 from by push_cast; ring,
        sin_sq_six_one]
      refine round_of_abs_lt_one ?_
      rw [show ((t1 : ℤ) : ℝ) - ((n : ℝ) - 1) * ((2 - Real.sqrt 3) / 4)
          = -(((N - 2 * t1 : ℤ) : ℝ) - (N : ℝ) * Real.sqrt 3 / 2) / 2 from by
        rw [← hNr]; push_cast; ring, abs_div, abs_neg]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [hwin]
    · rw [sixNodes_two, hpi 2,
        show ((2 : ℕ) : ℝ) * Real.pi / 12 = Real.pi / 6 from by push_cast; ring,
        sin_sq_six_two]
      refine round_of_abs_lt_one ?_
      rw [show ((t2 : ℤ) : ℝ) - ((n : ℝ) - 1) * (1 / 4)
          = ((4 * t2 - N : ℤ) : ℝ) / 4 from by rw [← hNr]; push_cast; ring, abs_div]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      linarith [ht2c]
    · rw [sixNodes_three, hpi 3,
        show ((3 : ℕ) : ℝ) * Real.pi / 12 = Real.pi / 4 from by push_cast; ring,
        sin_sq_six_three]
      refine round_of_abs_lt_one ?_
      rw [show ((t3 : ℤ) : ℝ) - ((n : ℝ) - 1) * (1 / 2)
          = ((2 * t3 - N : ℤ) : ℝ) / 2 from by rw [← hNr]; push_cast; ring, abs_div]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rcases h3 with h | h <;> rw [h] <;> norm_num
    · rw [sixNodes_four, hpi 4,
        show ((4 : ℕ) : ℝ) * Real.pi / 12 = Real.pi / 3 from by push_cast; ring,
        sin_sq_six_four]
      refine round_of_abs_lt_one ?_
      rw [show ((N - t2 : ℤ) : ℝ) - ((n : ℝ) - 1) * (3 / 4)
          = -((4 * t2 - N : ℤ) : ℝ) / 4 from by
        rw [← hNr]; push_cast; ring, abs_div, abs_neg]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      linarith [ht2c]
    · rw [sixNodes_five, hpi 5,
        show ((5 : ℕ) : ℝ) * Real.pi / 12 = 5 * Real.pi / 12 from by push_cast; ring,
        sin_sq_six_five]
      refine round_of_abs_lt_one ?_
      rw [show ((N - t1 : ℤ) : ℝ) - ((n : ℝ) - 1) * ((2 + Real.sqrt 3) / 4)
          = (((N - 2 * t1 : ℤ) : ℝ) - (N : ℝ) * Real.sqrt 3 / 2) / 2 from by
        rw [← hNr]; push_cast; ring, abs_div]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [hwin]

/-- **`prop:dsix`, value form**: `RoundingConjectureValue n 6` for every
`n ≥ 7`. -/
theorem six_conjecture {n : ℕ} (hn : 7 ≤ n) : RoundingConjectureValue n 6 :=
  full_imp_value (six_conjecture_full hn)

end ApproxDegOr
