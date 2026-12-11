import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

/-! The arithmetic profile in the first correction to the critical OR error.
The zeroth term of each series is zero under Lean's convention for division. -/

namespace ApproxDegOr.Scaling

open Real

noncomputable section

def integerDistance (x : ℝ) : ℝ := ‖(x : UnitAddCircle)‖

theorem integerDistance_eq (x : ℝ) : integerDistance x = |x - round x| :=
  UnitAddCircle.norm_eq

theorem integerDistance_le_half (x : ℝ) : integerDistance x ≤ 1 / 2 := by
  rw [integerDistance_eq]
  exact abs_sub_round x

theorem integerDistance_nonneg (x : ℝ) : 0 ≤ integerDistance x := norm_nonneg _

theorem integerDistance_le_abs (x : ℝ) : integerDistance x ≤ |x| := by
  simpa [integerDistance_eq] using round_le x 0

theorem integerDistance_add_int (x : ℝ) (k : ℤ) :
    integerDistance (x + k) = integerDistance x := by
  simp [integerDistance_eq, round_add_intCast]

theorem continuous_integerDistance : Continuous integerDistance :=
  (AddCircle.continuous_mk' (1 : ℝ)).norm

def profileTerm (v : ℝ) (j : ℕ) : ℝ := integerDistance (v * j^2)^2 / (j : ℝ)^4

def profile (v : ℝ) : ℝ := ∑' j, profileTerm v j

private theorem term_nonneg (v : ℝ) (j : ℕ) : 0 ≤ profileTerm v j := by
  unfold profileTerm
  positivity

private theorem term_le (v : ℝ) (j : ℕ) :
    profileTerm v j ≤ (1/4 : ℝ) * (1 / (j : ℝ)^4) := by
  rw [profileTerm, mul_one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [sq_le_sq' (by linarith [integerDistance_nonneg (v * j^2)] :
    -(1/2 : ℝ) ≤ integerDistance (v * j^2)) (integerDistance_le_half (v * j^2))]

theorem profile_summable (v : ℝ) : Summable (profileTerm v) :=
  (hasSum_zeta_four.summable.mul_left (1/4 : ℝ)).of_nonneg_of_le (term_nonneg v) (term_le v)

theorem continuous_profile : Continuous profile := by
  apply continuous_tsum (u := fun j : ℕ => (1/4 : ℝ) * (1/(j : ℝ)^4))
  · intro j
    exact ((continuous_integerDistance.comp (continuous_id.mul continuous_const)).pow 2).div_const _
  · exact hasSum_zeta_four.summable.mul_left _
  · intro j v
    simpa only [Real.norm_eq_abs, abs_of_nonneg (term_nonneg v j)] using term_le v j

theorem profile_add_int (v : ℝ) (k : ℤ) : profile (v + k) = profile v := by
  apply tsum_congr
  intro j
  simp only [profileTerm, add_mul]
  congr 2
  convert integerDistance_add_int (v * j^2) (k * (j : ℤ)^2) using 1 <;> norm_cast

theorem profile_periodic : Function.Periodic profile 1 := fun x => by
  simpa using profile_add_int x 1

theorem profile_nonneg (v : ℝ) : 0 ≤ profile v := tsum_nonneg (term_nonneg v)

theorem profile_zero_iff (v : ℝ) : profile v = 0 ↔ ∃ k : ℤ, v = k := by
  constructor
  · intro hv
    have h := (profile_summable v).le_tsum 1 fun j _ => term_nonneg v j
    change profileTerm v 1 ≤ profile v at h
    simp [hv, profileTerm] at h
    have hd : integerDistance v = 0 := by nlinarith
    exact ⟨round v, by simpa [integerDistance_eq, sub_eq_zero] using hd⟩
  · rintro ⟨k, rfl⟩
    rw [← zero_add (k : ℝ), profile_add_int]
    simp [profile, profileTerm, integerDistance_eq]

private theorem even_injective : Function.Injective (fun k : ℕ => 2*k) := by
  intro i j h
  dsimp at h
  omega

private theorem odd_injective : Function.Injective (fun k : ℕ => 2*k+1) := by
  intro i j h
  dsimp at h
  omega

private theorem integerDistance_half : integerDistance (1/2) = 1/2 := by
  simpa [integerDistance] using AddCircle.norm_half_period_eq (1 : ℝ)

private theorem half_even (n : ℕ) (t : ℝ) :
    integerDistance ((1/2+t)*(2*(n : ℝ))^2) = integerDistance (t*(2*(n : ℝ))^2) := by
  convert integerDistance_add_int (t*(2*(n : ℝ))^2) (2*(n : ℤ)^2) using 2 <;> push_cast <;> ring

private theorem half_odd (n : ℕ) : integerDistance ((1/2)*(2*(n : ℝ)+1)^2) = 1/2 := by
  calc
    _ = integerDistance ((1/2 : ℝ) + ((2*(n : ℤ)^2+2*(n : ℤ) : ℤ) : ℝ)) := by
      congr 1
      push_cast
      ring
    _ = _ := (integerDistance_add_int _ _).trans integerDistance_half

private theorem even_term_half (n : ℕ) : profileTerm (1/2) (2*n) = 0 := by
  simp only [profileTerm, Nat.cast_mul, Nat.cast_ofNat]
  rw [← add_zero (1/2 : ℝ), half_even]
  simp [integerDistance_eq]

private theorem odd_term_half (n : ℕ) :
    profileTerm (1/2) (2*n+1) = (1/4 : ℝ) * (1 / ((2*n+1 : ℕ) : ℝ)^4) := by
  simp only [profileTerm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, half_odd]
  ring

/-- Exact height of the quadratic rounding profile at a half-integer. -/
theorem profile_half : profile (1/2) = π^4/384 := by
  let f := fun n : ℕ => 1 / (n : ℝ)^4
  have hs : Summable f := hasSum_zeta_four.summable
  have he : (∑' k : ℕ, f (2*k)) = (1/16 : ℝ) * (π^4/90) := by
    rw [← hasSum_zeta_four.tsum_eq, ← tsum_mul_left]
    apply tsum_congr
    intro k
    simp [f, mul_pow]
    ring
  have hsplit := tsum_even_add_odd (f := f) (hs.comp_injective even_injective)
    (hs.comp_injective odd_injective)
  have ht := hasSum_zeta_four.tsum_eq
  change (∑' j, f j) = _ at ht
  rw [he, ht] at hsplit
  rw [profile, ← tsum_even_add_odd ((profile_summable _).comp_injective even_injective)
    ((profile_summable _).comp_injective odd_injective)]
  simp only [even_term_half, tsum_zero, zero_add, odd_term_half, tsum_mul_left]
  change (1/4 : ℝ) * (∑' k, f (2*k+1)) = _
  linarith

private theorem half_distance_displaced (t : ℝ) (ht : |t| ≤ 1/2) :
    integerDistance (1/2+t) = 1/2-|t| := by
  have h := abs_le.mp ht
  by_cases hp : 0 ≤ t
  · rw [abs_of_nonneg hp, show 1/2+t = (t-1/2)+(1 : ℤ) by push_cast; ring,
      integerDistance_add_int, integerDistance,
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by
        rw [abs_one, abs_le]; constructor <;> linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_neg (lt_of_not_ge hp), integerDistance,
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by
        rw [abs_one, abs_le]; constructor <;> linarith), abs_of_nonneg (by linarith)]
    ring

private theorem even_gain (t : ℝ) (n : ℕ) :
    profileTerm (1/2+t) (2*n) ≤ (|t|/8) * (1/(n : ℝ)^2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [profileTerm]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  simp only [profileTerm, Nat.cast_mul, Nat.cast_ofNat, half_even]
  let D := integerDistance (t*(2*(n : ℝ))^2)
  have h1 : D ≤ 1/2 := integerDistance_le_half _
  have h2 : D ≤ |t| *(2*(n : ℝ))^2 := by
    calc
      D ≤ |t * (2*(n : ℝ))^2| := integerDistance_le_abs _
      _ = _ := by rw [abs_mul, abs_of_nonneg (sq_nonneg (2*(n : ℝ))) ]
  change D^2 / _ ≤ _
  have h := mul_le_mul h1 h2 (integerDistance_nonneg _) (by norm_num)
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr (show D^2 ≤ (1/2)*(|t| *(2*(n : ℝ))^2) by nlinarith))
    (sq_nonneg (n : ℝ))]

/-- A quantitative gap away from half-integers; the even-index gains are
bounded by ζ(2)|t|/8, and the first odd index loses at least |t|/2. -/
theorem profile_half_gap (t : ℝ) (ht : |t| ≤ 1/2) :
    profile (1/2+t) ≤ profile (1/2) - (1/2-π^2/48)*|t| := by
  let oddTerm := fun (v : ℝ) (n : ℕ) => profileTerm v (2*n+1)
  have ho (v : ℝ) : Summable (oddTerm v) := (profile_summable v).comp_injective odd_injective
  have he (v : ℝ) : Summable (fun n : ℕ => profileTerm v (2*n)) :=
    (profile_summable v).comp_injective even_injective
  have evenSum := (he (1/2+t)).tsum_le_tsum (even_gain t) (hasSum_zeta_two.summable.mul_left (|t|/8))
  rw [tsum_mul_left, hasSum_zeta_two.tsum_eq] at evenSum
  have first : oddTerm (1/2+t) 0 ≤ oddTerm (1/2) 0 - |t|/2 := by
    change profileTerm (1/2+t) 1 ≤ profileTerm (1/2) 1 - |t|/2
    simp only [profileTerm, Nat.cast_one, one_pow, mul_one, div_one,
      half_distance_displaced t ht, integerDistance_half]
    nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.mpr ht)]
  have tail : ∀ n : ℕ, oddTerm (1/2+t) (n+1) ≤ oddTerm (1/2) (n+1) := by
    intro n
    exact (term_le _ _).trans_eq (odd_term_half _).symm
  have tailSum := ((summable_nat_add_iff 1).2 (ho (1/2+t))).tsum_le_tsum tail
    ((summable_nat_add_iff 1).2 (ho (1/2)))
  have split (v : ℝ) : profile v = (∑' n : ℕ, profileTerm v (2*n)) +
      (oddTerm v 0 + ∑' n, oddTerm v (n+1)) := by
    rw [profile, ← tsum_even_add_odd (he v) (ho v), ← (ho v).tsum_eq_zero_add]
  rw [split, split (1/2)]
  simp only [even_term_half, tsum_zero, zero_add]
  linarith

/-- The maximum occurs precisely at the half-integers. -/
theorem profile_max_iff (v : ℝ) :
    profile v ≤ π^4/384 ∧ (profile v = π^4/384 ↔ ∃ k : ℤ, v = 1/2+k) := by
  let k := round (v-1/2)
  let t := v-1/2-(k : ℝ)
  have ht : |t| ≤ 1/2 := abs_sub_round _
  have hv : v = (1/2+t)+(k : ℝ) := by dsimp [t]; ring
  have eqp : profile v = profile (1/2+t) := (congrArg profile hv).trans (profile_add_int _ _)
  have h := profile_half_gap t ht
  rw [profile_half] at h
  have hc : 0 < 1/2-π^2/48 := by nlinarith [sq_lt_sq' (by linarith [pi_pos] : -(4:ℝ) < π) pi_lt_four]
  constructor
  · rw [eqp]
    nlinarith [mul_nonneg hc.le (abs_nonneg t)]
  · constructor
    · intro heq
      rw [eqp] at heq
      have hzero : t = 0 := by
        by_contra hn
        nlinarith [mul_pos hc (abs_pos.mpr hn)]
      exact ⟨k, by rw [hv, hzero, add_zero]⟩
    · rintro ⟨i, rfl⟩
      rw [profile_add_int, profile_half]

end

end ApproxDegOr.Scaling
