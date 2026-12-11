import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Fourier coefficients of an entire periodic function on horizontal lines.
Contour translation supplies the exponential decay used in Bernstein approximation. -/

namespace ApproxDegOr.Scaling.FourierStrip

open Complex Real Filter Set MeasureTheory intervalIntegral
open scoped Topology

noncomputable section

private abbrev period : ℝ := 2*Real.pi
private instance : Fact (0 < period) := ⟨by unfold period; positivity⟩

def wave (n : ℤ) (z : ℂ) : ℂ := Complex.exp ((n:ℂ)*I*z)

private theorem wave_periodic (n : ℤ) : Function.Periodic (wave n) (period : ℂ) := by
  intro z
  rw [wave, mul_add, Complex.exp_add]
  have hh : (n:ℂ)*I*(period:ℂ) = n*(2*(π:ℂ)*I) := by dsimp [period]; push_cast; ring
  rw [hh,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rfl

private theorem wave_norm (n : ℤ) (z : ℂ) : ‖wave n z‖ = Real.exp (-(n:ℝ)*z.im) := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem wave_line (n : ℤ) (x y : ℝ) :
    wave n ((x:ℂ)+y*I) = Real.exp (-(n:ℝ)*y) * wave n x := by
  rw [wave, mul_add, Complex.exp_add, Complex.ofReal_exp]
  rw [show (n:ℂ)*I*((y:ℂ)*I) = ↑(-(n:ℝ)*y) by push_cast; linear_combination (n:ℂ)*y*Complex.I_mul_I]
  rw [mul_comm]
  rfl

private def lineMap {g : ℂ → ℂ} (hp : Function.Periodic g (period : ℂ))
    (hc : Continuous g) (y : ℝ) : C(AddCircle period, ℂ) := by
  let f := fun x : ℝ => g ((x:ℂ)+y*I)
  have h : Function.Periodic f period := by
    intro x
    dsimp [f]
    rw [Complex.ofReal_add, add_right_comm, hp]
  refine ⟨h.lift, (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 ?_⟩
  change Continuous (fun x : ℝ => h.lift (x : AddCircle period))
  simp only [Function.Periodic.lift_coe]
  exact hc.comp (Complex.continuous_ofReal.add continuous_const)

private theorem lineMap_at {g : ℂ → ℂ} (hp : Function.Periodic g (period : ℂ))
    (hc : Continuous g) (y x : ℝ) : lineMap hp hc y (x : AddCircle period) = g ((x:ℂ)+y*I) := rfl

def lineCoeff (g : ℂ → ℂ) (y : ℝ) (n : ℤ) : ℂ :=
  (period : ℂ)⁻¹ * ∫ x : ℝ in 0..period, wave (-n) x * g ((x:ℂ)+y*I)

private theorem fourier_wave (n : ℤ) (x : ℝ) : fourier n (x : AddCircle period) = wave n x := by
  rw [fourier_coe_apply, wave]
  congr 1
  dsimp [period]
  push_cast
  field_simp

private theorem fourier_line {g : ℂ → ℂ} (hp : Function.Periodic g (period : ℂ))
    (hc : Continuous g) (y : ℝ) (n : ℤ) : fourierCoeff (lineMap hp hc y) n = lineCoeff g y n := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [zero_add, fourier_wave, lineMap_at, smul_eq_mul, lineCoeff, Complex.real_smul, one_div,
    Complex.ofReal_inv]

theorem lineCoeff_shift {g : ℂ → ℂ} (hp : Function.Periodic g (period : ℂ))
    (hd : Differentiable ℂ g) (y : ℝ) (n : ℤ) :
    lineCoeff g y n = Real.exp (-(n:ℝ)*y)*lineCoeff g 0 n := by
  let f := fun z : ℂ => wave (-n) z * g z
  have hf : Differentiable ℂ f :=
    ((differentiable_id.const_mul _).cexp).mul hd
  have hfper : Function.Periodic f (period : ℂ) := (wave_periodic (-n)).mul hp
  have hcancel (t : ℝ) : f ((period:ℂ)+t*I) = f ((t:ℂ)*I) := by
    rw [add_comm]; exact hfper _
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f 0 ⟨period,y⟩ hf.differentiableOn
  simp only [Complex.zero_re, Complex.zero_im, Complex.real_smul, Complex.ofReal_zero,
    zero_mul, add_zero, zero_add, hcancel, add_sub_cancel_right, sub_eq_zero] at h
  have hline (x : ℝ) : f ((x:ℂ)+y*I) =
      (Real.exp ((n:ℝ)*y) : ℂ) * (wave (-n) x * g ((x:ℂ)+y*I)) := by
    dsimp only [f]
    rw [wave_line]
    push_cast
    ring
  simp_rw [hline] at h
  rw [intervalIntegral.integral_const_mul] at h
  have hn : Real.exp (-(n:ℝ)*y) * Real.exp ((n:ℝ)*y) = 1 := by rw [← Real.exp_add]; ring_nf; simp
  have hn' := congrArg Complex.ofReal hn
  push_cast only [Complex.ofReal_mul,Complex.ofReal_one] at hn'
  simp only [lineCoeff, Complex.ofReal_zero, zero_mul, add_zero]
  change (period:ℂ)⁻¹ * _ = (Real.exp (-(n:ℝ)*y):ℂ)*((period:ℂ)⁻¹ * ∫ x : ℝ in 0..period, f x)
  rw [h]
  rw [← mul_assoc, mul_comm (Real.exp (-(n:ℝ)*y) : ℂ) _, mul_assoc, ← mul_assoc (Real.exp (-(n:ℝ)*y) : ℂ), hn', one_mul]

private theorem coeff_line_bound {g : ℂ → ℂ} {M y : ℝ} (hb : ∀ x : ℝ, ‖g ((x:ℂ)+y*I)‖ ≤ M)
    (n : ℤ) : ‖lineCoeff g y n‖ ≤ M := by
  rw [lineCoeff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Fact.out : 0 < period)]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := period)
    (f := fun x : ℝ => wave (-n) x * g ((x:ℂ)+y*I)) (C := M) (fun x _ => by
      simpa only [norm_mul,wave_norm,Complex.ofReal_im,mul_zero,Real.exp_zero,one_mul] using hb x)
  rw [sub_zero,abs_of_pos (Fact.out : 0 < period)] at hh
  rw [← div_eq_inv_mul, div_le_iff₀ (Fact.out : 0 < period)]
  exact hh

/-- Exponential decay from the two boundary lines of a horizontal strip. -/
theorem coeff_bound {g : ℂ → ℂ} (hp : Function.Periodic g (period : ℂ))
    (hd : Differentiable ℂ g) {s M : ℝ} (hb : ∀ x : ℝ, ∀ y ∈ ({-s,s} : Set ℝ), ‖g ((x:ℂ)+y*I)‖ ≤ M)
    (n : ℤ) : ‖lineCoeff g 0 n‖ ≤ M*Real.exp (-|(n:ℝ)| *s) := by
  let y := if 0 ≤ n then -s else s
  have hy : y ∈ ({-s,s} : Set ℝ) := by dsimp [y]; split <;> simp
  have hsign : -(n:ℝ)*y = |(n:ℝ)| *s := by
    dsimp [y]; split_ifs with hn
    · rw [abs_of_nonneg (by exact_mod_cast hn)] <;> ring
    · rw [abs_of_neg (by exact_mod_cast (lt_of_not_ge hn : n < 0))] <;> ring
  have hh := coeff_line_bound (fun x => hb x y hy) n
  rw [lineCoeff_shift hp hd, norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),hsign] at hh
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith

private theorem summable_decay {a M : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => M * Real.exp (-(|(n : ℝ)| * a))) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  have h : Summable (fun n : ℕ => M * Real.exp (-a) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left M
  constructor <;> apply h.congr <;> intro n <;>
    simp [← Real.exp_nat_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

private theorem weighted_bound (n : ℤ) {s y M : ℝ} {c : ℂ}
    (h : ‖c‖ ≤ M * Real.exp (-|(n : ℝ)| * s)) :
    ‖(Real.exp (-(n:ℝ)*y) : ℂ)*c‖ ≤ M * Real.exp (-(|(n:ℝ)| * (s-|y|))) := by
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (Real.exp_pos _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-(n:ℝ)*y)*(M*Real.exp (-|(n:ℝ)| * s)) := by gcongr
    _ = M * Real.exp (-(n:ℝ)*y + -|(n:ℝ)| * s) := by rw [Real.exp_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hM
      rw [Real.exp_le_exp]
      linarith [neg_le_abs ((n:ℝ)*y), abs_mul (n:ℝ) y]

/-- Absolute convergence and Fourier inversion at each interior point of the strip. -/
theorem fourier_sum {g : ℂ → ℂ} (hp : Function.Periodic g (period : ℂ))
    (hd : Differentiable ℂ g) {s M : ℝ}
    (hb : ∀ x : ℝ, ∀ y ∈ ({-s,s} : Set ℝ), ‖g ((x:ℂ)+y*I)‖ ≤ M)
    (z : ℂ) (hz : |z.im| < s) :
    HasSum (fun n : ℤ => lineCoeff g 0 n * wave n z) (g z) := by
  have hsum : Summable (fourierCoeff (lineMap hp hd.continuous z.im)) := by
    apply Summable.of_norm_bounded (summable_decay (M := M) (sub_pos.mpr hz))
    intro n
    rw [fourier_line,lineCoeff_shift hp hd]
    exact weighted_bound n (coeff_bound hp hd hb n)
  have h := has_pointwise_sum_fourier_series_of_summable hsum (z.re : AddCircle period)
  simp only [fourier_line, fourier_wave, lineMap_at, Complex.re_add_im, smul_eq_mul] at h
  apply h.congr_fun
  intro n
  have hw : wave n z = (Real.exp (-(n:ℝ)*z.im) : ℂ) * wave n z.re := by
    calc
      _ = wave n ((z.re:ℂ)+z.im*I) := congrArg _ (Complex.re_add_im z).symm
      _ = _ := wave_line n z.re z.im
  rw [hw, lineCoeff_shift hp hd z.im n]
  ring

end

end ApproxDegOr.Scaling.FourierStrip
