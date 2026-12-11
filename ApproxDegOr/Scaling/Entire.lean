import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Even entire functions of vertical exponential type, sampled on the square-root
grid. The admissibility predicate includes the symmetry making evaluation at `I` real. -/

namespace ApproxDegOr.Scaling

open Complex Real Set
open scoped ComplexConjugate

noncomputable section

structure OfType (τ : ℝ) (F : ℂ → ℂ) : Prop where
  holomorphic : Differentiable ℂ F
  even : Function.Even F
  conjugate : ∀ z, F (conj z) = conj (F z)
  growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖F z‖ ≤ C * Real.exp (τ * |z.im|)

def sampled (F : ℂ → ℂ) : Prop := ∀ k : ℕ, ‖F (Real.sqrt k)‖ ≤ 1

def entireValues (τ : ℝ) : Set ℝ := {v | ∃ F, OfType τ F ∧ sampled F ∧ F I = (v : ℂ)}

def entireMax (τ : ℝ) : ℝ := sSup (entireValues τ)

def criticalError (γ : ℝ) : ℝ := 2 / (1 + entireMax (2*γ))

theorem OfType.real_at_I {τ : ℝ} {F : ℂ → ℂ} (h : OfType τ F) : (F I).im = 0 := by
  have h1 := h.conjugate I
  rw [Complex.conj_I, h.even] at h1
  have h2 := congrArg Complex.im h1
  simp only [Complex.conj_im] at h2
  linarith

theorem trig_norm (z : ℂ) :
    ‖Complex.cos z‖ ≤ Real.exp |z.im| ∧ ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have hp : ‖Complex.exp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simpa using neg_le_abs z.im
  have hm : ‖Complex.exp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simpa using le_abs_self z.im
  constructor
  · rw [Complex.cos, norm_div, Complex.norm_two, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    linarith [norm_add_le (Complex.exp (z*I)) (Complex.exp (-z*I))]
  · rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two,
      div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    linarith [norm_sub_le (Complex.exp (-z*I)) (Complex.exp (z*I))]

def typeCos (τ : ℝ) (z : ℂ) := Complex.cos (τ*z)

theorem typeCos_ofType {τ : ℝ} (hτ : 0 ≤ τ) : OfType τ (typeCos τ) where
  holomorphic := Complex.differentiable_cos.comp (differentiable_id.const_mul _)
  even z := by simp [typeCos]
  conjugate z := by simp [typeCos, ← Complex.cos_conj]
  growth := ⟨1, zero_le_one, fun z => by
    simpa [typeCos, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg hτ] using (trig_norm (τ*z)).1⟩

theorem typeCos_sampled (τ : ℝ) : sampled (typeCos τ) := by
  intro k
  simp only [typeCos, ← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

theorem typeCos_at_I (τ : ℝ) : typeCos τ I = (Real.cosh τ : ℂ) := by
  rw [typeCos, Complex.cos_mul_I, Complex.ofReal_cosh]

theorem cosh_mem_entireValues {τ : ℝ} (hτ : 0 ≤ τ) : Real.cosh τ ∈ entireValues τ :=
  ⟨typeCos τ, typeCos_ofType hτ, typeCos_sampled τ, typeCos_at_I τ⟩

theorem OfType.mul {τ σ : ℝ} {F G : ℂ → ℂ} (hF : OfType τ F) (hG : OfType σ G) :
    OfType (τ+σ) (fun z => F z * G z) where
  holomorphic := hF.holomorphic.mul hG.holomorphic
  even z := by dsimp; rw [hF.even, hG.even]
  conjugate z := by rw [hF.conjugate, hG.conjugate, map_mul]
  growth := by
    obtain ⟨A,hA,ha⟩ := hF.growth
    obtain ⟨B,hB,hb⟩ := hG.growth
    refine ⟨A*B, mul_nonneg hA hB, fun z => ?_⟩
    rw [norm_mul, add_mul, Real.exp_add]
    calc
      _ ≤ (A * Real.exp _) * (B * Real.exp _) := mul_le_mul (ha z) (hb z) (norm_nonneg _) (mul_nonneg hA (Real.exp_pos _).le)
      _ = _ := by ring

theorem mul_cosh_mem_entireValues {v τ σ : ℝ} (hσ : 0 ≤ σ) (hv : v ∈ entireValues τ) :
    v * Real.cosh σ ∈ entireValues (τ+σ) := by
  obtain ⟨F, hF, hf, hval⟩ := hv
  refine ⟨_, hF.mul (typeCos_ofType hσ), ?_, ?_⟩
  · intro k
    rw [norm_mul]
    simpa using mul_le_mul (hf k) (typeCos_sampled σ k) (norm_nonneg _) zero_le_one
  · rw [hval, typeCos_at_I, Complex.ofReal_mul]

/-- Multiplication by a cosine increases the attainable exterior value. -/
theorem entireMax_mul_cosh_le {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hb : BddAbove (entireValues (τ+σ))) : entireMax τ * Real.cosh σ ≤ entireMax (τ+σ) := by
  have hc := Real.cosh_pos σ
  apply (le_div_iff₀ hc).mp
  apply csSup_le ⟨_, cosh_mem_entireValues hτ⟩
  intro v hv
  exact (le_div_iff₀ hc).2 (le_csSup hb (mul_cosh_mem_entireValues hσ hv))

/-- The real and imaginary evaluations of the elementary perturbation are
computed from its entire continuation, including both removable poles. -/
private def csinc := dslope Complex.sin 0

private theorem csinc_holo : Differentiable ℂ csinc :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope (s := univ) (c := 0) Filter.univ_mem).2
    Complex.differentiable_sin.differentiableOn)

private theorem csinc_ne {z : ℂ} (hz : z ≠ 0) : csinc z = Complex.sin z / z := by
  rw [csinc, dslope_of_ne _ hz, slope_def_field]
  simp

private theorem csinc_even : Function.Even csinc := by
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · simp [csinc_ne hz, csinc_ne (neg_ne_zero.mpr hz)]

private theorem csinc_conj (z : ℂ) : csinc (conj z) = conj (csinc z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [csinc, dslope_same, Complex.deriv_sin]
  · have hcz : conj z ≠ 0 := by simpa using hz
    rw [csinc_ne hcz, csinc_ne hz, Complex.sin_conj, map_div₀]

private theorem csinc_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖csinc z‖ ≤ C * Real.exp |z.im| := by
  obtain ⟨w, _, hw⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ csinc_holo.continuous.norm.continuousOn
  refine ⟨max 1 ‖csinc w‖, (by positivity), fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ 1
  · have hz' : z ∈ Metric.closedBall (0 : ℂ) 1 := by simpa using hz
    have h0 : ‖csinc z‖ ≤ ‖csinc w‖ := hw hz'
    have h := h0.trans (le_max_right 1 _)
    exact h.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (abs_nonneg _)))
  · have hz' : z ≠ 0 := fun h => hz (by simp [h])
    rw [csinc_ne hz', norm_div]
    calc
      _ ≤ ‖Complex.sin z‖ := div_le_self (norm_nonneg _) (le_of_not_ge hz)
      _ ≤ _ := (trig_norm z).2.trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))

/-- An entire form of `z sin(τz)/(z²-(π/τ)²)`. -/
def perturbation (τ : ℝ) (z : ℂ) : ℂ :=
  -(τ : ℂ)/2 * (csinc (τ*z-Real.pi) + csinc (τ*z+Real.pi))

theorem perturbation_ofType {τ : ℝ} (hτ : 0 ≤ τ) : OfType τ (perturbation τ) where
  holomorphic := by
    apply Differentiable.const_mul
    exact (csinc_holo.comp ((differentiable_id.const_mul (τ : ℂ)).sub_const _)).add
      (csinc_holo.comp ((differentiable_id.const_mul (τ : ℂ)).add_const _))
  even z := by
    simp only [perturbation, mul_neg]
    rw [show -(↑τ * z) - ↑π = -(↑τ * z + ↑π) by ring,
      show -(↑τ * z) + ↑π = -(↑τ * z - ↑π) by ring, csinc_even, csinc_even, add_comm]
  conjugate z := by
    simp only [perturbation, map_mul, map_div₀, map_neg, map_ofNat, map_add, map_sub,
      Complex.conj_ofReal, ← csinc_conj]
  growth := by
    obtain ⟨C,hC,h⟩ := csinc_growth
    refine ⟨‖-(τ : ℂ)/2‖*(C+C), by positivity, fun z => ?_⟩
    rw [perturbation, norm_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_add_le _ _).trans
    rw [add_mul]
    apply add_le_add
    · simpa [Complex.im_ofReal_mul, abs_mul, abs_of_nonneg hτ] using h (↑τ*z-↑π)
    · simpa [Complex.im_ofReal_mul, abs_mul, abs_of_nonneg hτ] using h (↑τ*z+↑π)

theorem perturbation_eq {τ : ℝ} (hτ : 0 < τ) {z : ℂ}
    (hz : z^2 ≠ (((π/τ)^2 : ℝ) : ℂ)) :
    perturbation τ z = z*Complex.sin (τ*z)/(z^2-(((π/τ)^2 : ℝ) : ℂ)) := by
  have ht : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  push_cast at hz ⊢
  have h₁ : (τ : ℂ)*z-π ≠ 0 := by
    intro he
    apply hz
    have : z = (π : ℂ)/τ := (eq_div_iff ht).2 (by linear_combination he)
    rw [this]
  have h₂ : (τ : ℂ)*z+π ≠ 0 := by
    intro he
    apply hz
    have : z = -((π : ℂ)/τ) := by apply (eq_neg_iff_add_eq_zero).2; field_simp; linear_combination he
    rw [this, neg_sq]
  rw [perturbation, csinc_ne h₁, csinc_ne h₂, Complex.sin_sub_pi, Complex.sin_add_pi]
  apply (eq_div_iff (sub_ne_zero.mpr hz)).2
  field_simp [h₁, h₂, ht]
  ring

theorem perturbation_at_I {τ : ℝ} (hτ : 0 < τ) :
    perturbation τ I = ((Real.sinh τ / (1+(π/τ)^2) : ℝ) : ℂ) := by
  have hz : I^2 ≠ (((π/τ)^2 : ℝ) : ℂ) := by
    rw [Complex.I_sq]
    intro h
    have h' := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.one_re, Complex.ofReal_re] at h'
    nlinarith [sq_nonneg (π/τ)]
  rw [perturbation_eq hτ hz, Complex.sin_mul_I, Complex.I_sq, ← Complex.ofReal_sinh]
  rw [show I * (↑(Real.sinh τ)*I) = -(↑(Real.sinh τ) : ℂ) by linear_combination (↑(Real.sinh τ) : ℂ)*Complex.I_mul_I]
  rw [show -1 - (((π/τ)^2 : ℝ) : ℂ) = -(1+(((π/τ)^2 : ℝ) : ℂ)) by ring,
    neg_div_neg_eq, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one]

end

end ApproxDegOr.Scaling
