import ApproxDegOr.Scaling.Entire
import ApproxDegOr.Scaling.Profile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! An explicit admissible entire function beats the continuous Chebyshev value
at every nonintegral scale. -/

namespace ApproxDegOr.Scaling

open Real Complex
open scoped ComplexConjugate

noncomputable section

/-- The sampling coefficient of the perturbation is uniformly bounded away
from a resonant scale. -/
theorem exists_sampling_bound {lam : ℝ} (hlam : 0 ≤ lam) (hn : ∀ k : ℤ, lam ≠ k) :
    ∃ L : ℝ, 0 < L ∧ ∀ k : ℕ, |(√k) / ((k : ℝ) - lam)| ≤ L := by
  let δ := integerDistance lam
  have hd : 0 < δ := by
    rw [show δ = |lam - round lam| by exact integerDistance_eq _]
    exact abs_pos.mpr (sub_ne_zero.mpr (hn _))
  refine ⟨1 + (1+lam)/δ, by positivity, fun k => ?_⟩
  have hdist : δ ≤ |(k : ℝ)-lam| := by
    rw [abs_sub_comm]
    simpa only [δ, integerDistance_eq, Int.cast_natCast] using round_le lam (k : ℤ)
  have hk : √(k : ℝ) ≤ 1 + (k : ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg k), sq_nonneg (√(k : ℝ)-1/2)]
  have hp := hd.trans_le hdist
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ hp]
  have hratio : 1+lam ≤ ((1+lam)/δ)*|(k:ℝ)-lam| := by
    calc
      _ = ((1+lam)/δ)*δ := (div_mul_cancel₀ _ hd.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hdist (by positivity)
  linarith [le_abs_self ((k : ℝ)-lam)]

private theorem combination_ofType {τ A B : ℝ} {F G : ℂ → ℂ}
    (hF : OfType τ F) (hG : OfType τ G) :
    OfType τ (fun z => (A : ℂ)*F z + (B : ℂ)*G z) where
  holomorphic := (hF.holomorphic.const_mul _).add (hG.holomorphic.const_mul _)
  even z := by dsimp; rw [hF.even, hG.even]
  conjugate z := by simp [hF.conjugate, hG.conjugate]
  growth := by
    obtain ⟨C,hC,hf⟩ := hF.growth
    obtain ⟨D,hD,hg⟩ := hG.growth
    refine ⟨‖(A : ℂ)‖*C + ‖(B : ℂ)‖*D, by positivity, fun z => ?_⟩
    apply (norm_add_le _ _).trans
    simp only [norm_mul, add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf z) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hg z) (norm_nonneg _))

/-- The numerical lower bound in the nonintegral clause of the equality
criterion is itself attained by an explicitly constructed competitor. -/
theorem nonresonant_value_mem {τ L : ℝ} (hτ : 0 < τ) (hL : 0 < L)
    (hn : ∀ k : ℕ, (k : ℝ) ≠ (π/τ)^2)
    (hbound : ∀ k : ℕ, |√k / ((k : ℝ) - (π/τ)^2)| ≤ L) :
    √(Real.cosh τ ^ 2 + (Real.sinh τ / (1+(π/τ)^2) / L)^2) ∈ entireValues τ := by
  let c := Real.cosh τ
  let b := Real.sinh τ / (1+(π/τ)^2) / L
  let D := √(c^2+b^2)
  have hc : 0 < c := Real.cosh_pos _
  have hD : 0 < D := Real.sqrt_pos.2 (by positivity)
  have hD2 : D^2 = c^2+b^2 := Real.sq_sqrt (by positivity)
  let F := fun z : ℂ => ((c/D : ℝ) : ℂ)*typeCos τ z +
    ((b/D/L : ℝ) : ℂ)*perturbation τ z
  refine ⟨F, combination_ofType (typeCos_ofType hτ.le) (perturbation_ofType hτ.le), ?_, ?_⟩
  · intro k
    let x := √(k : ℝ)
    let u := x/((k : ℝ)-(π/τ)^2)/L
    have hx : x^2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    have hz : (x : ℂ)^2 ≠ (((π/τ)^2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, hx]
      exact_mod_cast hn k
    have hu : |u| ≤ 1 := by
      rw [show |u| = |x/((k : ℝ)-(π/τ)^2)|/L by simp [u, abs_div, abs_of_pos hL]]
      exact (div_le_one hL).2 (hbound k)
    have hval : F (x : ℂ) = (((c * Real.cos (τ*x) + b * (u * Real.sin (τ*x))) / D : ℝ) : ℂ) := by
      dsimp only [F, typeCos]
      rw [perturbation_eq hτ hz, ← Complex.ofReal_pow, hx,
        ← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      unfold u
      push_cast
      ring
    change ‖F (x : ℂ)‖ ≤ 1
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hD, div_le_one hD]
    let X := Real.cos (τ*x)
    let Y := u*Real.sin (τ*x)
    have husq : u^2 ≤ 1 := by nlinarith [sq_abs u, sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2]
    have hxy : X^2+Y^2 ≤ 1 := by
      dsimp [X,Y]
      nlinarith [Real.sin_sq_add_cos_sq (τ*x),
        mul_nonneg (sub_nonneg.mpr husq) (sq_nonneg (Real.sin (τ*x)))]
    have hsq : (c*X+b*Y)^2 ≤ D^2 := by
      rw [hD2]
      nlinarith [sq_nonneg (c*Y-b*X), mul_nonneg (add_nonneg (sq_nonneg c) (sq_nonneg b))
        (sub_nonneg.mpr hxy)]
    exact (sq_le_sq₀ (abs_nonneg _) hD.le).mp (by simpa only [sq_abs] using hsq)
  · change ((c/D : ℝ) : ℂ)*typeCos τ I + ((b/D/L : ℝ) : ℂ)*perturbation τ I = (D : ℂ)
    rw [typeCos_at_I, perturbation_at_I hτ, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, Complex.ofReal_inj]
    change c/D*c + b/D/L*(Real.sinh τ / (1+(π/τ)^2)) = D
    have hb : Real.sinh τ / (1+(π/τ)^2) = b*L := (div_mul_cancel₀ _ hL.ne').symm
    rw [hb]
    field_simp [hL.ne', hD.ne']
    nlinarith

/-- At a noninteger scale the sampled cosine is strictly suboptimal, without
any compactness or attainment hypothesis on the class of entire functions. -/
theorem exists_strict_improvement {τ : ℝ} (hτ : 0 < τ)
    (hn : ∀ k : ℤ, (π/τ)^2 ≠ k) :
    ∃ v ∈ entireValues τ, Real.cosh τ < v := by
  obtain ⟨L, hL, hbound⟩ := exists_sampling_bound (sq_nonneg (π/τ)) hn
  refine ⟨_, nonresonant_value_mem hτ hL (fun k he => hn (k : ℤ) (by exact_mod_cast he.symm)) hbound, ?_⟩
  apply (Real.lt_sqrt (Real.cosh_pos τ).le).2
  have : 0 < Real.sinh τ / (1+(π/τ)^2) / L :=
    div_pos (div_pos (Real.sinh_pos_iff.2 hτ) (by positivity)) hL
  nlinarith [sq_pos_of_pos this]

end

end ApproxDegOr.Scaling
