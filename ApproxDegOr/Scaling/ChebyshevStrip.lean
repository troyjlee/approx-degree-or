import ApproxDegOr.Scaling.FourierStrip
import ApproxDegOr.Scaling.Entire
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-! Geometric tail bounds for truncating the cosine series of an even entire
periodic function, including evaluation beyond the real interval. -/

namespace ApproxDegOr.Scaling.FourierStrip
open Complex Real Polynomial Polynomial.Chebyshev Finset Filter Set
noncomputable section

private def pairCoeff (g : ℂ → ℂ) (n : ℕ) : ℂ := lineCoeff g 0 n + lineCoeff g 0 (-n)

private theorem wave_even_sum (n : ℤ) (z : ℂ) :
    (wave n z + wave n (-z))/2 = Complex.cos ((n:ℂ)*z) := by
  simp only [wave,Complex.cos]
  congr 2 <;> congr 1 <;> ring

private theorem cosine_sum {g : ℂ → ℂ} (hp : Function.Periodic g ((2*π : ℝ) : ℂ))
    (hd : Differentiable ℂ g) (he : Function.Even g) {s M : ℝ}
    (hb : ∀ x : ℝ, ∀ y ∈ ({-s,s} : Set ℝ), ‖g ((x:ℂ)+y*I)‖ ≤ M)
    (z : ℂ) (hz : |z.im| < s) :
    HasSum (fun n : ℕ => pairCoeff g n * Complex.cos ((n:ℂ)*z)) (g z + lineCoeff g 0 0) := by
  have ha := fourier_sum hp hd hb z hz
  have hbb := fourier_sum hp hd hb (-z) (by simpa using hz)
  have hmean := (ha.add hbb).mul_right (1/2 : ℂ)
  have hmean' : HasSum (fun n : ℤ => lineCoeff g 0 n * Complex.cos ((n:ℂ)*z)) (g z) := by
    rw [he z, show (g z + g z)*(1/2:ℂ) = g z by ring] at hmean
    apply hmean.congr_fun
    intro n
    rw [← wave_even_sum]
    ring
  simpa [pairCoeff,add_mul] using hmean'.nat_add_neg

/-- A real polynomial of degree at most the truncation index. -/
def cosinePoly (g : ℂ → ℂ) (d : ℕ) : ℝ[X] :=
  (∑ n ∈ range (d+1), C (pairCoeff g n).re * T ℝ n) - C (lineCoeff g 0 0).re

theorem cosinePoly_degree (g : ℂ → ℂ) (d : ℕ) : (cosinePoly g d).natDegree ≤ d := by
  apply (natDegree_sub_le ..).trans
  apply max_le _ (by simp)
  apply natDegree_sum_le_of_forall_le
  intro n hn
  apply (natDegree_C_mul_le ..).trans
  simpa [natDegree_T] using (show n ≤ d by simpa using hn)

private theorem cosinePoly_eval {z : ℂ} {x : ℝ} (hx : Complex.cos z = (x:ℂ)) (g : ℂ → ℂ) (d : ℕ) :
    (cosinePoly g d).eval x =
      (∑ n ∈ range (d+1), pairCoeff g n * Complex.cos ((n:ℂ)*z)).re - (lineCoeff g 0 0).re := by
  have hT (n : ℕ) : (( (T ℝ n).eval x : ℝ) : ℂ) = Complex.cos ((n:ℂ)*z) := by
    change Complex.ofRealHom ((T ℝ n).eval x) = _
    rw [← eval_map_apply, map_T]
    change (T ℂ n).eval (x:ℂ) = _
    rw [← hx,T_complex_cos]; simp
  simp only [cosinePoly,eval_sub, eval_finsetSum,eval_mul,eval_C,Complex.re_sum]
  congr 1
  apply sum_congr rfl
  intro n _
  rw [← hT, Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

/-- A strip bound gives a single geometric error valid for real arguments and
for exterior arguments whose cosine is real. -/
theorem cosinePoly_error {g : ℂ → ℂ} (hp : Function.Periodic g ((2*π : ℝ) : ℂ))
    (hd : Differentiable ℂ g) (he : Function.Even g) {s a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hb : ∀ x : ℝ, ∀ y ∈ ({-s,s} : Set ℝ), ‖g ((x:ℂ)+y*I)‖ ≤ M)
    (d : ℕ) {z : ℂ} {x : ℝ} (hy : |z.im| ≤ s-a) (hx : Complex.cos z = (x:ℂ)) :
    |(cosinePoly g d).eval x - (g z).re| ≤
      (2*M/(1-Real.exp (-a))) * Real.exp (-(d:ℝ)*a) := by
  let term := fun n : ℕ => pairCoeff g n * Complex.cos ((n:ℂ)*z)
  let r := Real.exp (-a)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hterm (n : ℕ) : ‖term n‖ ≤ 2*M*r^n := by
    have hpair : ‖pairCoeff g n‖ ≤ 2*(M*Real.exp (-(n:ℝ)*s)) := by
      apply (norm_add_le ..).trans
      have h₁ := coeff_bound hp hd hb (n:ℤ)
      have h₂ := coeff_bound hp hd hb (-(n:ℤ))
      simp only [Int.cast_natCast,Int.cast_neg,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h₁ h₂
      linarith
    have hcos := (trig_norm ((n:ℂ)*z)).1
    have him : ((n:ℂ)*z).im = (n:ℝ)*z.im := by simp [Complex.mul_im]
    rw [him,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at hcos
    dsimp only [term]
    rw [norm_mul]
    apply (mul_le_mul hpair hcos (norm_nonneg _) (by positivity)).trans
    rw [show 2*(M*Real.exp (-(n:ℝ)*s))*Real.exp (n*|z.im|) =
      2*M*Real.exp (-(n:ℝ)*s+n*|z.im|) by rw [Real.exp_add]; ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show r^n = Real.exp ((n:ℝ)*(-a)) from (Real.exp_nat_mul ..).symm, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) n)]
  have hsum := cosine_sum hp hd he hb z (by linarith)
  have hsplit := hsum.summable.sum_add_tsum_nat_add (d+1)
  rw [hsum.tsum_eq] at hsplit
  change (∑ n ∈ range (d+1), term n) + ∑' n, term (n+(d+1)) = _ at hsplit
  have hge := (summable_geometric_of_lt_one hr.le hr1).mul_left (2*M*r^(d+1))
  have htail (n : ℕ) : ‖term (n+(d+1))‖ ≤ (2*M*r^(d+1))*r^n := by
    apply (hterm _).trans_eq
    rw [pow_add]; ring
  have hbt := (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hge htail).norm).trans
    (((Summable.of_norm_bounded hge htail).norm).tsum_le_tsum htail hge)
  rw [tsum_mul_left,tsum_geometric_of_lt_one hr.le hr1] at hbt
  have hreal := congrArg Complex.re hsplit
  simp only [Complex.add_re] at hreal
  rw [cosinePoly_eval hx]
  change |(∑ n ∈ range (d+1), term n).re - _ - _| ≤ _
  rw [show (∑ n ∈ range (d+1), term n).re - (lineCoeff g 0 0).re - (g z).re =
    -(∑' n, term (n+(d+1))).re by linarith, abs_neg]
  apply ((Complex.abs_re_le_norm _).trans hbt).trans
  rw [show Real.exp (-(d:ℝ)*a) = r^d by dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring,
    pow_succ,div_eq_mul_inv]
  have hnon : 0 ≤ 2*M*r^d*(1-r)⁻¹ := by positivity
  change _ ≤ 2*M*(1-r)⁻¹*r^d
  nlinarith [mul_le_mul_of_nonneg_left hr1.le hnon]

end
end ApproxDegOr.Scaling.FourierStrip
