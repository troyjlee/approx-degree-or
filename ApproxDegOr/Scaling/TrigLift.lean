import ApproxDegOr.Scaling.SamplingNorm
import ApproxDegOr.Scaling.CriticalGrid
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! The even trigonometric lift of a finite grid polynomial and its moving
sampling coordinates. -/

namespace ApproxDegOr.Scaling

open Polynomial Complex Real Filter Topology Set Finset
open scoped ComplexConjugate

noncomputable section

def radius (N : ℕ) : ℝ := √(N : ℝ)

def liftArgument (N : ℕ) (z : ℂ) : ℂ := (N:ℂ)/2*(1+typeCos (2/radius N) z)

def gridLift (p : ℝ[X]) (N : ℕ) (z : ℂ) : ℂ :=
  (p.map Complex.ofRealHom).eval (liftArgument N z)

theorem gridLift_real (p : ℝ[X]) (N : ℕ) (x : ℝ) :
    gridLift p N x = ((p.eval ((N:ℝ)/2*(1+Real.cos ((2/radius N)*x))) : ℝ) : ℂ) := by
  unfold gridLift
  change _ = Complex.ofRealHom (p.eval _)
  rw [← Polynomial.eval_map_apply (f := Complex.ofRealHom)]
  congr 1
  simp [liftArgument, typeCos, Complex.ofRealHom]

theorem gridLift_ofType {p : ℝ[X]} {d : ℕ} (hp : p.natDegree ≤ d) (N : ℕ) :
    OfType ((2/radius N)*d) (gridLift p N) := by
  let a := 2/radius N
  have ha : 0 ≤ a := by dsimp [a,radius]; positivity
  have harg (z : ℂ) : ‖liftArgument N z‖ ≤ (N:ℝ)*Real.exp (a*|z.im|) := by
    have hcos := (trig_norm ((a:ℂ)*z)).1
    rw [Complex.im_ofReal_mul, abs_mul, abs_of_nonneg ha] at hcos
    have hE : 1 ≤ Real.exp (a*|z.im|) := Real.one_le_exp (by positivity)
    have hh := norm_add_le (1:ℂ) (typeCos a z)
    rw [norm_one] at hh
    rw [liftArgument,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_two]
    change (N:ℝ)/2*‖1+typeCos a z‖ ≤ _
    calc
      _ ≤ (N:ℝ)/2*(2*Real.exp (a*|z.im|)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        change ‖Complex.cos ((a:ℂ)*z)‖ ≤ _ at hcos
        dsimp [typeCos] at hh ⊢
        linarith
      _ = _ := by ring
  have hexpand (z : ℂ) : gridLift p N z =
      ∑ j ∈ range (d+1), (p.coeff j : ℂ)*(liftArgument N z)^j := by
    rw [gridLift, Polynomial.eval_map, eval₂_eq_sum_range' _ (by omega : p.natDegree < d+1)]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (p.map Complex.ofRealHom).differentiable.comp
      (((typeCos_ofType ha).holomorphic.const_add _).const_mul _)
  · intro z
    have he := (typeCos_ofType ha).even z
    simp only [gridLift,liftArgument]
    rw [show typeCos (2/radius N) (-z) = typeCos (2/radius N) z from he]
  · intro z
    rw [hexpand,hexpand, map_sum]
    apply sum_congr rfl
    intro j _
    simp only [liftArgument, typeCos, map_mul, map_pow, map_add, map_one, map_div₀, map_natCast, map_ofNat, Complex.conj_ofReal, ← Complex.cos_conj]
  · let C := ∑ j ∈ range (d+1), |p.coeff j| *(N:ℝ)^j
    refine ⟨C, sum_nonneg (fun _ _ => by positivity), fun z => ?_⟩
    rw [hexpand]
    apply (norm_sum_le _ _).trans
    dsimp [C]
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hjd : (j:ℝ) ≤ d := by exact_mod_cast (show j ≤ d by simpa using hj)
    have hE : (Real.exp (a*|z.im|))^j ≤ Real.exp ((2/radius N*d)*|z.im|) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      change (j:ℝ)*(a*|z.im|) ≤ a*d*|z.im|
      nlinarith [mul_nonneg (mul_nonneg ha (abs_nonneg z.im)) (sub_nonneg.mpr hjd)]
    have hpow := pow_le_pow_left₀ (norm_nonneg _) (harg z) j
    rw [mul_pow] at hpow
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpow.trans (mul_le_mul_of_nonneg_left hE (by positivity))) (abs_nonneg _)

theorem gridLift_vertical {p : ℝ[X]} {N d : ℕ} {C : ℝ} (hp : p.natDegree ≤ d)
    (hb : ∀ x ∈ Icc (0:ℝ) N, |p.eval x| ≤ C) (z : ℂ) :
    ‖gridLift p N z‖ ≤ C*Real.exp ((2/radius N*d)*|z.im|) := by
  apply (gridLift_ofType hp N).vertical_bound_of_real _ z
  intro x
  rw [gridLift_real,Complex.norm_real,Real.norm_eq_abs]
  apply hb
  have hcos := Real.abs_cos_le_one ((2/radius N)*x)
  have hlow := (abs_le.mp hcos).1
  have hhi := (abs_le.mp hcos).2
  constructor
  · exact mul_nonneg (by positivity) (by linarith)
  · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sub_nonneg.mpr hhi)]

def sampleAngle (N k : ℕ) : ℝ := radius N * Real.arcsin (√(k:ℝ)/radius N)
def exteriorAngle (N : ℕ) : ℝ := radius N * Real.arsinh (1/radius N)

theorem gridLift_sample (p : ℝ[X]) {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    gridLift p N (sampleAngle N k) = ((p.eval ((N:ℝ)-k) : ℝ) : ℂ) := by
  rw [gridLift_real]
  congr 2
  have hR : 0 < radius N := Real.sqrt_pos.mpr (by positivity)
  have hle : √(k:ℝ)/radius N ≤ 1 := (div_le_one hR).2 (Real.sqrt_le_sqrt (by exact_mod_cast hk))
  have ha : (2/radius N)*sampleAngle N k = 2*Real.arcsin (√(k:ℝ)/radius N) := by
    dsimp [sampleAngle]; field_simp
  rw [ha, Real.cos_two_mul_eq_one_sub,
    Real.sin_arcsin (by linarith [show (0:ℝ) ≤ √(k:ℝ)/radius N by positivity]) hle,
    div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show radius N ^ 2 = N from Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  ring

theorem gridLift_outside (p : ℝ[X]) {N : ℕ} (hN : 0 < N) :
    gridLift p N ((exteriorAngle N : ℂ)*I) = ((p.eval ((N:ℝ)+1) : ℝ) : ℂ) := by
  unfold gridLift
  change _ = Complex.ofRealHom (p.eval _)
  rw [← Polynomial.eval_map_apply (f := Complex.ofRealHom)]
  congr 1
  have hR : 0 < radius N := Real.sqrt_pos.mpr (by positivity)
  have hs : (2/radius N)*exteriorAngle N = 2*Real.arsinh (1/radius N) := by
    dsimp [exteriorAngle]; field_simp
  rw [liftArgument,typeCos, ← mul_assoc, ← Complex.ofReal_mul, hs, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  have he : (N:ℝ)/2*(1+Real.cosh (2*Real.arsinh (1/radius N))) = N+1 := by
    rw [Real.cosh_two_mul, Real.cosh_sq, Real.sinh_arsinh]
    dsimp [radius]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    field_simp
    ring
  simpa only [Complex.ofRealHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_one, Complex.ofReal_ofNat] using congrArg Complex.ofReal he

private theorem moving_angle {f : ℝ → ℝ} (hf : HasDerivAt f 1 0) (hf0 : f 0 = 0)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (a : ℝ) :
    Tendsto (fun i => R i * f (a/R i)) atTop (𝓝 a) := by
  have harg : Tendsto (fun i => a/R i) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero,Function.comp_apply] using! (tendsto_const_nhds (x := a)).mul (tendsto_inv_atTop_zero.comp hR)
  have hc := (continuousAt_dslope_same.2 hf.differentiableAt).tendsto.comp harg
  rw [dslope_same,hf.deriv] at hc
  have hm := hc.const_mul a
  rw [mul_one] at hm
  apply hm.congr'
  filter_upwards [hR.eventually_gt_atTop 0] with i hi
  have he := sub_smul_dslope f 0 (a/R i)
  rw [sub_zero, hf0, sub_zero, smul_eq_mul] at he
  dsimp
  rw [← he]
  field_simp

theorem sampleAngle_limit {N : ℕ → ℕ} (hn : Tendsto N atTop atTop) (k : ℕ) :
    Tendsto (fun i => sampleAngle (N i) k) atTop (𝓝 (√(k:ℝ))) := by
  apply moving_angle _ Real.arcsin_zero
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))
  simpa using Real.hasDerivAt_arcsin (x := (0:ℝ)) (by norm_num) (by norm_num)

theorem exteriorAngle_limit {N : ℕ → ℕ} (hn : Tendsto N atTop atTop) :
    Tendsto (fun i => exteriorAngle (N i)) atTop (𝓝 1) := by
  apply moving_angle _ Real.arsinh_zero
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))
  simpa using Real.hasDerivAt_arsinh 0

end

end ApproxDegOr.Scaling
