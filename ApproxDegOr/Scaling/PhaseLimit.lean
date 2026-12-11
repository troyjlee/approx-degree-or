import ApproxDegOr.Scaling.SupportLimit

/-! The nonnegative phase-correction formula for every separated rounded
support and its exact minimum. -/

namespace ApproxDegOr.Scaling
open Real Filter Set Topology Finset Polynomial
noncomputable section

private theorem cheb_angle {n d k : ℕ} (hn : 1 < n) (hk : k ≤ n-1) :
    (Tch n d).eval (((n-1:ℕ):ℝ)-k) =
      Real.cos ((2/radius (n-1)*d)*sampleAngle (n-1) k) := by
  let N := n-1
  have hN : 0 < N := by dsimp [N]; omega
  let R := radius N
  have hr : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hr2 : R^2 = (N:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  let θ := 2*Real.arcsin (√(k:ℝ)/R)
  have hle : √(k:ℝ)/R ≤ 1 := (div_le_one hr).2 (Real.sqrt_le_sqrt (by exact_mod_cast hk))
  have hcos : 2*((N:ℝ)-k)/((n:ℝ)-1)-1 = Real.cos θ := by
    dsimp only [θ]
    rw [Real.cos_two_mul_eq_one_sub,Real.sin_arcsin (by linarith [show 0 ≤ √(k:ℝ)/R by positivity]) hle,
      div_pow,hr2,Real.sq_sqrt (Nat.cast_nonneg _),← show (N:ℝ) = (n:ℝ)-1 by simp [N,Nat.cast_sub hn.le]]
    field_simp [show (N:ℝ) ≠ 0 by positivity]; ring
  rw [Tch_eval,hcos,Chebyshev.T_real_cos]
  congr 1
  change ((d:ℤ):ℝ)*θ = (2/R*d)*sampleAngle N k
  dsimp only [θ,sampleAngle]
  change ((d:ℤ):ℝ)*_ = (2/R*d)*(R*_)
  push_cast
  field_simp
  ring

theorem phaseLoss_bounds (τ : ℝ) (r : ℕ → ℕ) (j : ℕ) : 0 ≤ phaseLoss τ r j ∧ phaseLoss τ r j ≤ 2 := by
  have h : |(-1:ℝ)^j*Real.cos (τ*√(r j:ℝ))| ≤ 1 := by
    rw [abs_mul,abs_neg_one_pow,one_mul]; exact Real.abs_cos_le_one _
  dsimp [phaseLoss]
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

/-- For each rounding the total weight minus the Chebyshev benchmark equals
the sum of the nonnegative phase losses against these same weights. -/
theorem separated_phase_identity {γ : ℝ} (hγ : 0 < γ) (hs : 1 < (π/(2*γ))^2)
    {r : ℕ → ℕ} (hr : QuadraticRounding ((π/(2*γ))^2) r) :
    (∑' j, phaseLoss (2*γ) r j * infiniteWeight r j) = (∑' j, infiniteWeight r j) - Real.cosh (2*γ) := by
  let d := fun n : ℕ => ⌊γ*√(n:ℝ)⌋₊
  have h : CriticalSequence id d γ := floor_critical hγ
  obtain ⟨t,ht,hst⟩ := h.matching_supports hs hr
  let q := fun n => reflectPolynomial (n-1) (Tch n (d n))
  let g := fun n j => 1-(-1:ℝ)^j*(q n).eval (t n j:ℝ)
  have heval (n j : ℕ) (hn : 1 < n) (hk : t n j ≤ n-1) :
      (q n).eval (t n j:ℝ) = Real.cos ((2/radius (n-1)*d n)*sampleAngle (n-1) (t n j)) := by
    rw [show (q n).eval _ = _ from reflect_eval ..,cheb_angle hn hk]
  have ha := h.degree_radius.const_mul 2
  have hfreq : Tendsto (fun n : ℕ => 2/radius (n-1)*d n) atTop (𝓝 (2*γ)) := by
    apply ha.congr; intro n; dsimp; ring
  have hcoord (j : ℕ) : Tendsto (fun n => g n j) atTop (𝓝 (phaseLoss (2*γ) r j)) := by
    have hangle := sampleAngle_limit h.width_top (r j)
    have htend := Real.continuous_cos.continuousAt.tendsto.comp (hfreq.mul hangle)
    apply (tendsto_const_nhds.sub (htend.const_mul ((-1:ℝ)^j))).congr'
    filter_upwards [ht,hst j,h.degrees.eventually_ge_atTop j,eventually_gt_atTop (1:ℕ)] with n hi hst' hd hn
    have hk := roundedRow_lt_size hi hd
    dsimp only [g]
    rw [heval n j hn (by change t n j < n at hk; omega),hst']
    rfl
  have hbound : ∀ᶠ n in atTop, ∀ j ≤ d n, |g n j| ≤ 2 := by
    filter_upwards [ht,eventually_gt_atTop (1:ℕ)] with n hi hn
    intro j hj
    have hk := roundedRow_lt_size hi hj
    dsimp only [g]
    rw [heval n j hn (by change t n j < n at hk; omega)]
    apply (abs_sub ..).trans
    rw [abs_one,abs_mul,abs_neg_one_pow,one_mul]
    linarith [Real.abs_cos_le_one ((2/radius (n-1)*d n)*sampleAngle (n-1) (t n j))]
  have hph := h.rounded_factor_sum ht hst (by norm_num : (0:ℝ) ≤ 2) hcoord hbound
  have htot := (h.rounded_weight_sum ht hst).sub h.benchmark
  refine tendsto_nhds_unique hph (htot.congr' ?_)
  filter_upwards [ht,eventually_gt_atTop (1:ℕ)] with n hi hn
  change (∑ j ∈ range (d n+1), partialWeight (fun k => (t n k:ℝ)) (d n) j) - (Tch n (d n)).eval (n:ℝ) = _
  have hadj (k : ℕ) (hk : k < d n) : (t n k:ℝ) < t n (k+1) := by exact_mod_cast hi.2.2.1 k hk
  have hint := left_interpolation hadj (fun k _ => Nat.cast_nonneg _) ((reflect_degree (n-1) _).trans (natDegree_Tch_le n (d n)))
  have hout : (q n).eval (-1) = (Tch n (d n)).eval (n:ℝ) := by simp [q,reflect_eval,Nat.cast_sub hn.le]
  rw [← hout,show (q n).eval (-1) = _ from hint,← sum_sub_distrib]
  apply sum_congr rfl; intro j _
  dsimp [g,q]
  ring

theorem separated_phase_minimum {γ : ℝ} (hγ : 0 < γ) (hs : 1 < (π/(2*γ))^2) :
    IsLeast {v : ℝ | ∃ r : ℕ → ℕ, QuadraticRounding ((π/(2*γ))^2) r ∧
      (∑' j, phaseLoss (2*γ) r j * infiniteWeight r j) = v} (entireMax (2*γ)-Real.cosh (2*γ)) := by
  have hmin := separated_weight_minimum hγ hs
  obtain ⟨r,hr,he⟩ := hmin.1
  refine ⟨⟨r,hr,by rw [separated_phase_identity hγ hs hr,he]⟩,?_⟩
  rintro v ⟨z,hz,rfl⟩
  rw [separated_phase_identity hγ hs hz]
  exact sub_le_sub_right (hmin.2 ⟨z,hz,rfl⟩) _

end
end ApproxDegOr.Scaling
