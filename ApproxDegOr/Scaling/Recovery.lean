import ApproxDegOr.Scaling.ChebyshevStrip
import ApproxDegOr.Scaling.CompactLimit

/-! Approximation from below the critical type by real polynomials on the
finite grid, including simultaneous control of the exterior evaluation. -/

namespace ApproxDegOr.Scaling
open Complex Real Filter Set Polynomial Topology FourierStrip
noncomputable section

private def sinLift (F : ℂ → ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  F ((R:ℂ)*Complex.sin (z/2))

private theorem sinLift_periodic {τ : ℝ} {F : ℂ → ℂ} (hf : OfType τ F) (R : ℝ) :
    Function.Periodic (sinLift F R) ((2*π : ℝ):ℂ) := by
  intro z
  simp only [sinLift,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [show (z+2*(π:ℂ))/2 = z/2+π by ring, Complex.sin_antiperiodic,mul_neg,hf.even]

private theorem sinLift_even {τ : ℝ} {F : ℂ → ℂ} (hf : OfType τ F) (R : ℝ) :
    Function.Even (sinLift F R) := fun z => by
    simpa only [sinLift,neg_div,Complex.sin_neg,mul_neg] using hf.even ((R:ℂ)*Complex.sin (z/2))

private theorem sinLift_diff {τ : ℝ} {F : ℂ → ℂ} (hf : OfType τ F) (R : ℝ) :
    Differentiable ℂ (sinLift F R) :=
  hf.holomorphic.comp (((differentiable_id.div_const (2:ℂ)).csin).const_mul _)

private theorem sinLift_bound {σ C : ℝ} {F : ℂ → ℂ} (hσ : 0 ≤ σ) (hC : 0 ≤ C)
    (hg : ∀ z : ℂ, ‖F z‖ ≤ C*Real.exp (σ * |z.im|)) {R s : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s)
    (x y : ℝ) (hy : y ∈ ({-s,s} : Set ℝ)) :
    ‖sinLift F R ((x:ℂ)+y*I)‖ ≤ C*Real.exp (σ*R*Real.sinh (s/2)) := by
  have hz : ((x:ℂ)+y*I)/2 = ((x/2:ℝ):ℂ)+((y/2:ℝ):ℂ)*I := by push_cast; ring
  have him : (Complex.sin (((x:ℂ)+y*I)/2)).im = Real.cos (x/2)*Real.sinh (y/2) := by
    rw [hz,Complex.sin_add,Complex.cos_mul_I,Complex.sin_mul_I,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,mul_one,
      Complex.mul_I_re,zero_mul,mul_zero,zero_add,add_zero]
  have hy' : |Real.sinh (y/2)| = Real.sinh (s/2) := by
    rcases (show y = -s ∨ y = s by simpa only [mem_insert_iff,mem_singleton_iff] using hy) with h | h
    · rw [h,neg_div,Real.sinh_neg,abs_neg,abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
    · rw [h,abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
  apply (hg _).trans
  rw [Complex.im_ofReal_mul,abs_mul,abs_of_nonneg hR,him,abs_mul,hy']
  apply mul_le_mul_of_nonneg_left _ hC
  rw [Real.exp_le_exp,mul_assoc]
  gcongr
  exact mul_le_of_le_one_left (Real.sinh_nonneg_iff.mpr (by positivity)) (Real.abs_cos_le_one _)

private theorem strip_parameters {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hgap : σ < 2*γ) :
    ∃ s a : ℝ, 0 < a ∧ a < s ∧ σ*Real.sinh (s/2) < γ*a := by
  have hlim : Tendsto (fun x : ℝ => x⁻¹*Real.sinh x) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (Real.hasDerivAt_sinh (0:ℝ)).tendsto_slope_zero
  have hl : Tendsto (fun x : ℝ => σ*(x⁻¹*Real.sinh x)) (𝓝[>] 0) (𝓝 σ) := by
    simpa using (hlim.const_mul σ).mono_left (nhdsWithin_mono 0 (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ h => ne_of_gt h))
  have hall : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), x ∈ Ioi (0:ℝ) ∧ σ*(x⁻¹*Real.sinh x) < 2*γ :=
    Filter.Eventually.and self_mem_nhdsWithin (hl.eventually_lt_const hgap)
  obtain ⟨x,hx,hb⟩ := hall.exists
  change 0 < x at hx
  have h : σ*Real.sinh x < γ*(2*x) := by
    rw [show σ*(x⁻¹*Real.sinh x) = (σ*Real.sinh x)/x by ring,div_lt_iff₀ hx] at hb
    linarith
  obtain ⟨a,ha,has⟩ := exists_between ((div_lt_iff₀ hγ).2 (h.trans_eq (mul_comm _ _)))
  refine ⟨2*x,a,lt_of_le_of_lt (div_nonneg (mul_nonneg hσ.le (Real.sinh_nonneg_iff.2 hx.le)) hγ.le) ha,has,?_⟩
  rw [show 2*x/2 = x by ring]
  linarith [(div_lt_iff₀ hγ).mp ha]

private def tailBound (C σ s a R : ℝ) (d : ℕ) : ℝ :=
  (2*(C*Real.exp (σ*R*Real.sinh (s/2)))/(1-Real.exp (-a))) * Real.exp (-(d:ℝ)*a)

private def recovered (F : ℂ → ℂ) (N d : ℕ) : ℝ[X] :=
  (cosinePoly (sinLift F (radius N)) d).comp (affScale (N+1))

private theorem recovered_degree (F : ℂ → ℂ) (N d : ℕ) : (recovered F N d).natDegree ≤ d := by
  apply (natDegree_comp_le ..).trans
  simpa using Nat.mul_le_mul (cosinePoly_degree _ d) (natDegree_affScale_le (N+1))

private theorem recovered_sample {σ C s a : ℝ} {F : ℂ → ℂ} (hF : OfType σ F) (hsamp : sampled F)
    (hσ : 0 ≤ σ) (hC : 0 ≤ C) (hG : ∀ z : ℂ, ‖F z‖ ≤ C*Real.exp (σ*|z.im|))
    (ha : 0 < a) (has : a < s) {N : ℕ} (hN : 0 < N) (d k : ℕ) (hk : k ≤ N) :
    |(recovered F N d).eval (k:ℝ)| ≤ 1+tailBound C σ s a (radius N) d := by
  let j := N-k
  have hj : j ≤ N := Nat.sub_le ..
  let R := radius N
  have hr : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hr2 : R^2 = (N:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hh : √(j:ℝ)/R ≤ 1 := (div_le_one hr).2 (Real.sqrt_le_sqrt (by exact_mod_cast hj))
  have hv := Real.sin_arcsin (by linarith [show 0 ≤ √(j:ℝ)/R by positivity]) hh
  let t := Real.arcsin (√(j:ℝ)/R)
  have hcos : Complex.cos ((2*t : ℝ):ℂ) = ((affScale (N+1)).eval (k:ℝ) : ℝ) := by
    rw [← Complex.ofReal_cos]
    apply congrArg Complex.ofReal
    rw [Real.cos_two_mul_eq_one_sub,hv,affScale_eval,div_pow,hr2,Real.sq_sqrt (Nat.cast_nonneg _)]
    dsimp only [j]
    push_cast [Nat.cast_sub hk]
    field_simp [show (N:ℝ) ≠ 0 by positivity]
    <;> ring
  have heval : sinLift F R ((2*t : ℝ):ℂ) = F (Real.sqrt j) := by
    unfold sinLift
    rw [show ((2*t:ℝ):ℂ)/2 = (t:ℂ) by push_cast; ring, ← Complex.ofReal_sin,
      ← Complex.ofReal_mul,show Real.sin t = _ from hv,show R*(√(j:ℝ)/R) = √(j:ℝ) by field_simp]
  have he := cosinePoly_error (sinLift_periodic hF R) (sinLift_diff hF R) (sinLift_even hF R)
    ha (mul_nonneg hC (Real.exp_pos _).le) (sinLift_bound hσ hC hG hr.le (ha.trans has).le) d
    (z := ((2*t:ℝ):ℂ)) (by simp; linarith) hcos
  rw [heval] at he
  rw [recovered,eval_comp]
  change |(cosinePoly (sinLift F R) d).eval _ - (F (Real.sqrt j)).re| ≤ tailBound C σ s a R d at he
  have hh := (abs_sub_abs_le_abs_sub _ _).trans he
  change |(cosinePoly (sinLift F R) d).eval _| ≤ 1+tailBound C σ s a R d
  linarith [(Complex.abs_re_le_norm (F (Real.sqrt j))).trans (hsamp j)]

private theorem recovered_exterior {σ C s a : ℝ} {F : ℂ → ℂ} (hF : OfType σ F)
    (hσ : 0 ≤ σ) (hC : 0 ≤ C) (hG : ∀ z : ℂ, ‖F z‖ ≤ C*Real.exp (σ*|z.im|))
    (ha : 0 < a) (has : a < s) {N : ℕ} (hN : 0 < N) (d : ℕ)
    (hy : 2*Real.arsinh (1/radius N) ≤ s-a) :
    |(recovered F N d).eval ((N:ℝ)+1) - (F I).re| ≤ tailBound C σ s a (radius N) d := by
  let R := radius N
  let t := Real.arsinh (1/R)
  have hr : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hr2 : R^2 = (N:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have ht : 0 ≤ t := Real.arsinh_nonneg_iff.2 (by positivity)
  let z : ℂ := ((2*t:ℝ):ℂ)*I
  have hcos : Complex.cos z = (((affScale (N+1)).eval ((N:ℝ)+1) : ℝ):ℂ) := by
    dsimp only [z]
    rw [Complex.cos_mul_I, ← Complex.ofReal_cosh]
    apply congrArg Complex.ofReal
    rw [Real.cosh_two_mul,Real.cosh_sq,show Real.sinh t = 1/R from Real.sinh_arsinh _,div_pow,hr2,affScale_eval]
    push_cast
    field_simp [show (N:ℝ) ≠ 0 by positivity]
    <;> ring
  have hev : sinLift F R z = F I := by
    have hhalf : z/2 = (t:ℂ)*I := by dsimp [z]; push_cast; ring
    rw [sinLift,hhalf,Complex.sin_mul_I,← Complex.ofReal_sinh,show Real.sinh t = 1/R from Real.sinh_arsinh _,
      ← mul_assoc,← Complex.ofReal_mul,show R*(1/R) = 1 by field_simp,Complex.ofReal_one,one_mul]
  have ht2 : 0 ≤ 2*t := by positivity
  have him : |z.im| ≤ s-a := by simpa only [z,Complex.mul_I_im,Complex.ofReal_re,abs_of_nonneg ht2] using hy
  simpa only [recovered,eval_comp,hev,tailBound,R] using cosinePoly_error (sinLift_periodic hF R)
    (sinLift_diff hF R) (sinLift_even hF R) ha (mul_nonneg hC (Real.exp_pos _).le)
    (sinLift_bound hσ hC hG hr.le (ha.trans has).le) d him hcos

/-- Values attained at strictly smaller positive types are asymptotic lower
bounds on the finite exterior optima. -/
theorem CriticalSequence.eventually_exterior_gt {n d : ℕ → ℕ} {γ σ v b : ℝ}
    (h : CriticalSequence n d γ) (hσ : 0 < σ) (hgap : σ < 2*γ)
    (hv : v ∈ entireValues σ) (hb : b < v) :
    ∀ᶠ i in atTop, b < exteriorMax (n i) (d i) := by
  obtain ⟨F,hF,hsamp,hFI⟩ := hv
  obtain ⟨C,hC,hG⟩ := hF.growth
  obtain ⟨s,a,ha,has,hsa⟩ := strip_parameters hσ h.positive hgap
  let N := fun i => n i-1
  let R := fun i => radius (N i)
  let T := fun i => tailBound C σ s a (R i) (d i)
  have hR : Tendsto R atTop atTop := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp h.width_top)
  have hcoef := (tendsto_const_nhds (x := σ*Real.sinh (s/2))).sub (h.degree_radius.mul_const a)
  have hprod := hR.atTop_mul_neg (sub_neg.mpr hsa) hcoef
  have hexp := Real.tendsto_exp_atBot.comp hprod
  have hT : Tendsto T atTop (𝓝 0) := by
    have hh := hexp.const_mul (2*C/(1-Real.exp (-a)))
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [hR.eventually_gt_atTop 0] with i hi
    change 2*C/(1-Real.exp (-a))*Real.exp (R i*(σ*Real.sinh (s/2) - (d i:ℝ)/R i*a)) = _
    rw [show R i*(σ*Real.sinh (s/2) - (d i:ℝ)/R i*a) =
      σ*R i*Real.sinh (s/2)+ -(d i:ℝ)*a by field_simp; ring, Real.exp_add]
    dsimp only [T,tailBound]
    ring
  have hz : Tendsto (fun i => 2*Real.arsinh (1/R i)) atTop (𝓝 0) := by
    have hzero := (Real.continuous_arsinh.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hR)).const_mul 2
    simpa only [one_div,Function.comp_def,Real.arsinh_zero,mul_zero] using! hzero
  have hobj : Tendsto (fun i => (v-T i)/(1+T i)) atTop (𝓝 v) := by
    simpa only [Pi.div_apply,sub_zero,add_zero,div_one] using! (tendsto_const_nhds.sub hT).div (tendsto_const_nhds.add hT) (by norm_num : (1:ℝ)+0 ≠ 0)
  filter_upwards [hobj.eventually_const_lt hb, h.degrees_lt, h.width_top.eventually_gt_atTop 0,
    hz.eventually_lt_const (sub_pos.mpr has)] with i hi hdn hN hy
  change 0 < N i at hN
  have hn : 1 ≤ n i := by omega
  have hid : (N i:ℝ)+1 = n i := by dsimp [N]; rw [Nat.cast_sub hn]; push_cast; ring
  let q := recovered F (N i) (d i)
  have herr := recovered_exterior hF hσ.le hC hG ha has hN (d i) hy.le
  rw [hFI,Complex.ofReal_re,hid] at herr
  change |q.eval (n i:ℝ)-v| ≤ T i at herr
  have hT0 : 0 ≤ T i := (abs_nonneg _).trans herr
  have hp : 0 < 1+T i := by linarith
  let p := Polynomial.C (1/(1+T i)) * q
  have he (x : ℝ) : p.eval x = q.eval x / (1+T i) := by simp [p,div_eq_inv_mul]
  apply hi.trans_le
  apply le_trans _ ((exteriorMax_attained hdn).2 (show p.eval (n i:ℝ) ∈ exteriorValues (n i) (d i) from
    ⟨p,(natDegree_C_mul_le ..).trans (recovered_degree ..),fun k hk => ?_,rfl⟩))
  · rw [he,div_le_div_iff_of_pos_right hp]
    linarith [(abs_le.mp herr).1]
  · rw [he,abs_div,abs_of_pos hp,div_le_one hp]
    apply recovered_sample hF hsamp hσ.le hC hG ha has hN
    dsimp [N]
    omega

end
end ApproxDegOr.Scaling
