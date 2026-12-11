import ApproxDegOr.Scaling.CriticalLimit

/-! The inverse of the critical error and the least degree achieving a fixed
sign-valued error in the paper's univariate OR characterization. -/

namespace ApproxDegOr.Scaling
open Real Filter Set Topology
noncomputable section

/-- Least degree achieving the prescribed error on the sign-valued OR grid. -/
def signApproxDegree (n : ℕ) (ε : ℝ) : ℕ := sInf {d : ℕ | ε ∈ errorBounds n d}

private theorem low_scale {ε : ℝ} (he : ε < 1) : ∃ x > 0, ε < criticalError x := by
  let g := fun k : ℕ => π/(2*√((k:ℝ)+1))
  have hg (k : ℕ) : 0 < g k := by dsimp [g]; positivity
  have hres (k : ℕ) : criticalError (g k) = 1/Real.cosh (g k)^2 := by
    apply (criticalError_eq_chebyshev_iff (hg k)).2
    refine ⟨k+1,by omega,?_⟩
    dsimp [g]
    rw [show π/(2*(π/(2*√((k:ℝ)+1)))) = √((k:ℝ)+1) by field_simp [Real.pi_ne_zero]]
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hn : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hR := Real.tendsto_sqrt_atTop.comp hn
  have hlim : Tendsto g atTop (𝓝 0) := by
    simpa only [g,div_mul_eq_div_div,div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_left_comm,mul_comm,mul_zero,zero_mul,Function.comp_def] using!
      (tendsto_inv_atTop_zero.comp hR).const_mul (π/2)
  have hc := Real.continuous_cosh.continuousAt.tendsto.comp hlim
  have heval : Tendsto (fun k => criticalError (g k)) atTop (𝓝 1) := by
    simp_rw [hres]
    simpa only [Pi.div_apply,Real.cosh_zero,one_pow,div_one] using! (tendsto_const_nhds (x := (1:ℝ))).div (hc.pow 2)
      (by norm_num : Real.cosh 0 ^ 2 ≠ 0)
  obtain ⟨k,hk⟩ := (heval.eventually_const_lt he).exists
  exact ⟨g k,hg k,hk⟩

private theorem high_scale {ε : ℝ} (he : 0 < ε) (x : ℝ) :
    ∃ y > x, 0 < y ∧ criticalError y < ε := by
  let y := max x (2/ε) + 2
  have hy : 0 < y := by dsimp [y]; linarith [le_max_right x (2/ε),div_pos (by norm_num : (0:ℝ)<2) he]
  refine ⟨y,by dsimp [y]; linarith [le_max_left x (2/ε)],hy,(criticalError_le_chebyshev hy).trans_lt ?_⟩
  have hcos : 1/ε < Real.cosh y := by
    rw [Real.cosh_eq]
    have := Real.add_one_le_exp y
    have := Real.exp_pos (-y)
    dsimp [y] at *
    linarith [le_max_right x (2/ε),show 2/ε = 2*(1/ε) by ring]
  have hlarge : 1/ε < Real.cosh y^2 := hcos.trans_le (by nlinarith [Real.one_le_cosh y,sq_nonneg (Real.cosh y-1)])
  rw [div_lt_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ he).1 hlarge]

/-- Every prescribed error strictly between zero and one has a unique scale. -/
theorem existsUnique_criticalScale {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    ∃! γ : ℝ, 0 < γ ∧ criticalError γ = ε := by
  obtain ⟨x,hx,hex⟩ := low_scale he1
  obtain ⟨y,hxy,_,hey⟩ := high_scale he x
  obtain ⟨γ,hγ,hval⟩ := intermediate_value_Icc' hxy.le
    (criticalError_continuousOn.mono (show Icc x y ⊆ Ioi 0 from fun _ h => hx.trans_le h.1))
    (show ε ∈ Icc (criticalError y) (criticalError x) from ⟨hey.le,hex.le⟩)
  have hp := hx.trans_le hγ.1
  exact ⟨γ,⟨hp,hval⟩,fun b hb => criticalError_strictAntiOn.injOn hb.1 hp (hb.2.trans hval.symm)⟩

private theorem eventual_feasible {γ b : ℝ} (hγ : 0 < γ) (hb : γ < b) :
    ∀ᶠ n : ℕ in atTop, criticalError γ ∈ errorBounds n ⌊b*√(n:ℝ)⌋₊ := by
  have h := floor_critical (hγ.trans hb)
  have he := h.orError_limit.eventually_lt_const (criticalError_strictAntiOn hγ (hγ.trans hb) hb)
  filter_upwards [h.degrees_lt,he] with n hd herr
  obtain ⟨q,hq,hg⟩ := (exists_best_error hd).2.1
  exact ⟨q,hq,fun z hz => (hg z hz).trans herr.le⟩

private theorem errorBounds_degree_mono {n d e : ℕ} (h : d ≤ e) : errorBounds n d ⊆ errorBounds n e := by
  rintro _ ⟨q,hq,hg⟩
  exact ⟨q,hq.trans h,hg⟩

theorem signApproxDegree_limit {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => (signApproxDegree n (criticalError γ) : ℝ)/√(n:ℝ)) atTop (𝓝 γ) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨c,hc0,hcγ⟩ := exists_between (max_lt hγ ha)
    have hc : 0 < c := (le_max_left (0:ℝ) a).trans_lt hc0
    have hac : a < c := (le_max_right (0:ℝ) a).trans_lt hc0
    have h := floor_critical hc
    have he := h.orError_limit.eventually_const_lt (criticalError_strictAntiOn hc hγ hcγ)
    filter_upwards [h.degrees_lt,he,h.scale.eventually_const_lt hac,
      eventual_feasible hγ (lt_add_one γ)] with n hd herr hr hu
    have hne : {d : ℕ | criticalError γ ∈ errorBounds n d}.Nonempty := ⟨_,hu⟩
    have hgt : ⌊c*√(n:ℝ)⌋₊ < signApproxDegree n (criticalError γ) := by
      by_contra! hle
      have he' := errorBounds_degree_mono hle (Nat.sInf_mem hne)
      exact herr.not_ge ((exists_best_error hd).2.2 he')
    exact hr.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hgt.le) (Real.sqrt_nonneg _))
  · intro b hb
    obtain ⟨c,hγc,hcb⟩ := exists_between hb
    have h := floor_critical (hγ.trans hγc)
    filter_upwards [eventual_feasible hγ hγc,h.scale.eventually_lt_const hcb] with n hf hr
    have hle : signApproxDegree n (criticalError γ) ≤ ⌊c*√(n:ℝ)⌋₊ := Nat.sInf_le hf
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hle) (Real.sqrt_nonneg _)).trans_lt hr

end
end ApproxDegOr.Scaling
