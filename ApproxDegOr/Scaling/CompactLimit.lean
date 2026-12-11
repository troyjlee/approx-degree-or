import ApproxDegOr.Scaling.GridNorm

/-! Subsequence compactness for the maximizing finite-grid polynomials and
evaluation of the limit at the moving exterior point. -/

namespace ApproxDegOr.Scaling.CriticalSequence
open Complex Real Filter Set Polynomial Topology
noncomputable section
variable {n d : ℕ → ℕ} {γ : ℝ}

theorem width_top (h : CriticalSequence n d γ) : Tendsto (fun i => n i - 1) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [h.sizes.eventually_ge_atTop (k+1)] with i hi
  omega

theorem degree_radius (h : CriticalSequence n d γ) :
    Tendsto (fun i => (d i : ℝ)/radius (n i-1)) atTop (𝓝 γ) := by
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp h.width_ratio
  have hv : √(1/γ^2) = γ⁻¹ := by
    rw [Real.sqrt_div zero_le_one,Real.sqrt_one,Real.sqrt_sq h.positive.le,one_div]
  rw [hv] at hs
  have hi := hs.inv₀ (inv_ne_zero h.positive.ne')
  rw [inv_inv] at hi
  apply hi.congr'
  filter_upwards [h.sizes.eventually_ge_atTop 1] with i hn
  dsimp
  rw [Real.sqrt_div (by linarith [show (1:ℝ) ≤ n i by exact_mod_cast hn]),
    Real.sqrt_sq (Nat.cast_nonneg _),inv_div]
  simp [radius,Nat.cast_sub hn]

theorem subsequence (h : CriticalSequence n d γ) {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) :
    CriticalSequence (n ∘ v) (d ∘ v) γ :=
  ⟨h.positive,h.sizes.comp hv,h.scale.comp hv⟩

/-- Every critical sequence has a subsequence whose exterior optima converge
to an admissible value of the square-root sampling problem. -/
theorem exterior_subsequence (h : CriticalSequence n d γ) :
    ∃ v ∈ entireValues (2*γ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => exteriorMax (n (φ i)) (d (φ i))) atTop (𝓝 v) := by
  let N := fun i => n i - 1
  let s := fun i => 2/radius (N i)*d i
  have hs : Tendsto s atTop (𝓝 (2*γ)) := (h.degree_radius.const_mul 2).congr (fun i => by dsimp [s,N]; ring)
  obtain ⟨A,hA,K,hK⟩ := critical_grid_norm (τ := 2*γ+1) (by linarith [h.positive])
  let good := fun i => d i < n i ∧ 0 < N i ∧ K ≤ N i ∧ s i ≤ 2*γ+1
  have hgood : ∀ᶠ i in atTop, good i :=
    h.degrees_lt.and ((h.width_top.eventually_gt_atTop 0).and ((h.width_top.eventually_ge_atTop K).and
      ((hs.eventually_lt_const (lt_add_one (2*γ))).mono fun _ ht => ht.le)))
  have hchoose (i : ℕ) : ∃ p : ℝ[X], p.natDegree ≤ d i ∧
      (∀ x ∈ Icc (0:ℝ) (N i), |p.eval x| ≤ A) ∧
      (good i → (∀ k < n i, |p.eval (k:ℝ)| ≤ 1) ∧ p.eval (n i : ℝ) = exteriorMax (n i) (d i)) := by
    by_cases hi : good i
    · obtain ⟨p,hd,hg,he⟩ := (exteriorMax_attained hi.1).1
      refine ⟨p,hd,hK _ hi.2.2.1 _ hi.2.2.2 _ hd (fun k hk => hg k ?_),fun _ => ⟨hg,he⟩⟩
      dsimp [N] at hk
      have := hi.1
      omega
    · exact ⟨0,by simp,fun x _ => by simpa using hA,fun h => (hi h).elim⟩
  choose p hdeg hinterval he using hchoose
  let F := fun i => gridLift (p i) (N i)
  have htype (i : ℕ) : OfType (s i) (F i) := gridLift_ofType (hdeg i) _
  obtain ⟨G,hG,φ,hφ,hl⟩ := exists_entire_subsequence hs hA htype (fun i => gridLift_vertical (hdeg i) (hinterval i))
  have hsample (k : ℕ) : ‖G (Real.sqrt k)‖ ≤ 1 := by
    have harg := Complex.continuous_ofReal.continuousAt.tendsto.comp ((sampleAngle_limit h.width_top k).comp hφ.tendsto_atTop)
    have hev := hl.tendsto_comp hG.holomorphic.continuous.continuousAt harg
    apply le_of_tendsto_of_tendsto hev.norm tendsto_const_nhds
    filter_upwards [hφ.tendsto_atTop.eventually hgood,
      (h.width_top.comp hφ.tendsto_atTop).eventually_ge_atTop k] with i hi hk
    change k ≤ N (φ i) at hk
    change ‖gridLift (p _) (N _) (sampleAngle _ k)‖ ≤ 1
    rw [gridLift_sample _ hi.2.1 hk,Complex.norm_real,Real.norm_eq_abs, ← Nat.cast_sub hk]
    apply (he _ hi).1
    have := hi.1
    dsimp [N]
    omega
  have harg := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((exteriorAngle_limit h.width_top).comp hφ.tendsto_atTop)).mul_const I
  simp only [Complex.ofReal_one,one_mul] at harg
  have hev := hl.tendsto_comp hG.holomorphic.continuous.continuousAt harg
  refine ⟨(G I).re,⟨G,hG,hsample,by apply Complex.ext <;> simp [hG.real_at_I]⟩,φ,hφ,?_⟩
  apply (Complex.continuous_re.continuousAt.tendsto.comp hev).congr'
  filter_upwards [hφ.tendsto_atTop.eventually hgood] with i hi
  change (gridLift (p (φ i)) (N (φ i)) ((exteriorAngle (N (φ i)):ℂ)*I)).re = _
  rw [gridLift_outside _ hi.2.1,Complex.ofReal_re]
  have hn : 1 ≤ n (φ i) := by have := hi.1; omega
  simpa [N,Nat.cast_sub hn] using (he _ hi).2

end
end ApproxDegOr.Scaling.CriticalSequence
