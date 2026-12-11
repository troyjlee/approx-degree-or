import ApproxDegOr.Scaling.TrigLift
import ApproxDegOr.Scaling.Variational

/-! A uniform interval bound for grid-bounded polynomials in the critical degree
range. The proof uses square-root sampling uniqueness at either endpoint. -/

namespace ApproxDegOr.Scaling
open Real Complex Polynomial Filter Set Topology Metric
noncomputable section

private def angle (N : ℕ) (x : ℝ) : ℝ := radius N * Real.arcsin (x / radius N)

private theorem angle_lip {N : ℕ} (hN : 0 < N) {x y : ℝ}
    (hx : x / radius N ∈ Icc 0 (3/4 : ℝ)) (hy : y / radius N ∈ Icc 0 (3/4 : ℝ)) :
    |angle N x - angle N y| ≤ 2 * |x-y| := by
  have hr : 0 < radius N := Real.sqrt_pos.mpr (by positivity)
  have h := (convex_Icc (0:ℝ) (3/4)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (ht : t ∈ Icc (0:ℝ) (3/4)) =>
      (Real.hasDerivAt_arcsin (x := t) (by linarith [ht.1]) (by linarith [ht.2])).hasDerivWithinAt)
    (C := 2) (fun t ht => ?_) hy hx
  · simp only [Real.norm_eq_abs] at h
    rw [angle,angle,← mul_sub,abs_mul,abs_of_pos hr]
    rw [← sub_div,abs_div,abs_of_pos hr] at h
    calc
      _ ≤ radius N * (2 * (|x-y| / radius N)) := by gcongr
      _ = _ := by field_simp
  · have ht2 : 1/4 ≤ 1-t^2 := by nlinarith [mul_self_le_mul_self ht.1 ht.2]
    have hs : 1/2 ≤ √(1-t^2) := (Real.le_sqrt (by norm_num) (by linarith)).2 (by nlinarith)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
    linarith

private theorem lift_angle (p : ℝ[X]) {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx : 0 ≤ x) (hxN : x ≤ radius N) :
    gridLift p N (angle N x) = ((p.eval ((N:ℝ)-x^2) : ℝ) : ℂ) := by
  have hr : 0 < radius N := Real.sqrt_pos.mpr (by positivity)
  have ha : (2/radius N)*angle N x = 2*Real.arcsin (x/radius N) := by dsimp [angle]; field_simp
  rw [gridLift_real, ha, Real.cos_two_mul_eq_one_sub, Real.sin_arcsin
    (by linarith [div_nonneg hx hr.le]) ((div_le_one hr).2 hxN),div_pow,
    show radius N ^ 2 = N from Real.sq_sqrt (Nat.cast_nonneg _)]
  congr 2
  field_simp
  ring

/-- Reflect about the midpoint when the maximum is nearer the left endpoint. -/
private theorem choose_peak {N d : ℕ} {p : ℝ[X]} (hd : p.natDegree ≤ d)
    (hg : ∀ k ≤ N, |p.eval (k:ℝ)| ≤ 1) {b : ℝ}
    (hb : ∃ y ∈ Icc (0:ℝ) N, b < |p.eval y|) :
    ∃ q : ℝ[X], ∃ u ∈ Icc (0:ℝ) (N/2 : ℝ),
      q.natDegree ≤ d ∧ (∀ k ≤ N, |q.eval (k:ℝ)| ≤ 1) ∧
      b < |q.eval ((N:ℝ)-u)| ∧ ∀ x ∈ Icc (0:ℝ) N, |q.eval x| ≤ |q.eval ((N:ℝ)-u)| := by
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) N).Nonempty from ⟨0,by simp⟩) p.continuous.abs.continuousOn
  obtain ⟨w,hw,hb⟩ := hb
  have hbig := hb.trans_le (hmax hw)
  by_cases h : (N:ℝ)/2 ≤ y
  · refine ⟨p,N-y,⟨by linarith [hy.2],by linarith⟩,hd,hg,?_,?_⟩
    · simpa using hbig
    · intro x hx; simpa using hmax hx
  · let q := p.comp (C (N:ℝ) - X)
    have he (x : ℝ) : q.eval x = p.eval ((N:ℝ)-x) := by simp [q]
    have hdeg : q.natDegree ≤ d := by
      apply (natDegree_comp_le ..).trans
      have h1 : (C (N:ℝ) - X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
      simpa using Nat.mul_le_mul hd h1
    refine ⟨q,y,⟨hy.1,by linarith⟩,hdeg,fun k hk => ?_, ?_,fun x hx => ?_⟩
    · simpa [he,Nat.cast_sub hk] using hg (N-k) (Nat.sub_le ..)
    · simpa [he] using hbig
    · simpa [he] using hmax (show (N:ℝ)-x ∈ Icc (0:ℝ) N from ⟨by linarith [hx.2],by linarith [hx.1]⟩)

private theorem peak_near_end {N : ℕ} (hN : 0 < N) {u τ δ : ℝ}
    (hu : u ∈ Icc (0:ℝ) (N/2 : ℝ)) (hδ : δ ≤ 1/4)
    {G : ℂ → ℂ} (hpeak : ‖G (angle N (√u))‖ = 1)
    (hg : ∀ k ≤ N, ‖G (sampleAngle N k)‖ ≤ δ)
    (hL : ∀ x y : ℝ, ‖G x-G y‖ ≤ Real.exp τ * |x-y|) :
    |angle N (√u)| ≤ 8 * Real.exp τ := by
  let x := √u
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hxx : x^2 = u := Real.sq_sqrt hu.1
  have hr : 0 < radius N := Real.sqrt_pos.mpr (by positivity)
  have hrr : radius N ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  have hxR : x / radius N ∈ Icc (0:ℝ) (3/4) := by
    refine ⟨div_nonneg hx hr.le,(div_le_iff₀ hr).2 ?_⟩
    by_contra! hn
    nlinarith [hu.2, mul_self_lt_mul_self (by positivity : 0 ≤ 3/4*radius N) hn]
  have hax : |angle N x| ≤ 2*x := by
    simpa [angle,abs_of_nonneg hx] using angle_lip hN hxR
      (y := 0) (by norm_num : (0:ℝ)/radius N ∈ Icc (0:ℝ) (3/4))
  by_contra! H
  have hxl : 4*Real.exp τ < x := by linarith
  have hxp : 0 < x := (by positivity : 0 < 4*Real.exp τ).trans hxl
  let k := ⌊u⌋₊
  have hku : (k:ℝ) ≤ u := Nat.floor_le hu.1
  have hkN : k ≤ N := by exact_mod_cast (show (k:ℝ) ≤ N by linarith [hu.2, hu.1])
  have hK : √(k:ℝ) ≤ x := (Real.sqrt_le_left hx).2 (by linarith)
  have hdist : |x-√(k:ℝ)| ≤ 1/x := by
    rw [abs_of_nonneg (sub_nonneg.mpr hK),le_div_iff₀ hxp]
    have hf : u < (k:ℝ)+1 := Nat.lt_floor_add_one _
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg k),mul_nonneg (sub_nonneg.mpr hK) (Real.sqrt_nonneg (k:ℝ))]
  have hKR : √(k:ℝ)/radius N ∈ Icc (0:ℝ) (3/4) :=
    ⟨by positivity,(div_le_div_of_nonneg_right hK hr.le).trans hxR.2⟩
  have ha : |angle N x - sampleAngle N k| ≤ 2*(1/x) :=
    (angle_lip hN hxR hKR).trans (by gcongr)
  have hb := (hL (angle N x) (sampleAngle N k)).trans (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le)
  have hsmall : Real.exp τ * (2*(1/x)) < 1/2 := by
    rw [show Real.exp τ * (2*(1/x)) = (2*Real.exp τ)/x by ring, div_lt_iff₀ hxp]
    linarith
  have hz := norm_sub_norm_le (G (angle N x)) (G (sampleAngle N k))
  rw [show ‖G (angle N x)‖ = 1 from hpeak] at hz
  linarith [hg k hkN]

/-- A fixed upper bound on twice the degree divided by the square root of
the grid width gives a uniform interval norm bound on sufficiently large grids. -/
theorem critical_grid_norm {τ : ℝ} (ht : 0 ≤ τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ N ≥ K, ∀ d : ℕ, 2/radius N*d ≤ τ →
      ∀ p : ℝ[X], p.natDegree ≤ d → (∀ k ≤ N, |p.eval (k:ℝ)| ≤ 1) →
      ∀ x ∈ Icc (0:ℝ) N, |p.eval x| ≤ C := by
  by_contra! H
  have hchoose (i : ℕ) : ∃ N ≥ i+1, ∃ d : ℕ, 2/radius N*d ≤ τ ∧
      ∃ p : ℝ[X], ∃ u ∈ Icc (0:ℝ) (N/2 : ℝ), p.natDegree ≤ d ∧
      (∀ k ≤ N, |p.eval (k:ℝ)| ≤ 1) ∧ (i:ℝ)+4 < |p.eval ((N:ℝ)-u)| ∧
      ∀ x ∈ Icc (0:ℝ) N, |p.eval x| ≤ |p.eval ((N:ℝ)-u)| := by
    obtain ⟨N,hN,d,hs,p,hd,hg,x,hx,hbig⟩ := H ((i:ℝ)+4) (by positivity) (i+1)
    exact ⟨N,hN,d,hs,choose_peak hd hg ⟨x,hx,hbig⟩⟩
  choose N hN d hs p u hu hd hg hbig hmax using hchoose
  let B := fun i => |(p i).eval ((N i:ℝ)-u i)|
  have hB (i : ℕ) : 0 < B i := by
    dsimp [B]; linarith [hbig i,Nat.cast_nonneg (α := ℝ) i]
  let q := fun i => C (B i)⁻¹ * p i
  have hq (i : ℕ) : (q i).natDegree ≤ d i := (natDegree_C_mul_le ..).trans (hd i)
  have he (i : ℕ) (x : ℝ) : |(q i).eval x| = |(p i).eval x|/B i := by
    simp [q,abs_mul,abs_of_pos (hB i),div_eq_inv_mul]
  have hi (i : ℕ) : 0 < N i := by have := hN i; omega
  let G := fun i => gridLift (q i) (N i)
  have hG (i : ℕ) : OfType τ (G i) := (gridLift_ofType (hq i) _).mono (hs i)
  have hdom (i : ℕ) (z : ℂ) : ‖G i z‖ ≤ 1 * Real.exp (τ * |z.im|) := by
    apply (gridLift_vertical (hq i) (C := 1) _ z).trans
    · gcongr
      exact hs i
    · intro x hx
      rw [he,div_le_one (hB i)]
      exact hmax i x hx
  have hgrid (i k : ℕ) (hk : k ≤ N i) : ‖G i (sampleAngle (N i) k)‖ ≤ 1/B i := by
    dsimp only [G]
    rw [gridLift_sample _ (hi i) hk,Complex.norm_real,Real.norm_eq_abs,he]
    exact div_le_div_of_nonneg_right (by simpa [Nat.cast_sub hk] using hg i (N i-k) (Nat.sub_le ..)) (hB i).le
  let w := fun i => angle (N i) (√(u i))
  have hpeak (i : ℕ) : ‖G i (w i)‖ = 1 := by
    have hr : √(u i) ≤ radius (N i) := Real.sqrt_le_sqrt (by linarith [(hu i).1,(hu i).2])
    dsimp only [G,w]
    rw [lift_angle _ (hi i) (Real.sqrt_nonneg _) hr,Complex.norm_real,Real.norm_eq_abs,he,
      Real.sq_sqrt (hu i).1,show |(p i).eval ((N i:ℝ)-u i)| = B i from rfl,div_self (hB i).ne']
  have hw (i : ℕ) : |w i| ≤ 8*Real.exp τ := by
    have hδ : 1/B i ≤ 1/4 := (div_le_iff₀ (hB i)).2 (by
      dsimp [B]; linarith [hbig i,Nat.cast_nonneg (α := ℝ) i])
    apply peak_near_end (hi i) (hu i) hδ (hpeak i) (hgrid i)
    · intro x y
      apply (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun (t : ℝ) _ => ((hG i).holomorphic t).hasDerivAt.comp_ofReal.hasDerivWithinAt)
        (fun t _ => ?_) (mem_univ y) (mem_univ x)
      simpa using vertical_deriv_bound zero_le_one ht (hG i).holomorphic (hdom i) (t : ℂ)
  have hNtop : Tendsto N atTop atTop := tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (hN i)) tendsto_id
  have hBtop : Tendsto B atTop atTop := tendsto_atTop_mono (fun i => by
    change (i:ℝ) ≤ |(p i).eval _|; linarith [hbig i]) tendsto_natCast_atTop_atTop
  obtain ⟨F,hF,φ,hφ,hl⟩ := exists_entire_subsequence (s := fun _ => τ)
    tendsto_const_nhds zero_le_one hG hdom
  have hzero (k : ℕ) : F (Real.sqrt k) = 0 := by
    have harg := Complex.continuous_ofReal.continuousAt.tendsto.comp ((sampleAngle_limit hNtop k).comp hφ.tendsto_atTop)
    have hev := hl.tendsto_comp hF.holomorphic.continuous.continuousAt harg
    have hsmall : Tendsto (fun i => 1/B (φ i)) atTop (𝓝 0) := by
      simpa [one_div,Function.comp_def] using! tendsto_inv_atTop_zero.comp (hBtop.comp hφ.tendsto_atTop)
    apply norm_eq_zero.mp
    refine le_antisymm (le_of_tendsto_of_tendsto hev.norm hsmall ?_) (norm_nonneg _)
    filter_upwards [(hNtop.comp hφ.tendsto_atTop).eventually_ge_atTop k] with i hi
    exact hgrid _ _ hi
  have hz := sqrt_samples_unique ht hF hzero
  obtain ⟨y,_,ψ,hψ,hy⟩ := (isCompact_closedBall (0:ℝ) (8*Real.exp τ)).tendsto_subseq
    (x := fun i => w (φ i)) (fun i => by simpa only [mem_closedBall,Real.dist_eq,sub_zero] using hw (φ i))
  have hsub : TendstoLocallyUniformly (fun i => G (φ (ψ i))) F atTop := by
    intro U hU a
    obtain ⟨V,hV,hUV⟩ := hl U hU a
    exact ⟨V,hV,hψ.tendsto_atTop.eventually hUV⟩
  have hev := hsub.tendsto_comp (hF.holomorphic.continuous.continuousAt (x := (y:ℂ)))
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hy)
  have hh : 1 ≤ ‖F (y:ℂ)‖ := le_of_tendsto_of_tendsto tendsto_const_nhds hev.norm
    (Eventually.of_forall fun i => (hpeak _).ge)
  rw [hz,norm_zero] at hh
  norm_num at hh

end
end ApproxDegOr.Scaling
