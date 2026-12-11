import ApproxDegOr.Scaling.IdealWeights
import ApproxDegOr.Scaling.InfiniteWeights
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd

/-! Exact exterior weights on the ideal quadratic grid. Factorials give the
interior-to-endpoint ratio, and Euler's sine product evaluates the endpoint. -/

namespace ApproxDegOr.Scaling
open Real Complex Filter Finset Topology
noncomputable section

def idealQuad (v : ℝ) (j : ℕ) : ℝ := v*(j:ℝ)^2
private abbrev fact (j : ℕ) : ℝ := (j.factorial : ℝ)

private theorem fact_zero : fact 0 = 1 := by norm_num [fact]
private theorem fact_succ (k : ℕ) : fact (k+1) = ((k:ℝ)+1)*fact k := by simp [fact,Nat.factorial_succ]

private theorem distance_prod_diag (j : ℕ) :
    ∏ k ∈ range j, |(k:ℝ)-j| = fact j := by
  have he : ∀ k ∈ range j, |(k:ℝ)-j| = ((j-k:ℕ):ℝ) := by
    intro k hk
    have hkj := (mem_range.mp hk).le
    rw [Nat.cast_sub hkj,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hkj))]
    ring
  rw [prod_congr rfl he,← Nat.cast_prod,← Nat.descFactorial_eq_prod_range,Nat.descFactorial_self]

private theorem distance_prod {J j : ℕ} (hj : j ≤ J) :
    ∏ k ∈ (range (J+1)).erase j, |(k:ℝ)-j| = fact j*fact (J-j) := by
  induction J generalizing j with
  | zero =>
    have hh : j = 0 := by omega
    subst j
    simp [fact]
  | succ J ih =>
    rcases eq_or_lt_of_le hj with rfl | h
    · rw [Nat.sub_self,fact_zero,mul_one,range_add_one,erase_insert
        (notMem_range_self),distance_prod_diag]
    · have hj' : j ≤ J := by omega
      have hsr : (range (J+1+1)).erase j = insert (J+1) ((range (J+1)).erase j) := by
        rw [range_add_one,erase_insert_of_ne (by omega : J+1 ≠ j)]
      rw [hsr,prod_insert (by simp),ih hj',show J+1-j = (J-j)+1 by omega,fact_succ]
      push_cast [Nat.cast_sub hj']
      rw [abs_of_nonneg (by have := (show (j:ℝ) ≤ J by exact_mod_cast hj'); linarith)]
      ring

private theorem shifted_prod (J j : ℕ) :
    (∏ k ∈ range (J+1), ((k:ℝ)+(j+1:ℕ))) * fact j = fact (J+j+1) := by
  induction J with
  | zero => simp [fact,Nat.factorial_succ,mul_comm]
  | succ J ih =>
    rw [prod_range_succ,show J+1+j+1 = (J+j+1)+1 by omega,fact_succ]
    push_cast at ih ⊢
    rw [mul_right_comm,ih]
    push_cast
    ring

private def quadDen (J j : ℕ) : ℝ := ∏ k ∈ (range (J+1)).erase j, |(k:ℝ)^2-(j:ℝ)^2|

private theorem quadDen_zero (J : ℕ) : quadDen J 0 = fact J ^ 2 := by
  have he := distance_prod (j := 0) (J := J) (Nat.zero_le _)
  simp only [Nat.cast_zero,sub_zero,fact_zero,Nat.sub_zero,one_mul] at he
  simp only [Nat.abs_cast] at he
  simp only [quadDen,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,abs_sq,Finset.prod_pow,he]

private theorem quadDen_pos_index {J j : ℕ} (hj : 0 < j) (hjJ : j ≤ J) :
    2*quadDen J j = fact (J-j)*fact (J+j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let j := k+1
  have hterm (l : ℕ) : |(l:ℝ)^2-(j:ℝ)^2| = |(l:ℝ)-j| *((l:ℝ)+j) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (l:ℝ)+j)]
    ring
  have he := prod_erase_mul (range (J+1)) (fun l : ℕ => (l:ℝ)+j) (show j ∈ range (J+1) by simpa [j] using hjJ)
  have hf := shifted_prod J k
  change (∏ l ∈ range (J+1), ((l:ℝ)+j)) * fact k = fact (J+k+1) at hf
  rw [← he] at hf
  change 2*quadDen J j = _
  simp only [quadDen,hterm,Finset.prod_mul_distrib,distance_prod (show j ≤ J from hjJ)]
  have hfac : fact j = (j:ℝ)*fact k := by dsimp [j,fact]; rw [Nat.factorial_succ]; push_cast; rfl
  rw [hfac,show J+j = J+k+1 by dsimp [j]; omega]
  linear_combination (norm := ring) fact (J-j)*hf

private def factorRatio (J j : ℕ) : ℝ := fact J^2/(fact (J-j)*fact (J+j))

private theorem ideal_weight_ratio {v : ℝ} (hv : 0 < v) {J j : ℕ} (hj : 0 < j) (hJ : j ≤ J) :
    partialWeight (idealQuad v) J j =
      2*partialWeight (idealQuad v) J 0/(1+v*(j:ℝ)^2)*factorRatio J j := by
  let b := idealQuad v
  let S := range (J+1)
  let P := ∏ k ∈ S, (1+b k)
  have hrep (l : ℕ) (hl : l ≤ J) :
      partialWeight b J l * (1+b l) * (v^J*quadDen J l) = P := by
    have hmem : l ∈ S := by simpa [S] using hl
    have hden : ∏ k ∈ S.erase l, |b k-b l| = v^J*quadDen J l := by
      simp only [b,idealQuad,← mul_sub,abs_mul,abs_of_pos hv,Finset.prod_mul_distrib,prod_const,
        card_erase_of_mem hmem,S,card_range,Nat.add_sub_cancel,quadDen]
    have hp : 0 < ∏ k ∈ S.erase l, |b k-b l| := by
      apply prod_pos
      intro k hk
      have hne : (k:ℝ) ≠ l := by exact_mod_cast (mem_erase.mp hk).1
      have hn : (k:ℝ)^2 ≠ (l:ℝ)^2 := by
        intro hh
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with he | he
        · exact hne he
        · exact hne (by linarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) l])
      exact abs_pos.2 (sub_ne_zero.2 (mul_right_injective₀ hv.ne' |>.ne hn))
    change ((∏ k ∈ S.erase l, (1+b k)/|b k-b l|) * (1+b l)) * _ = _
    rw [← hden,Finset.prod_div_distrib,div_mul_eq_mul_div,div_mul_cancel₀ _ hp.ne',prod_erase_mul _ _ hmem]
  have h0 := hrep 0 (Nat.zero_le _)
  have h1 := hrep j hJ
  simp only [b,idealQuad,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,mul_one,quadDen_zero] at h0
  change partialWeight (idealQuad v) J j*(1+v*(j:ℝ)^2)*(v^J*quadDen J j) = P at h1
  have hD := quadDen_pos_index hj hJ
  unfold factorRatio
  have hjp : 0 < 1+v*(j:ℝ)^2 := by positivity
  field_simp [hjp.ne', Nat.factorial_ne_zero]
  apply (mul_right_cancel₀ (pow_ne_zero J hv.ne') : _)
  linear_combination (norm := ring) 2*h1-2*h0 -
    partialWeight (idealQuad v) J j*(1+v*(j:ℝ)^2)*v^J*hD

private theorem factorRatio_limit (j : ℕ) : Tendsto (fun J => factorRatio J j) atTop (𝓝 1) := by
  induction j with
  | zero => simpa [factorRatio,fact,Nat.factorial_ne_zero,pow_two] using (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ)))
  | succ j ih =>
    have hinv : Tendsto (fun J : ℕ => ((J:ℝ)+j+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun J => by
        change (J:ℝ) ≤ (J:ℝ)+j+1; linarith [Nat.cast_nonneg (α := ℝ) j]) tendsto_natCast_atTop_atTop)
    have hrat : Tendsto (fun J : ℕ => ((J:ℝ)-j)/((J:ℝ)+j+1)) atTop (𝓝 1) := by
      have hp := (tendsto_const_nhds (x := (1:ℝ))).sub (hinv.const_mul (2*(j:ℝ)+1))
      simp only [mul_zero,sub_zero] at hp
      apply hp.congr
      intro J
      field_simp [show (J:ℝ)+j+1 ≠ 0 by positivity]
      ring
    have hp := ih.mul hrat
    rw [mul_one] at hp
    apply hp.congr'
    filter_upwards [eventually_gt_atTop j] with J hJ
    have hJj : J-j = (J-(j+1))+1 := by omega
    simp only [factorRatio, Function.comp_apply]
    rw [show J+(j+1) = (J+j)+1 by omega,fact_succ]
    conv_lhs => rw [hJj,fact_succ]
    push_cast [Nat.cast_sub (by omega : j+1 ≤ J)]
    field_simp [Nat.factorial_ne_zero,show (J:ℝ)+j+1 ≠ 0 by positivity,
      sub_ne_zero.mpr (by exact_mod_cast hJ.ne' : (J:ℝ) ≠ j)]
    ring_nf
    rw [← sub_mul,mul_inv_cancel₀ (sub_ne_zero.mpr (by exact_mod_cast hJ.ne' : (J:ℝ) ≠ j))]

private theorem endpoint_product {v : ℝ} (hv : 0 < v) (J : ℕ) :
    partialWeight (idealQuad v) J 0 = ∏ k ∈ range J, (1+1/(v*((k:ℝ)+1)^2)) := by
  let f := fun k : ℕ => 1+1/(v*(k:ℝ)^2)
  have hf0 : f 0 = 1 := by simp [f]
  have he : partialWeight (idealQuad v) J 0 = ∏ k ∈ (range (J+1)).erase 0, f k := by
    apply prod_congr rfl
    intro k hk
    have hk0 : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (mem_erase.mp hk).1
    have hn : 0 < v*(k:ℝ)^2 := by positivity
    simp only [idealQuad,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,abs_of_pos hn,f,add_div,div_self hn.ne']
    ring
  rw [he,← show (∏ k ∈ (range (J+1)).erase 0, f k)*f 0 = ∏ k ∈ (range (J+1)).erase 0, f k by rw [hf0,mul_one],
    prod_erase_mul _ _ (by simp),prod_range_succ',hf0,mul_one]
  simp [f]

theorem ideal_endpoint_limit {v : ℝ} (hv : 0 < v) :
    Tendsto (fun J => partialWeight (idealQuad v) J 0) atTop (𝓝 (Real.sinh (π/√v)/(π/√v))) := by
  let τ := π/√v
  let z : ℂ := I/(√v:ℝ)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hz : (π:ℂ)*z = (τ:ℂ)*I := by dsimp [z,τ]; push_cast; ring
  have hz2 : z^2 = -1/(v:ℂ) := by
    rw [show z^2 = (Complex.I : ℂ)^2/((√v:ℝ):ℂ)^2 by dsimp only [z]; rw [div_pow],Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt hv.le]
  have he (k : ℕ) : 1-z^2/((k:ℂ)+1)^2 = ((1+1/(v*((k:ℝ)+1)^2):ℝ):ℂ) := by
    rw [hz2]; push_cast; rw [div_div]; ring
  have h := (Complex.continuous_im.continuousAt.tendsto.comp (Complex.tendsto_euler_sin_prod z))
  have hl : Tendsto (fun J => τ*partialWeight (idealQuad v) J 0) atTop (𝓝 (Real.sinh τ)) := by
    simp only [Function.comp_def,hz,he,← Complex.ofReal_prod,Complex.sin_mul_I,← Complex.ofReal_sinh,Complex.mul_I_im,
      Complex.ofReal_re,Complex.im_mul_ofReal,← endpoint_product hv] at h
    exact h
  apply (hl.div_const τ).congr
  intro J; field_simp

theorem ideal_quad_limit {v : ℝ} (hv : 0 < v) {j : ℕ} (hj : 0 < j) :
    Tendsto (fun J => partialWeight (idealQuad v) J j) atTop
      (𝓝 (2*(Real.sinh (π/√v)/(π/√v))/(1+v*(j:ℝ)^2))) := by
  have h := (((ideal_endpoint_limit hv).const_mul 2).div_const (1+v*(j:ℝ)^2)).mul (factorRatio_limit j)
  rw [mul_one] at h
  exact h.congr' ((eventually_ge_atTop j).mono fun J hJ => (ideal_weight_ratio hv hj hJ).symm)

/-- The change in every infinite quadratic weight caused by a rounding is
bounded relatively and uniformly in the index and in the rounding. -/
theorem quadratic_weight_bounds :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {v : ℝ}, 1 < v → ∀ {r : ℕ → ℕ}, QuadraticRounding v r →
      ∀ j : ℕ, 0 < j → let w := 2*(Real.sinh (π/√v)/(π/√v))/(1+v*(j:ℝ)^2)
        w*Real.exp (-A/v) ≤ infiniteWeight r j ∧ infiniteWeight r j ≤ w*Real.exp (A/v) := by
  obtain ⟨A,hA,hcomp⟩ := rounded_weight_comparison
  refine ⟨A,hA,?_⟩
  intro v hv r hr j hj
  have hv0 := zero_lt_one.trans hv
  have hgap (k l : ℕ) : v*((k:ℝ)-l)^2 ≤ |idealQuad v k-idealQuad v l| := by
    rw [idealQuad,idealQuad,← mul_sub,abs_mul,abs_of_pos hv0,sq_sub_sq,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+l)]
    apply mul_le_mul_of_nonneg_left _ hv0.le
    have hh : |(k:ℝ)-l| ≤ (k:ℝ)+l := by
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) l]
    nlinarith [mul_le_mul_of_nonneg_left hh (abs_nonneg ((k:ℝ)-l)),sq_abs ((k:ℝ)-l)]
  have hi (k l : ℕ) (hne : k ≠ l) : 1 ≤ |(r k:ℝ)-r l| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hh : (r k:ℝ)+1 ≤ r l := by exact_mod_cast hr.strictMono hv h
      rw [abs_of_neg (by linarith)]; linarith
    · have hh : (r l:ℝ)+1 ≤ r k := by exact_mod_cast hr.strictMono hv h
      rw [abs_of_pos (by linarith)]; linarith
  have hh := (eventually_ge_atTop j).mono (fun J hJ =>
    hcomp (r := fun k => (r k:ℝ)) (b := idealQuad v) hv0 hJ (by simp [hr.zero]) (by simp [idealQuad])
      (fun _ _ => Nat.cast_nonneg _) (fun k _ => (hr k).le) (fun k _ l _ => hgap k l)
      (fun _ _ => le_rfl) (fun k _ l _ => hi k l))
  exact ⟨le_of_tendsto_of_tendsto ((ideal_quad_limit hv0 hj).mul_const _) (hr.weight_limit hv j) (hh.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto (hr.weight_limit hv j) ((ideal_quad_limit hv0 hj).mul_const _) (hh.mono fun _ h => h.2)⟩

end
end ApproxDegOr.Scaling
