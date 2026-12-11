import ApproxDegOr.Scaling.ProfileContact

/-! Fixed initial segments contribute a lower order term to the contact law.
Consequently a bounded multiplier tending to one preserves its coefficient. -/
namespace ApproxDegOr.Scaling
open Filter Real Finset Topology
noncomputable section

def weightedProfile (a : ℕ → ℝ) (v : ℝ) := ∑' j, a j*profileTerm v j

theorem weightedProfile_summable {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) (v : ℝ) :
    Summable (fun j => a j*profileTerm v j) := by
  obtain ⟨M,hM⟩ := ha.abs.bddAbove_range
  apply Summable.of_norm_bounded ((profile_summable v).mul_left M)
  intro j
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ profileTerm v j by dsimp [profileTerm]; positivity)]
  exact mul_le_mul_of_nonneg_right (hM ⟨j,rfl⟩) (by dsimp [profileTerm]; positivity)

theorem weightedProfile_add_int (a : ℕ → ℝ) (v : ℝ) (m : ℤ) :
    weightedProfile a (v+m) = weightedProfile a v := by
  apply tsum_congr; intro j
  congr 1
  simp only [profileTerm,add_mul]
  congr 2
  convert integerDistance_add_int (v*j^2) (m*(j:ℤ)^2) using 1 <;> push_cast <;> ring

private theorem term_le_sq (v : ℝ) (j : ℕ) : profileTerm v j ≤ v^2 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [profileTerm,sq_nonneg]
  have hh := pow_le_pow_left₀ (integerDistance_nonneg _) (integerDistance_le_abs (v*(j:ℝ)^2)) 2
  rw [sq_abs,mul_pow] at hh
  rw [profileTerm,div_le_iff₀ (by positivity)]
  exact hh.trans_eq (by ring)

theorem weighted_profile_contact {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun t : ℝ => weightedProfile a t/(|t| * √|t|)) (𝓝[≠] 0) (𝓝 contactIntegral) := by
  let h := fun t : ℝ => |t| * √|t|
  have hdev := (ha.sub_const 1).abs
  obtain ⟨M,hM⟩ := hdev.bddAbove_range
  have hM0 : 0 ≤ M := (abs_nonneg (a 0-1)).trans (hM ⟨0,rfl⟩)
  have hdist (v : ℝ) (ε : ℝ) (hε : 0 < ε) {J : ℕ} (hJ : ∀ j ≥ J, |a j-1| ≤ ε) :
      |weightedProfile a v-profile v| ≤ ((J:ℝ)*M)*v^2+ε*profile v := by
    let p := profileTerm v
    have hp (j : ℕ) : 0 ≤ p j := by dsimp [p,profileTerm]; positivity
    have hs := weightedProfile_summable ha v
    have hsub : Summable (fun j => (a j-1)*p j) := (hs.sub (profile_summable v)).congr (by intro j; dsimp [p]; ring)
    have hsplit := hsub.sum_add_tsum_nat_add J
    have he : weightedProfile a v-profile v = ∑' j, (a j-1)*p j := by
      rw [weightedProfile,profile,← hs.tsum_sub (profile_summable v)]
      apply tsum_congr; intro j; dsimp [p]; ring
    rw [he,← hsplit]
    apply (abs_add_le ..).trans (add_le_add ?_ ?_)
    · apply (abs_sum_le_sum_abs ..).trans
      apply le_trans (sum_le_sum (g := fun _ => M*v^2) (fun j _ => by
        rw [abs_mul,abs_of_nonneg (hp j)]
        exact mul_le_mul (hM ⟨j,rfl⟩) (term_le_sq v j) (hp j) hM0))
      simp; ring_nf; rfl
    · have hs' := (summable_nat_add_iff J).2 hsub
      have half := (summable_nat_add_iff J).2 (profile_summable v)
      have hb (k : ℕ) : ‖(a (k+J)-1)*p (k+J)‖ ≤ ε*p (k+J) := by
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp _)]
        exact mul_le_mul_of_nonneg_right (hJ _ (by omega)) (hp _)
      apply (norm_tsum_le_tsum_norm hs'.norm).trans ((hs'.norm.tsum_le_tsum hb (half.mul_left ε)).trans ?_)
      rw [tsum_mul_left]
      apply mul_le_mul_of_nonneg_left _ hε.le
      have he' := (profile_summable v).sum_add_tsum_nat_add J
      change (∑ j ∈ range J, p j)+(∑' j, p (j+J)) = profile v at he'
      linarith [sum_nonneg (s := range J) (fun j _ => hp j)]
  have hl : Tendsto (fun t : ℝ => (weightedProfile a t-profile t)/h t) (𝓝[≠] 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε/(2*(contactIntegral+1))
    have hI := contactIntegral_pos
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hd := (Metric.tendsto_nhds.mp ha) δ hδ
    obtain ⟨J,hJ⟩ := eventually_atTop.mp hd
    have hroot : Tendsto (fun t : ℝ => √|t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Function.comp_def] using! (Real.continuous_sqrt.comp continuous_abs).continuousWithinAt.tendsto (s := ({0}ᶜ : Set ℝ)) (x := 0)
    have hhead := (hroot.const_mul ((J:ℝ)*M)).eventually_lt_const (show (J:ℝ)*M*0 < ε/2 by linarith)
    have hmass := profile_contact.eventually_lt_const (show contactIntegral < contactIntegral+1 by linarith)
    filter_upwards [self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)),hhead,hmass] with t ht he hm
    have ht' : t ≠ 0 := ht
    have hab := abs_pos.mpr ht'
    have hs := Real.sqrt_pos.mpr hab
    have hh : 0 < h t := mul_pos hab hs
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hh]
    apply (div_le_div_of_nonneg_right (hdist t δ hδ (fun j hj => (hJ j hj).le)) hh.le).trans_lt
    have hiden : t^2/h t = √|t| := by
      rw [div_eq_iff hh.ne']; dsimp [h]; nlinarith [Real.sq_sqrt hab.le,sq_abs t]
    rw [add_div,mul_div_assoc,hiden,mul_div_assoc]
    have hl' := mul_lt_mul_of_pos_left hm hδ
    have hδε : δ*(contactIntegral+1) = ε/2 := by dsimp [δ]; field_simp
    change profile t/h t < contactIntegral+1 at hm
    dsimp only [h] at *
    linarith
  have htot := hl.add profile_contact
  rw [zero_add] at htot
  exact htot.congr (fun t => by dsimp [h]; ring)

end
end ApproxDegOr.Scaling
