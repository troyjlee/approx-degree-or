import ApproxDegOr.Scaling.LeftInterpolation

/-! Quadratic separation and tightness of the exterior interpolation weights
on the unrounded finite Chebyshev grid. -/

namespace ApproxDegOr.Scaling
open Polynomial Real Finset Filter Topology
noncomputable section

private theorem ideal_gap_ordered {n d j k : ℕ} (hn : 1 < n) (hd : 0 < d) (hj : j < k) (hk : k ≤ d) :
    (((n:ℝ)-1)/d^2)*((k:ℝ)-j)^2 ≤ sNode n d k - sNode n d j := by
  let θ := fun m : ℕ => (m:ℝ)*π/(2*d)
  have hN : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  have hd' : (0:ℝ) < d := by positivity
  have ha : 0 ≤ θ (k-j) := by dsimp [θ]; positivity
  have hb : θ (k-j) ≤ π/2 := by
    dsimp [θ]
    rw [div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right (show ((k-j:ℕ):ℝ) ≤ d by exact_mod_cast (by omega : k-j ≤ d)) pi_pos.le
    linarith
  have hs : ((k:ℝ)-j)/d ≤ Real.sin (θ (k-j)) := by
    apply le_trans _ (Real.mul_le_sin ha hb)
    dsimp [θ]
    rw [Nat.cast_sub hj.le]
    field_simp
    exact le_rfl
  have hplus : Real.sin (θ (k-j)) ≤ Real.sin (θ (k+j)) := sin_endpoint_ge hd (by omega) (by omega)
  have hnon : 0 ≤ ((k:ℝ)-j)/d := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hj.le)) hd'.le
  have he := mul_le_mul (hs.trans hplus) hs hnon (hnon.trans (hs.trans hplus))
  rw [PairedMoments.sNode_sine,PairedMoments.sNode_sine,← mul_sub,sin_sq_sub_sin_sq]
  have hadd : (k:ℝ)*π/(2*d)+(j:ℝ)*π/(2*d) = θ (k+j) := by dsimp [θ]; push_cast; ring
  have hsub : (k:ℝ)*π/(2*d)-(j:ℝ)*π/(2*d) = θ (k-j) := by dsimp [θ]; rw [Nat.cast_sub hj.le]; ring
  rw [hadd,hsub]
  calc
    _ = ((n:ℝ)-1)*((((k:ℝ)-j)/d)*(((k:ℝ)-j)/d)) := by ring
    _ ≤ _ := by simpa only [mul_comm (Real.sin (θ (k+j))) (Real.sin (θ (k-j)))] using mul_le_mul_of_nonneg_left he hN.le

theorem ideal_gap {n d : ℕ} (hn : 1 < n) (hd : 0 < d) {j k : ℕ} (hj : j ≤ d) (hk : k ≤ d) :
    (((n:ℝ)-1)/d^2)*((k:ℝ)-j)^2 ≤ |sNode n d k - sNode n d j| := by
  rcases lt_trichotomy j k with h | rfl | h
  · exact (ideal_gap_ordered hn hd h hk).trans (le_abs_self _)
  · simp
  · rw [abs_sub_comm,show ((k:ℝ)-j)^2 = ((j:ℝ)-k)^2 by ring]
    exact (ideal_gap_ordered hn hd h hj).trans (le_abs_self _)

private theorem ideal_adj {n d : ℕ} (hn : 1 < n) (hd : 0 < d) (k : ℕ) (hk : k < d) :
    sNode n d k < sNode n d (k+1) := by
  have h := ideal_gap_ordered (n := n) hn hd (Nat.lt_succ_self k) hk
  simp only [Nat.cast_add_one,add_sub_cancel_left,pow_one,one_pow,mul_one] at h
  have hpos : 0 < ((n:ℝ)-1)/(d:ℝ)^2 := by
    have : (1:ℝ) < n := by exact_mod_cast hn
    positivity
  linarith

theorem sum_ideal_weights {n d : ℕ} (hn : 1 < n) (hd : 0 < d) :
    ∑ j ∈ range (d+1), partialWeight (sNode n d) d j = (Tch n d).eval (n:ℝ) := by
  have hn0 : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  have hn1 : 1 ≤ n := by omega
  let p := reflectPolynomial (n-1) (Tch n d)
  have he := left_interpolation (ideal_adj hn hd) (fun k _ => sNode_nonneg n d hn0 k)
    ((reflect_degree (n-1) (Tch n d)).trans (natDegree_Tch_le n d))
  rw [reflect_eval,Nat.cast_sub hn1,Nat.cast_one,sub_neg_eq_add,sub_add_cancel] at he
  rw [he]
  apply sum_congr rfl
  intro j hj
  have hjd : j ≤ d := by simpa using hj
  rw [reflect_eval,Nat.cast_sub hn1,Nat.cast_one,← reflected_node hd hjd,
    Tch_eval_sNode n d hd hn0 (Nat.sub_le ..),show d-(d-j) = j by omega,← mul_assoc,← mul_pow]
  norm_num

private def nodalProduct (b : ℕ → ℝ) (d j : ℕ) := ∏ k ∈ (range (d+1)).erase j, |b k-b j|

private theorem weight_product {b : ℕ → ℝ} {d j : ℕ} (hj : j ≤ d)
    (hb : ∀ k ≤ d, 0 ≤ b k) :
    partialWeight b d j * (1+b j) =
      (∏ k ∈ range (d+1), (1+b k)) / nodalProduct b d j := by
  unfold partialWeight nodalProduct
  rw [Finset.prod_div_distrib]
  rw [← Finset.prod_erase_mul (range (d+1)) (fun k => 1+b k) (show j ∈ range (d+1) by simpa using hj)]
  ring

private theorem ideal_nodal {n d j : ℕ} (hn : 1 < n) (hj : j ≤ d) :
    nodalProduct (sNode n d) d j = ((n:ℝ)-1)^d * Wnode d j := by
  have hN : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hn.le)
  simp only [nodalProduct,PairedMoments.sNode_sine,← mul_sub,abs_mul,abs_of_nonneg hN,Finset.prod_mul_distrib]
  rw [prod_const,card_erase_of_mem (show j ∈ range (d+1) by simpa using hj),card_range,Nat.add_sub_cancel]
  congr 1
  unfold Wnode
  apply prod_congr rfl
  intro k _
  rw [abs_sub_comm]

private theorem endpoint_nodal {n d : ℕ} (hd : 0 < d) :
    nodalProduct (sNode n d) d d = nodalProduct (sNode n d) d 0 := by
  unfold nodalProduct
  apply prod_bij' (fun k _ => d-k) (fun k _ => d-k)
  · intro k hk
    have hk' := mem_erase.mp hk
    have hk0 := mem_range.mp hk'.2
    simp; omega
  · intro k hk
    have hk' := mem_erase.mp hk
    have hk0 := mem_range.mp hk'.2
    simp; omega
  · intro k hk; have := mem_range.mp (mem_erase.mp hk).2; omega
  · intro k hk; have := mem_range.mp (mem_erase.mp hk).2; omega
  · intro k hk
    have hkd : k ≤ d := by have := mem_range.mp (mem_erase.mp hk).2; omega
    rw [reflected_node hd hkd,sNode_zero,sNode_last n d hd,sub_zero]
    exact abs_sub_comm ..

/-- Ideal weights decay quadratically in the endpoint index, uniformly when
the width-to-degree-squared ratio stays in a compact positive interval. -/
theorem ideal_weight_bound {n d : ℕ} (hn : 1 < n) (hd : 0 < d) {j : ℕ} (hj : j ≤ d) :
    partialWeight (sNode n d) d j ≤
      (Tch n d).eval (n:ℝ)*(1+sNode n d 1)/(1+sNode n d j) := by
  let b := sNode n d
  have hN : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  have hnn (k : ℕ) : 0 ≤ b k := sNode_nonneg n d hN k
  have hpos (k : ℕ) : 0 < 1+b k := by linarith [hnn k]
  have hle (k : ℕ) (hk : k ≤ d) : partialWeight b d k ≤ (Tch n d).eval (n:ℝ) := by
    rw [← sum_ideal_weights hn hd]
    exact single_le_sum (fun i _ => partialWeight_nonneg (fun k _ => hnn k) i) (by simpa using hk)
  have hT := (partialWeight_nonneg (fun k (_ : k ≤ d) => hnn k) 0).trans (hle 0 (Nat.zero_le _))
  rw [le_div_iff₀ (hpos j)]
  change partialWeight b d j * (1+b j) ≤ (Tch n d).eval _*(1+b 1)
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [show b 0 = 0 from sNode_zero ..,add_zero,mul_one]
    nlinarith [hle 0 (Nat.zero_le _),mul_nonneg hT (hnn 1)]
  rcases eq_or_lt_of_le hj with rfl | hjd
  · rw [weight_product (le_refl _) (fun k _ => hnn k),show nodalProduct b _ _ = nodalProduct b _ 0 from endpoint_nodal hd,
      ← weight_product (Nat.zero_le _) (fun k _ => hnn k),show b 0 = 0 from sNode_zero ..,add_zero,mul_one]
    nlinarith [hle 0 (Nat.zero_le _),mul_nonneg hT (hnn 1)]
  · have hd1 : 1 < d := by omega
    have hden : nodalProduct b d j = nodalProduct b d 1 := by
      rw [ideal_nodal hn hj,ideal_nodal hn hd, Wnode_const hd (Nat.pos_of_ne_zero hj0) hjd (by omega : 0 < 1) hd1]
    rw [weight_product hj (fun k _ => hnn k),hden,← weight_product hd (fun k _ => hnn k)]
    exact mul_le_mul_of_nonneg_right (hle 1 hd) (hpos 1).le

end
end ApproxDegOr.Scaling
