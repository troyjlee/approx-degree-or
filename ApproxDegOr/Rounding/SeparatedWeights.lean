import ApproxDegOr.Rounding.MomentBounds
import ApproxDegOr.Rounding.SharperSums

/-! # One-sided sums of the cardinal weights in first-gap units -/

namespace ApproxDegOr.PairedMoments
open Real Finset
noncomputable section

def unitNode (d j : ℕ) : ℝ := sin (j * π / (2 * d)) ^ 2

/-- The weight multiplied by the first spacing. It depends only on the degree. -/
def unitWeight (d k j : ℕ) : ℝ :=
  let x := unitNode d
  x 1 * (x k * (1 - x k) / (x j * (1 - x j) * |x j - x k|))

theorem unitWeight_nonneg {d j k : ℕ} (hj : 0 < j) (hjd : j < d) (hk : 0 < k) (hkd : k < d) :
    0 ≤ unitWeight d k j := by
  have ha := sin_sq_bounds hj hjd
  have hb := sin_sq_bounds hk hkd
  dsimp [unitWeight, unitNode]
  positivity [sub_nonneg.mpr ha.2.le, sub_nonneg.mpr hb.2.le]

private theorem sin_multiple (j : ℕ) (h : ℝ) : |sin ((j : ℝ) * h)| ≤ j * |sin h| := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, sin_add]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul]
    have h1 := mul_le_of_le_one_right (abs_nonneg (sin ((j : ℝ) * h))) (abs_cos_le_one h)
    have h2 := mul_le_of_le_one_left (abs_nonneg (sin h)) (abs_cos_le_one ((j : ℝ) * h))
    linarith

private theorem unitNode_le_multiple (d j : ℕ) : unitNode d j ≤ (j : ℝ) ^ 2 * unitNode d 1 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (sin_multiple j (π / (2 * d))) 2
  simpa only [unitNode, Nat.cast_one, one_mul, mul_div_assoc, mul_pow, sq_abs] using h

private theorem single_gap_sum {d k : ℕ} (hd : 7 ≤ d) (hk : 0 < k) (hkd : k < d) :
    unitNode d 1 * (∑ j ∈ Ico (k + 1) d, 1 / (unitNode d j - unitNode d k)) ≤ 3 / 4 := by
  let h := π / (2 * (d : ℝ))
  have hd' : (7 : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 0 < h := by dsimp [h]; positivity
  have hh' : h < π / 2 := by dsimp [h]; rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  have hc := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hh'⟩
  have hs := sin_pos_of_pos_of_lt_pi hh (by linarith [pi_pos])
  have he : π / (d : ℝ) = 2 * h := by dsimp [h]; ring
  have ht := tk_plus_le_cos (by omega : 3 ≤ d) hk hkd
  rw [show unitNode d 1 = sin h ^ 2 by simp [unitNode, h]]
  apply (mul_le_mul_of_nonneg_left ht (sq_nonneg (sin h))).trans
  rw [he, sin_two_mul, cos_two_mul]
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (sin h))
    (show 0 ≤ 1 - cos h ^ 2 by linarith [sin_sq_add_cos_sq h, sq_nonneg (sin h)])]

private theorem inverse_endpoint_sum {d k : ℕ} (hd : 7 ≤ d) (hkd : k < d) :
    unitNode d 1 * (∑ j ∈ Ico (k + 1) d, 1 / (1 - unitNode d j)) ≤ π ^ 2 / 6 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let h := π / (2 * (d : ℝ))
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hsin : sin h ^ 2 ≤ h ^ 2 := by
    apply sq_le_sq.mpr
    exact (abs_sin_le_abs (x := h))
  have hp : unitNode d 1 = sin h ^ 2 := by simp [unitNode, h]
  rw [hp]
  apply (mul_le_mul_of_nonneg_left (sum_inv_one_sub_le (by omega : 2 ≤ d) hkd) (sq_nonneg _)).trans
  calc
    _ ≤ sin h ^ 2 * (2 * (d : ℝ) ^ 2 / 3) := by gcongr; linarith
    _ ≤ h ^ 2 * (2 * (d : ℝ) ^ 2 / 3) := mul_le_mul_of_nonneg_right hsin (by positivity)
    _ = _ := by dsimp [h]; field_simp; ring

/-- The negative partial-fraction term at the first node to the right is retained. -/
theorem right_weight_sum {d k : ℕ} (hd : 7 ≤ d) (hk : 0 < k) (hhalf : 2 * k ≤ d) :
    ∑ j ∈ Ico (k + 1) d, unitWeight d k j ≤
      3 / 4 + π ^ 2 / 6 * unitNode d k - (1 - unitNode d k) / (k + 1 : ℝ) ^ 2 := by
  let x := unitNode d
  let I := Ico (k + 1) d
  have hk' : k < d := by omega
  have hk1 : k + 1 < d := by omega
  have hp : 0 < x k ∧ x k < 1 := sin_sq_bounds hk hk'
  have h1 : 0 < x 1 := (sin_sq_bounds (i := 1) (by decide) (by omega : 1 < d)).1
  have hnext : 0 < x (k + 1) := (sin_sq_bounds (i := k + 1) (by omega) hk1).1
  have hf (j : ℕ) (hj : j ∈ I) : unitWeight d k j =
      x 1 * (1 / (x j - x k)) - x 1 * (1 - x k) * (1 / x j) + x k * (x 1 * (1 / (1 - x j))) := by
    obtain ⟨hj1, hjd⟩ := mem_Ico.mp hj
    have hi : 0 < x j ∧ x j < 1 := sin_sq_bounds (by omega) hjd
    have hkj : x k < x j := sin_sq_mono (by omega) hjd.le
    change x 1 * (x k * (1 - x k) / (x j * (1 - x j) * |x j - x k|)) = _
    rw [abs_of_pos (sub_pos.mpr hkj), partial_fraction hi.1.ne' hi.2.ne hkj.ne']
    ring
  have hupper := single_gap_sum hd hk hk'
  have hother := inverse_endpoint_sum hd hk'
  change x 1 * (∑ j ∈ I, 1 / (x j - x k)) ≤ _ at hupper
  change x 1 * (∑ j ∈ I, 1 / (1 - x j)) ≤ _ at hother
  have hblock : 1 / x (k + 1) ≤ ∑ j ∈ I, 1 / x j := by
    apply single_le_sum (f := fun j ↦ 1 / x j) _ (show k + 1 ∈ I from mem_Ico.mpr ⟨le_rfl, hk1⟩)
    intro i hi; exact one_div_nonneg.mpr (sq_nonneg _)
  have hratio : 1 / (k + 1 : ℝ) ^ 2 ≤ x 1 * (1 / x (k + 1)) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hnext]
    have hh := unitNode_le_multiple d (k + 1)
    push_cast at hh
    linarith
  have hlow := (hratio.trans (mul_le_mul_of_nonneg_left hblock h1.le))
  have hlow' := mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hp.2.le)
  change (∑ j ∈ I, unitWeight d k j) ≤ 3 / 4 + π ^ 2 / 6 * x k - (1 - x k) / (k + 1 : ℝ) ^ 2
  rw [sum_congr rfl hf, sum_add_distrib, sum_sub_distrib]
  simp only [← mul_sum]
  simp only [div_eq_mul_inv, one_mul] at hlow' ⊢
  simp only [div_eq_mul_inv, one_mul] at hupper hother
  linarith only [hupper, mul_le_mul_of_nonneg_left hother hp.1.le, hlow']

private theorem sine_product_lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a + b ≤ π / 2) :
    (2 / π) * (a * b) ≤ sin a * sin b := by
  have htan (x : ℝ) (hx : 0 < x) (hx' : x < π / 2) : x * cos x ≤ sin x := by
    have ht := le_tan hx.le hx'
    rwa [tan_eq_sin_div_cos, le_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hx'⟩)] at ht
  have hsa := sin_nonneg_of_nonneg_of_le_pi ha.le (by linarith [pi_pos])
  have hsb := sin_nonneg_of_nonneg_of_le_pi hb.le (by linarith [pi_pos])
  have hw := mul_le_sin (add_nonneg ha.le hb.le) hs
  have hw' := mul_le_mul_of_nonneg_left hw (mul_nonneg ha.le hb.le)
  rw [sin_add] at hw'
  apply le_of_mul_le_mul_left (a := a + b) _ (add_pos ha hb)
  linarith only [hw', mul_le_mul_of_nonneg_left (htan a ha (by linarith)) (mul_nonneg hb.le hsb),
    mul_le_mul_of_nonneg_left (htan b hb (by linarith)) (mul_nonneg ha.le hsa)]

private theorem left_terms {d j k : ℕ} (hj : 0 < j) (hjk : j < k) (hk : 2 * k ≤ d) :
    let x := unitNode d
    x 1 / (x k - x j) ≤ (π / 2) * (1 / ((k : ℝ) ^ 2 - (j : ℝ) ^ 2)) ∧
    x 1 * (1 - x k) / x j ≤ 1 / (j : ℝ) ^ 2 := by
  let h := π / (2 * (d : ℝ))
  let J := (j : ℝ)
  let K := (k : ℝ)
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hh : 0 < h := by dsimp [h]; positivity
  have hJ : 0 < J := by dsimp [J]; exact_mod_cast hj
  have hJK : J < K := by dsimp [J, K]; exact_mod_cast hjk
  have hK : 0 < K := hJ.trans hJK
  have hKd : 2 * K ≤ d := by dsimp [K]; exact_mod_cast hk
  have hKh : 2 * K * h ≤ π / 2 := by
    dsimp [h]; rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hKd pi_pos.le]
  have hJh : J * h < K * h := mul_lt_mul_of_pos_right hJK hh
  have hKH : 0 < K * h := mul_pos hK hh
  have hJH : 0 < J * h := mul_pos hJ hh
  have hKh' : K * h < π / 2 := by linarith [pi_pos]
  have hJn := sin_pos_of_pos_of_lt_pi hJH (by linarith [pi_pos])
  have hKm := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hKh'⟩
  have hcos := strictAntiOn_cos.antitoneOn
      (show J * h ∈ Set.Icc 0 π from ⟨hJH.le, by linarith [pi_pos]⟩)
    (show K * h ∈ Set.Icc 0 π from ⟨hKH.le, by linarith [pi_pos]⟩) hJh.le
  have htan := le_tan hJH.le (hJh.trans hKh')
  rw [tan_eq_sin_div_cos,
    le_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hJh.trans hKh'⟩)] at htan
  have hx (i : ℕ) : unitNode d i = sin ((i : ℝ) * h) ^ 2 := by simp [unitNode, h, mul_div_assoc]
  dsimp only
  rw [hx 1, hx j, hx k, Nat.cast_one, one_mul]
  change sin h ^ 2 / (sin (K * h) ^ 2 - sin (J * h) ^ 2) ≤ (π / 2) * (1 / (K ^ 2 - J ^ 2)) ∧
    sin h ^ 2 * (1 - sin (K * h) ^ 2) / sin (J * h) ^ 2 ≤ 1 / J ^ 2
  have hbase : sin h ^ 2 ≤ h ^ 2 := sq_le_sq.mpr abs_sin_le_abs
  constructor
  · let a := (K - J) * h
    let b := (K + J) * h
    have ha : 0 < a := mul_pos (sub_pos.mpr hJK) hh
    have hb : 0 < b := mul_pos (add_pos hK hJ) hh
    have hab : a + b ≤ π / 2 := by dsimp [a, b]; linarith only [hKh]
    have hp := sine_product_lower ha hb hab
    have hgap : 0 < sin (K * h) ^ 2 - sin (J * h) ^ 2 := by
      apply sub_pos.mpr
      simpa only [J, K, h, mul_div_assoc] using sin_sq_mono (d := d) hjk (by omega)
    have hsq : 0 < K ^ 2 - J ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hJK hJ.le (by decide))
    rw [show π / 2 * (1 / (K ^ 2 - J ^ 2)) = (π / 2) / (K ^ 2 - J ^ 2) by ring,
      div_le_div_iff₀ hgap hsq]
    rw [sin_sq_sub_sin_sq, ← add_mul, ← sub_mul]
    change sin h ^ 2 * (K ^ 2 - J ^ 2) ≤ π / 2 * (sin a * sin b)
    dsimp only [a, b] at hp ⊢
    calc
      _ ≤ h ^ 2 * (K ^ 2 - J ^ 2) := mul_le_mul_of_nonneg_right hbase hsq.le
      _ = π / 2 * ((2 / π) * (((K - J) * h) * ((K + J) * h))) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  · rw [show 1 - sin (K * h) ^ 2 = cos (K * h) ^ 2 by linarith [sin_sq_add_cos_sq (K * h)]]
    rw [div_le_div_iff₀ (sq_pos_of_pos hJn) (sq_pos_of_pos hJ)]
    have hshort : (J * h) * cos (K * h) ≤ sin (J * h) :=
      (mul_le_mul_of_nonneg_left hcos hJH.le).trans htan
    linarith only [pow_le_pow_left₀ (mul_nonneg hJH.le hKm.le) hshort 2,
      mul_le_mul_of_nonneg_right hbase (mul_nonneg (sq_nonneg (cos (K * h))) (sq_nonneg J))]

/-- Pointwise comparison with the finite-sum left majorant. -/
theorem left_weight_le {d j k : ℕ} (hj : 0 < j) (hjk : j < k) (hk : 2 * k ≤ d) :
    unitWeight d k j ≤ leftWeight k j := by
  let x := unitNode d
  have h1 : 0 ≤ x 1 := sq_nonneg _
  have hi : 0 < x j ∧ x j < 1 := sin_sq_bounds hj (by omega)
  have hki : 0 < x k := (sin_sq_bounds (d := d) (i := k) (by omega) (by omega)).1
  have hkj : x j < x k := sin_sq_mono hjk (by omega)
  have hp := partial_fraction hi.1.ne' hi.2.ne hkj.ne
  change x 1 * (x k * (1 - x k) / (x j * (1 - x j) * |x j - x k|)) ≤ _
  rw [abs_of_neg (sub_neg.mpr hkj), mul_neg, div_neg, mul_neg]
  obtain ⟨hgap, hnode⟩ := left_terms hj hjk hk
  change x 1 / (x k - x j) ≤ _ at hgap
  change x 1 * (1 - x k) / x j ≤ _ at hnode
  rw [hp, show x j - x k = -(x k - x j) by ring, div_neg]
  have hn : 0 ≤ x 1 * (x k / (1 - x j)) :=
    mul_nonneg h1 (div_nonneg hki.le (sub_nonneg.mpr hi.2.le))
  unfold leftWeight
  simp only [div_eq_mul_inv, one_mul] at hgap hnode hn ⊢
  linarith only [hgap, hnode, hn]

private theorem half_node_bound {d k : ℕ} (hd : 7 ≤ d) (hk : 0 < k) (hhalf : 2 * k ≤ d) :
    unitNode d k ≤ if k = 1 then 51 / 1000 else if k = 2 then 202 / 1000
      else if k = 3 then 4 / 10 else 1 / 2 := by
  have hd' : (7 : ℝ) ≤ d := by exact_mod_cast hd
  have hkd : 2 * (k : ℝ) ≤ d := by exact_mod_cast hhalf
  let θ := (k : ℝ) * π / (2 * d)
  have h0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hπ : θ ≤ π / 4 := by
    dsimp [θ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hkd pi_pos.le]
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have h7 : θ ≤ k * π / 14 := by
    dsimp [θ]; apply div_le_div_of_nonneg_left (by positivity) (by norm_num); linarith
  change sin θ ^ 2 ≤ _
  split_ifs with h1 h2 h3
  · subst k; norm_num at h7
    have ht : θ ≤ 225 / 1000 := by linarith [pi_lt_d6]
    linarith [pow_le_pow_left₀ hs ((Real.sin_le h0).trans ht) 2]
  · subst k; norm_num at h7
    have ht : θ ≤ 449 / 1000 := by linarith [pi_lt_d6]
    linarith [pow_le_pow_left₀ hs ((Real.sin_le h0).trans ht) 2]
  · subst k; norm_num at h7
    have hsin := strictMonoOn_sin.monotoneOn (show θ ∈ Set.Icc (-(π / 2)) (π / 2) from
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
      (show 3 * π / 14 ∈ Set.Icc (-(π / 2)) (π / 2) from
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩) (by linarith : θ ≤ 3 * π / 14)
    have hh := sinc_mul (by positivity : 0 ≤ π / 14) (by linarith [pi_pos] : π / 14 ≤ π / 6)
      (by linarith [pi_pos] : π / 6 ≤ π)
    rw [sin_pi_div_six] at hh
    have he : (1 / 5 : ℝ) ≤ sin (π / 14) := by
      apply le_of_mul_le_mul_left (a := π) _ pi_pos
      linarith only [hh, pi_pos]
    apply (pow_le_pow_left₀ hs hsin 2).trans
    rw [sin_sq_eq, show 2 * (3 * π / 14) = π / 2 - π / 14 by ring, cos_pi_div_two_sub]
    linarith
  · rw [sin_sq_eq]
    have hθ := cos_nonneg_of_mem_Icc (show 2 * θ ∈ Set.Icc (-(π / 2)) (π / 2) from
      ⟨by linarith [pi_pos], by linarith⟩)
    linarith

/-- The one-sided cross bound for the right half of a moment sum. -/
theorem right_comparison {d k : ℕ} (hd : 7 ≤ d) (hk : 0 < k) (hhalf : 2 * k ≤ d) :
    (261 / 1000) * ∑ j ∈ Ico (k + 1) d, unitWeight d k j <
      if k = 1 then 156 / 1000 else if k = 2 then 260 / 1000
      else if k = 3 then 358 / 1000 else 411 / 1000 :=
  (mul_le_mul_of_nonneg_left (right_weight_sum hd hk hhalf) (by norm_num)).trans_lt
    (right_bound k (half_node_bound hd hk hhalf))

private theorem first_left_weight {d : ℕ} (hd : 7 ≤ d) : unitWeight d 2 1 ≤ 4 / 3 := by
  let h := π / (2 * (d : ℝ))
  let x := cos (2 * h)
  have hd' : (7 : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 0 < h := by dsimp [h]; positivity
  have hθ : 2 * h < π / 2 := by
    dsimp [h]; rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  have hx : 0 < x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ⟩
  have hx' : x < 1 := by
    have h := strictAntiOn_cos (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
      (show 2 * h ∈ Set.Icc 0 π from ⟨by linarith, by linarith [pi_pos]⟩) (by linarith : 0 < 2 * h)
    simpa [x] using h
  have h1 : unitNode d 1 = (1 - x) / 2 := by simp [unitNode, h, x, sin_sq_eq]
  have h2 : unitNode d 2 = 1 - x ^ 2 := by
    change sin ((2 : ℕ) * π / (2 * d)) ^ 2 = _
    push_cast
    rw [mul_div_assoc]
    exact (eq_sub_of_add_eq (sin_sq_add_cos_sq (2 * h)))
  have hgap : 0 < (1 - x ^ 2) - (1 - x) / 2 := by
    nlinarith [mul_pos (sub_pos.mpr hx') (by linarith : 0 < 1 + 2 * x)]
  dsimp only [unitWeight]
  rw [h1, h2, abs_of_neg (by linarith)]
  have he : (1 - x) / 2 * ((1 - x ^ 2) * (1 - (1 - x ^ 2))
      / ((1 - x) / 2 * (1 - (1 - x) / 2) * -((1 - x) / 2 - (1 - x ^ 2)))) =
      4 * x ^ 2 / (1 + 2 * x) := by
    set a := (1 - x) / 2
    set b := 1 - x ^ 2
    have ha : a ≠ 0 := by dsimp [a]; linarith
    have ha' : 1 - a ≠ 0 := by dsimp [a]; linarith
    have hab : a - b ≠ 0 := by change 0 < b - a at hgap; linarith
    have hx2 : 1 + 2 * x ≠ 0 := by linarith
    field_simp [ha, ha', hab, hx2]
    dsimp [a, b]
    ring
  rw [he, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx'.le) (by linarith : 0 ≤ 3 * x + 1)]

def leftAllowance (k : ℕ) : ℝ :=
  if k = 1 then 0 else if k = 2 then 255 / 1000 else if k = 3 then 363 / 1000 else 414 / 1000

def rightAllowance (k : ℕ) : ℝ :=
  if k = 1 then 156 / 1000 else if k = 2 then 260 / 1000
  else if k = 3 then 358 / 1000 else 411 / 1000

theorem left_comparison {d k : ℕ} (hd : 7 ≤ d) (hk : 0 < k) (hhalf : 2 * k ≤ d) :
    ∑ j ∈ Ico 1 k, crossBound j * unitWeight d k j ≤ leftAllowance k := by
  by_cases h1 : k = 1
  · subst k; simp [leftAllowance]
  by_cases h2 : k = 2
  · subst k
    have h := mul_le_mul_of_nonneg_left (first_left_weight hd)
      (by norm_num [crossBound] : 0 ≤ crossBound 1)
    have hb := small_left_bounds.1.le
    norm_num [leftAllowance, sum_Ico_succ_top]; linarith only [h, hb]
  apply le_trans (sum_le_sum (g := fun j ↦ crossBound j * leftWeight k j) (fun j hj ↦
    mul_le_mul_of_nonneg_left (left_weight_le (mem_Ico.mp hj).1 (mem_Ico.mp hj).2 hhalf)
      (by unfold crossBound; split_ifs <;> norm_num)))
  by_cases h3 : k = 3
  · subst k; exact small_left_bounds.2.le
  · simpa [leftAllowance, h1, h2, h3] using weighted_left_tail (k := k) (by omega)

theorem unitWeight_reflect {d j k : ℕ} (hd : 0 < d) (hj : j ≤ d) (hk : k ≤ d) :
    unitWeight d (d - k) (d - j) = unitWeight d k j := by
  dsimp only [unitWeight]
  have hx (i : ℕ) (hi : i ≤ d) : unitNode d (d - i) = 1 - unitNode d i := one_sub_sin_sq hd hi
  rw [hx _ hk, hx _ hj]
  simp only [sub_sub_cancel]
  rw [show 1 - unitNode d j - (1 - unitNode d k) = -(unitNode d j - unitNode d k) by ring, abs_neg]
  ring

end
end ApproxDegOr.PairedMoments
