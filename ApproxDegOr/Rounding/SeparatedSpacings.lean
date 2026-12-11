import ApproxDegOr.Rounding.CardinalMoments
import ApproxDegOr.Rounding.MomentBounds

/-! # Reciprocal spacings of the separated Chebyshev extrema -/

namespace ApproxDegOr.PairedMoments
open Finset Real
noncomputable section

/-- The tangent inequality at half the angle gives the comparison without a series expansion. -/
theorem sin_sq_ge_sq_mul_cos {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 2) :
    x ^ 2 * cos x ≤ sin x ^ 2 := by
  let y := x / 2
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hy' : y < π / 2 := by dsimp [y]; linarith [pi_pos]
  have hc := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hy'⟩
  have ht := le_tan hy hy'
  rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
  have h2 : x = 2 * y := by dsimp [y]; ring
  have hs : x * (1 + cos x) ≤ 2 * sin x := by
    conv_lhs => rw [h2, cos_two_mul]
    conv_rhs => rw [h2, sin_two_mul]
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr ht)]
  have hnon := mul_nonneg hx (show 0 ≤ 1 + cos x by linarith [neg_one_le_cos x])
  have h := pow_le_pow_left₀ hnon hs 2
  nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (1 - cos x))]

private lemma half_data {m : ℕ} (j : Fin m) :
    let d := (m : ℝ) + 1
    let k := (j.val : ℝ) + 1
    let M := (min (j.val + 1) (m - j.val) : ℕ)
    let θ := (M : ℝ) * π / d
    0 < (M : ℝ) ∧ 0 ≤ θ ∧ θ ≤ π / 2 ∧
      |cos (k * π / d)| = cos θ ∧ sin (k * π / d) ^ 2 = sin θ ^ 2 := by
  dsimp only
  have hi := j.isLt
  have hd : (0 : ℝ) < m + 1 := by positivity
  have hM : 0 < min (j.val + 1) (m - j.val) := by omega
  have hn : 0 ≤ ((min (j.val + 1) (m - j.val) : ℕ) : ℝ) * π / (m + 1) := by positivity
  have hu : ((min (j.val + 1) (m - j.val) : ℕ) : ℝ) * π / (m + 1) ≤ π / 2 := by
    rw [div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)]
    have hh : 2 * ((min (j.val + 1) (m - j.val) : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
      exact_mod_cast (show 2 * min (j.val + 1) (m - j.val) ≤ m + 1 by omega)
    nlinarith [mul_le_mul_of_nonneg_right hh pi_pos.le]
  have hc := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hu⟩
  refine ⟨by exact_mod_cast hM, hn, hu, ?_⟩
  rcases le_total (j.val + 1) (m - j.val) with h | h
  · rw [min_eq_left h] at *
    push_cast at *
    exact ⟨abs_of_nonneg hc, rfl⟩
  · rw [min_eq_right h] at *
    have he : ((j.val : ℝ) + 1) * π / (m + 1) = π - ((m - j.val : ℕ) : ℝ) * π / (m + 1) := by
      rw [Nat.cast_sub j.isLt.le]; field_simp; ring
    rw [he, cos_pi_sub, abs_neg, abs_of_nonneg hc, sin_pi_sub]
    exact ⟨rfl, rfl⟩

set_option maxHeartbeats 550000 in
-- Clearing denominators in the fourth-power estimate dominates the elaboration time.
/-- The `O(1/M²)` bounds in the middle of the grid, with grid units throughout. -/
theorem reciprocal_size {n m : ℕ} (hn : (0 : ℝ) < n - 1) (hs : 1 ≤ sNode n (m + 1) 1)
    (hinj : Function.Injective (targets n m)) (j : Fin m) :
    let M := min (j.val + 1) (m - j.val)
    |reciprocalSum (targets n m) j| ≤ 3 / (4 * (M : ℝ) ^ 2) ∧
    reciprocalSquares (targets n m) j ≤ 203 / (100 * (M : ℝ) ^ 2) := by
  let N := (n : ℝ) - 1
  let d := (m : ℝ) + 1
  let M := ((min (j.val + 1) (m - j.val) : ℕ) : ℝ)
  let θ := M * π / d
  let φ := ((j.val : ℝ) + 1) * π / d
  let h := π / (2 * d)
  let s := targets n m
  let v := s j * (N - s j)
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨hM, hθ0, hθπ, hcos, hsin⟩ := half_data j
  change 0 < M at hM
  change 0 ≤ θ at hθ0
  change θ ≤ π / 2 at hθπ
  change |cos φ| = cos θ at hcos
  change sin φ ^ 2 = sin θ ^ 2 at hsin
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hh' : 1 ≤ N * h ^ 2 := by
    rw [sNode_sine] at hs
    have hθ : sin h ^ 2 ≤ h ^ 2 := by
      apply sq_le_sq.mpr
      rw [abs_of_nonneg hh]
      exact (abs_sin_le_abs (x := h)).trans_eq (abs_of_nonneg hh)
    apply hs.trans
    simpa [N, h, d] using mul_le_mul_of_nonneg_left hθ hn.le
  have hv : 4 * v = N ^ 2 * sin θ ^ 2 := by
    dsimp [v, s, targets, sNode]
    simp only [Nat.cast_add, Nat.cast_one]
    change 4 * (N / 2 * (1 - cos φ) * (N - N / 2 * (1 - cos φ))) = _
    rw [← hsin]
    linear_combination - N ^ 2 * sin_sq_add_cos_sq φ
  have hA : |N - 2 * s j| = N * cos θ := by
    have e : N - 2 * s j = N * cos φ := by simp [s, targets, sNode, N, φ, d]; ring
    rw [e, abs_mul, abs_of_pos hn, hcos]
  obtain ⟨_, _, H⟩ := chebyshev_reciprocal_geometry hn hinj
  obtain ⟨_, hu, hV, _⟩ := H j
  change 4 * v * reciprocalSum s j = -3 * (N - 2 * s j) at hu
  change 3 * v * reciprocalSquares s j ≤ d ^ 2 at hV
  have hθrel : θ = 2 * M * h := by dsimp [θ, h]; field_simp
  have hcos0 : 0 ≤ cos θ := by rw [← hcos]; exact abs_nonneg _
  have hv0 : 0 < v := by
    have hθpos : 0 < θ := by dsimp [θ]; positivity
    have hsinpos := sin_pos_of_pos_of_lt_pi hθpos (by linarith [pi_pos])
    nlinarith [mul_pos (sq_pos_of_pos hn) (sq_pos_of_pos hsinpos)]
  have huAbs := congrArg abs hu
  norm_num only [abs_mul, abs_of_pos hv0, abs_neg, hA, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos (by norm_num : (0 : ℝ) < 3)] at huAbs
  have hθsq := sin_sq_ge_sq_mul_cos hθ0 hθπ
  have hNlower : 4 * d ^ 2 ≤ N * π ^ 2 := by
    change 1 ≤ N * (π / (2 * d)) ^ 2 at hh'
    field_simp [hd.ne'] at hh'
    linarith
  have hδ : 2 * M / d ≤ sin θ := by
    convert (mul_le_sin hθ0 hθπ) using 1
    dsimp [θ]; field_simp
  refine ⟨?_, ?_⟩
  · change |reciprocalSum s j| ≤ 3 / (4 * M ^ 2)
    rw [le_div_iff₀ (by positivity)]
    have hgeom : 4 * M ^ 2 * cos θ ≤ N * sin θ ^ 2 := calc
      _ ≤ (4 * M ^ 2 * cos θ) * (N * h ^ 2) := le_mul_of_one_le_right (by positivity) hh'
      _ = N * (θ ^ 2 * cos θ) := by rw [hθrel]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hθsq hn.le
    apply le_of_mul_le_mul_left (a := 4 * v) _ (by positivity)
    linarith only [hv, mul_le_mul_of_nonneg_left hgeom hn.le,
      congrArg (· * (4 * M ^ 2)) huAbs]
  · change reciprocalSquares s j ≤ 203 / (100 * M ^ 2)
    rw [le_div_iff₀ (by positivity)]
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * M / d) hδ 2
    field_simp [hd.ne'] at h1
    have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * d ^ 2) hNlower 2
    have hπ : π ^ 4 < 48 * (203 / 100 : ℝ) := by
      have := pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 4
      linarith
    have hgeom : 100 * M ^ 2 * d ^ 2 ≤ 203 * 3 * v := by
      have e1 : 4 * M ^ 2 ≤ sin θ ^ 2 * d ^ 2 := by nlinarith only [h1]
      have e2 : 16 * d ^ 4 ≤ N ^ 2 * π ^ 4 := by nlinarith only [h2]
      have e3 := mul_le_mul e1 e2 (by positivity) (by positivity : 0 ≤ sin θ ^ 2 * d ^ 2)
      apply le_of_mul_le_mul_left (a := d ^ 2) _ (by positivity)
      linarith only [congrArg (· * d ^ 2) hv,
        mul_le_mul_of_nonneg_right hπ.le (by positivity : 0 ≤ N ^ 2 * sin θ ^ 2 * d ^ 2), e3]
    apply le_of_mul_le_mul_left (a := 3 * v) _ (by positivity)
    linarith only [hgeom, mul_le_mul_of_nonneg_right hV (by positivity : 0 ≤ 100 * M ^ 2)]

private theorem three_sine {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ π / 14) :
    279 / 100 * sin h ≤ sin (3 * h) := by
  have hs0 := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hs1 : sin h ≤ 225 / 1000 := by linarith [Real.sin_le h0, pi_lt_d4]
  have hs2 := pow_le_pow_left₀ hs0 hs1 2
  rw [sin_three_mul]
  nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs2)]

private theorem far_sine {M d : ℕ} (hM : 3 ≤ M) (hd : 2 * M ≤ d) :
    (6 * (M : ℝ) / 5) * sin (π / (2 * d)) ≤ sin (((2 * M - 1 : ℕ) : ℝ) * π / (2 * d)) := by
  let h := π / (2 * (d : ℝ))
  let H := π / (4 * (M : ℝ))
  let q := 2 * (M : ℝ) - 1
  have hM' : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hd' : 2 * (M : ℝ) ≤ d := by exact_mod_cast hd
  have hH : 0 < H := by dsimp [H]; positivity
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hHπ : H ≤ π / 12 := by
    dsimp [H]; gcongr; linarith
  have hhH : h ≤ H := by
    dsimp [h, H]; apply div_le_div_of_nonneg_left pi_pos.le (by positivity); linarith
  have hq : 0 < q := by dsimp [q]; linarith
  have hqH : q * H = π / 2 - H := by dsimp [q, H]; field_simp; ring
  have hcos : (19 / 20 : ℝ) ≤ cos H := by
    have h' := one_sub_cos_le H
    have hH1 : H ≤ 263 / 1000 := by linarith [pi_lt_d4]
    nlinarith [pow_le_pow_left₀ hH.le hH1 2]
  have hsin : H * (6 * (M : ℝ) / 5) ≤ sin (q * H) := by
    rw [hqH, sin_pi_div_two_sub]
    have hmul : H * (6 * (M : ℝ) / 5) = 3 * π / 10 := by dsimp [H]; field_simp; ring
    linarith [pi_lt_d4]
  have hc := sinc_mul (mul_nonneg hq.le hh)
    (mul_le_mul_of_nonneg_left hhH hq.le) (by rw [hqH]; linarith [pi_pos])
  have hshort : h * sin (q * H) ≤ H * sin (q * h) := by
    apply le_of_mul_le_mul_left (a := q) _ hq
    linarith only [hc]
  have hcast : ((2 * M - 1 : ℕ) : ℝ) = q := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  rw [hcast, mul_div_assoc q]
  change 6 * (M : ℝ) / 5 * sin h ≤ sin (q * h)
  calc
    _ ≤ 6 * (M : ℝ) / 5 * h := mul_le_mul_of_nonneg_left (Real.sin_le hh) (by positivity)
    _ ≤ _ := by
      apply le_of_mul_le_mul_left (a := H) _ hH
      linarith only [mul_le_mul_of_nonneg_right hsin hh, hshort]

private theorem interior_step_bound {n d p M : ℕ} (hd : 7 ≤ d) (hn : 2 ≤ n)
    (hs : 1 ≤ sNode n d 1) (hp : 1 ≤ p) (hpd : p + 1 < d)
    (hM : 1 ≤ M) (hMd : 2 * M ≤ d) (hb : M ≤ p + 1) (hb' : p + M ≤ d) :
    gapBound M ≤ sNode n d (p + 1) - sNode n d p := by
  let h := π / (2 * (d : ℝ))
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hhπ : h ≤ π / 14 := by
    have hd' : (7 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [h]; gcongr; linarith
  have hsin := sin_nonneg_of_nonneg_of_le_pi hh (by linarith [pi_pos])
  have hN : (0 : ℝ) ≤ n - 1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  rw [sNode_sine] at hs
  simp only [Nat.cast_one, one_mul] at hs
  have hsmall : gapBound M * sin h ≤ sin ((2 * (p : ℝ) + 1) * π / (2 * d)) := by
    by_cases h2 : M ≤ 2
    · rw [gapBound, if_pos h2]; apply (three_sine hh hhπ).trans
      have h3 := sin_endpoint_ge (d := d) (a := 3) (q := 2 * p + 1) (by omega) (by omega) (by omega)
      simpa [h, mul_div_assoc] using h3
    · rw [gapBound, if_neg h2]; apply (far_sine (by omega : 3 ≤ M) hMd).trans
      have h3 := sin_endpoint_ge (d := d) (a := 2 * M - 1) (q := 2 * p + 1)
        (by omega) (by omega) (by omega)
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h3
  have hg : 0 ≤ gapBound M := by unfold gapBound; split_ifs <;> positivity
  rw [sNode_step]
  calc
    _ ≤ gapBound M * (((n : ℝ) - 1) * sin h ^ 2) := le_mul_of_one_le_right hg hs
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hsmall (mul_nonneg hN hsin)]

/-- Lower bound on every interior spacing as a function of the nearer endpoint rank. -/
theorem interior_distance {n m : ℕ} (hd : 7 ≤ m + 1) (hn : 2 ≤ n)
    (hs : 1 ≤ sNode n (m + 1) 1) {i j : Fin m} (hij : i ≠ j) :
    gapBound (min (j.val + 1) (m - j.val)) ≤ |targets n m j - targets n m i| := by
  let s := sNode n (m + 1)
  have hstep (k : ℕ) (hk : k < m + 1) : s k < s (k + 1) := by
    have h := first_le_step (n := n) (by omega) hk
    change s 1 ≤ s (k + 1) - s k at h
    change 1 ≤ s 1 at hs
    linarith
  have hmono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m + 1) : s a ≤ s b := by
    rcases eq_or_lt_of_le hab with rfl | h
    · exact le_rfl
    · exact (chain_lt hstep h hb).le
  let M := min (j.val + 1) (m - j.val)
  have hi := i.isLt
  have hj := j.isLt
  have hm : 1 ≤ M := by dsimp [M]; omega
  have hmd : 2 * M ≤ m + 1 := by dsimp [M]; omega
  have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  change gapBound M ≤ |s (j.val + 1) - s (i.val + 1)|
  rcases lt_or_gt_of_ne hne with h | h
  · have hb := interior_step_bound hd hn hs (p := j.val) (by omega) (by omega) hm hmd
      (show M ≤ j.val + 1 from min_le_left ..) (by dsimp [M]; omega)
    have hl := hmono (show i.val + 1 ≤ j.val by omega) (by omega)
    exact (hb.trans (sub_le_sub_left hl _)).trans (le_abs_self _)
  · have hb := interior_step_bound hd hn hs (p := j.val + 1) (by omega) (by omega) hm hmd
      (by dsimp [M]; omega) (by dsimp [M]; omega)
    have hr := hmono (show j.val + 1 + 1 ≤ i.val + 1 by omega) (by omega)
    rw [abs_sub_comm]
    exact (hb.trans (sub_le_sub_right hr _)).trans (le_abs_self _)

end
end ApproxDegOr.PairedMoments
