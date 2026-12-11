import ApproxDegOr.Rounding.TwoSidedSum

set_option linter.style.header false

/-!
# Toward the sharpened sum bounds (`prop:sharpthreshold`, part (i))

`prop:sharpthreshold` sharpens `T_k^+ ≤ d²` (from `TwoSidedSum`/`QkBound`) to
`T_k^+ ≤ d²/3` by an exact two-step cotangent telescope resting on the fact that
`sin(qh)` is minimized at the endpoints of an interval symmetric about `d`.

This file formalizes part (i) in full:

* `sin_endpoint_ge` — `sin(a·π/2d) ≤ sin(q·π/2d)` whenever `a ≤ q` and
  `q + a ≤ 2d` (the endpoint minimization);
* `tk_plus_term_le` — the resulting per-term bound
  `1/(ξ_i - ξ_k) ≤ (cot((i-k)h) - cot((i-k+2)h))/sin(2h)`;
* `step2_telescope` — the step-two telescope
  `∑_{r=1}^{m-1}(f r - f(r+2)) = f 1 + f 2 - f m - f(m+1)`;
* `cot_sub_tan` — `cot x - tan x = 2 cot(2x)`;
* `cot_endpoints_ge` — `cot((d-k)h) + cot((d-k+1)h) ≥ tan h`;
* `nine_cos_le` — the closing inequality `9cos(π/d) ≤ (d sin(π/d))²`
  (finite `d = 3..6`, cubic-`sin` bound for `d ≥ 7`);
* `tk_plus_sharp` — the sharpened one-sided sum bound
  `T_k^+ = ∑_{i=k+1}^{d-1}(ξ_i - ξ_k)^{-1} ≤ d²/3`, assembling the telescope to
  `3cos(π/d)/sin²(π/d) ≤ d²/3`.

For part (ii) (`Q_k^+ < 0.7 d²`), the case `k ≤ d/2` is `Qk_plus_sharp_half`
(`Q_k^+ ≤ (2/3) d²`, from `tk_plus_sharp` and `ξ_k ≤ 1/2` via the Step-3 partial
fractions of `Qk_plus_lt`).  The complementary case `k > d/2` rests on the paper's
`z`-bracket bound whose maximum over `z ∈ (0,π/4]` is attained at an endpoint by a
numerically-verified unimodality claim (companion script); that is not formalized.
-/

namespace ApproxDegOr

open Real Finset

/-- Sine is minimized at the endpoints of an interval symmetric about `d`:
for `a ≤ q` with `q + a ≤ 2d`, `sin(a·π/2d) ≤ sin(q·π/2d)`. -/
lemma sin_endpoint_ge {d a q : ℕ} (hd : 0 < d) (haq : a ≤ q) (hq : q + a ≤ 2 * d) :
    Real.sin (a * Real.pi / (2 * d)) ≤ Real.sin (q * Real.pi / (2 * d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hpi := Real.pi_pos
  have hac : (a : ℝ) ≤ d := by exact_mod_cast (by omega : a ≤ d)
  have haqc : (a : ℝ) ≤ q := by exact_mod_cast haq
  have hnn : ∀ m : ℕ, (0 : ℝ) ≤ (m : ℝ) * Real.pi / (2 * d) := fun m => by positivity
  have hb1 : -(Real.pi / 2) ≤ (a : ℝ) * Real.pi / (2 * d) := by linarith [hnn a]
  have hb2 : (a : ℝ) * Real.pi / (2 * d) ≤ Real.pi / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [hpi, hac]
  rcases le_or_gt ((q : ℝ) * Real.pi / (2 * d)) (Real.pi / 2) with hqle | hqgt
  · refine Real.strictMonoOn_sin.monotoneOn ⟨hb1, hb2⟩ ⟨by linarith [hnn q], hqle⟩ ?_
    rw [div_le_div_iff_of_pos_right (by positivity)]; nlinarith [hpi, haqc]
  · have hqd : (d : ℝ) < q := by rw [lt_div_iff₀ (by positivity)] at hqgt; nlinarith [hpi, hqgt]
    rw [show (q : ℝ) * Real.pi / (2 * d) = Real.pi - ((2 * d - q : ℕ) : ℝ) * Real.pi / (2 * d)
      from by rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring, Real.sin_pi_sub]
    have hrq : ((2 * d - q : ℕ) : ℝ) = 2 * d - q := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    refine Real.strictMonoOn_sin.monotoneOn ⟨hb1, hb2⟩ ⟨by linarith [hnn (2 * d - q)], ?_⟩ ?_
    · rw [hrq, div_le_iff₀ (by positivity)]; nlinarith [hpi, hqd]
    · rw [hrq, div_le_div_iff_of_pos_right (by positivity)]
      have : (q : ℝ) + a ≤ 2 * d := by exact_mod_cast hq
      nlinarith [hpi, this]

/-- Per-term bound for the sharpened `T_k^+`: with `r = i-k`,
`1/(ξ_i-ξ_k) ≤ (cot(rh) - cot((r+2)h))/sin(2h)` (`h = π/2d`), the step-2
telescoping term. -/
lemma tk_plus_term_le {d k i : ℕ} (hd : 0 < d) (hk0 : 0 < k) (hki : k < i) (hid : i < d) :
    1 / (Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
      ≤ (Real.cot ((i - k : ℕ) * Real.pi / (2 * d))
          - Real.cot ((i - k + 2 : ℕ) * Real.pi / (2 * d))) / Real.sin (2 * Real.pi / (2 * d)) := by
  have hr : Real.sin ((i - k : ℕ) * Real.pi / (2 * d)) ≠ 0 :=
    ne_of_gt (sin_rθ_pos (by omega) (by omega))
  have hr2 : Real.sin ((i - k + 2 : ℕ) * Real.pi / (2 * d)) ≠ 0 :=
    ne_of_gt (sin_rθ_pos (by omega) (by omega))
  have hik : Real.sin ((i + k : ℕ) * Real.pi / (2 * d)) ≠ 0 :=
    ne_of_gt (sin_rθ_pos (by omega) (by omega))
  -- ξ_i - ξ_k = sin(rh) sin((i+k)h) ≥ sin(rh) sin((r+2)h) > 0
  have hfac : Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2
      = Real.sin ((i - k : ℕ) * Real.pi / (2 * d)) * Real.sin ((i + k : ℕ) * Real.pi / (2 * d)) := by
    rw [ApproxDegOr.sin_sq_sub_sin_sq]
    congr 2 <;> [rw [Nat.cast_sub (by omega)]; skip] <;> push_cast <;> ring
  have hrpos : 0 < Real.sin ((i - k : ℕ) * Real.pi / (2 * d)) := sin_rθ_pos (by omega) (by omega)
  have hr2pos : 0 < Real.sin ((i - k + 2 : ℕ) * Real.pi / (2 * d)) := sin_rθ_pos (by omega) (by omega)
  have hendp : Real.sin ((i - k + 2 : ℕ) * Real.pi / (2 * d))
      ≤ Real.sin ((i + k : ℕ) * Real.pi / (2 * d)) :=
    sin_endpoint_ge hd (by omega) (by omega)
  have hge : Real.sin ((i - k : ℕ) * Real.pi / (2 * d)) * Real.sin ((i - k + 2 : ℕ) * Real.pi / (2 * d))
      ≤ Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2 := by
    rw [hfac]; exact mul_le_mul_of_nonneg_left hendp hrpos.le
  have hpos : 0 < Real.sin ((i - k : ℕ) * Real.pi / (2 * d))
      * Real.sin ((i - k + 2 : ℕ) * Real.pi / (2 * d)) := mul_pos hrpos hr2pos
  -- cot(rh) - cot((r+2)h) = sin(2h)/(sin(rh) sin((r+2)h))
  have hcs := ApproxDegOr.cot_sub_cot hr hr2
  have hang : ((i - k + 2 : ℕ) : ℝ) * Real.pi / (2 * d) - ((i - k : ℕ) : ℝ) * Real.pi / (2 * d)
      = 2 * Real.pi / (2 * d) := by rw [Nat.cast_add, Nat.cast_ofNat]; ring
  rw [hang] at hcs
  have h2h : Real.sin (2 * Real.pi / (2 * d)) ≠ 0 := by
    have hh := sin_rθ_pos (d := d) (r := 2) (by norm_num) (by omega)
    rw [show ((2 : ℕ) : ℝ) = 2 from by norm_num] at hh; exact ne_of_gt hh
  calc 1 / (Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
      ≤ 1 / (Real.sin ((i - k : ℕ) * Real.pi / (2 * d))
          * Real.sin ((i - k + 2 : ℕ) * Real.pi / (2 * d))) := one_div_le_one_div_of_le hpos hge
    _ = (Real.cot ((i - k : ℕ) * Real.pi / (2 * d))
          - Real.cot ((i - k + 2 : ℕ) * Real.pi / (2 * d))) / Real.sin (2 * Real.pi / (2 * d)) := by
        rw [hcs, div_right_comm, div_self h2h]

/-- Step-two telescope: `∑_{r=1}^{m-1} (f r - f (r+2)) = f 1 + f 2 - f m - f (m+1)`. -/
lemma step2_telescope (f : ℕ → ℝ) {m : ℕ} (hm : 2 ≤ m) :
    ∑ r ∈ Ico 1 m, (f r - f (r + 2)) = f 1 + f 2 - f m - f (m + 1) := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have : n = 1 := by omega
      subst this
      rw [show Ico 1 (1 + 1) = {1} from by decide, Finset.sum_singleton]; ring
    · rw [Finset.sum_Ico_succ_top (by omega), ih hn]; ring



lemma cot_sub_tan {x : ℝ} (hs : Real.sin x ≠ 0) (hc : Real.cos x ≠ 0) :
    Real.cot x - Real.tan x = 2 * Real.cot (2 * x) := by
  have h2 : Real.sin (2 * x) ≠ 0 := by
    rw [Real.sin_two_mul]; exact mul_ne_zero (mul_ne_zero two_ne_zero hs) hc
  rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin,
    Real.sin_two_mul, Real.cos_two_mul]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq x]



/-- `9 cos(π/d) ≤ (d sin(π/d))²` for `d ≥ 3` (the closing inequality for
`3cos(π/d)/sin²(π/d) ≤ d²/3`). -/
lemma nine_cos_le {d : ℕ} (hd : 3 ≤ d) :
    9 * Real.cos (Real.pi / d) ≤ (d : ℝ) ^ 2 * Real.sin (Real.pi / d) ^ 2 := by
  have hs3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hs2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hs5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hn3 := Real.sqrt_nonneg 3
  have hn2 := Real.sqrt_nonneg 2
  have hn5 := Real.sqrt_nonneg 5
  rcases le_or_gt d 6 with h6 | h7
  · interval_cases d
    · rw [show ((3:ℕ):ℝ) = 3 by norm_num, Real.cos_pi_div_three, Real.sin_pi_div_three]; nlinarith [hs3]
    · rw [show ((4:ℕ):ℝ) = 4 by norm_num, Real.cos_pi_div_four, Real.sin_pi_div_four]; nlinarith [hs2]
    · rw [show ((5:ℕ):ℝ) = 5 by norm_num, Real.cos_pi_div_five]
      have hsin5 : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := by
        have := Real.sin_sq_add_cos_sq (Real.pi / 5)
        rw [Real.cos_pi_div_five] at this; nlinarith [hs5, this]
      rw [hsin5]; nlinarith [hs5, hn5]
    · rw [show ((6:ℕ):ℝ) = 6 by norm_num, Real.cos_pi_div_six, Real.sin_pi_div_six]; nlinarith [hs3]
  · -- d ≥ 7
    have hd0 : (0:ℝ) < d := by positivity
    have hd7 : (7:ℝ) ≤ d := by exact_mod_cast (show 7 ≤ d by omega)
    have hcubic : Real.pi / d - (Real.pi / d) ^ 3 / 6 < Real.sin (Real.pi / d) :=
      Real.sin_gt_sub_cube (by positivity)
    have h1 : Real.pi - Real.pi ^ 3 / (6 * d ^ 2) < (d : ℝ) * Real.sin (Real.pi / d) := by
      have hm := mul_lt_mul_of_pos_left hcubic hd0
      rwa [show (d:ℝ) * (Real.pi / d - (Real.pi / d) ^ 3 / 6) = Real.pi - Real.pi ^ 3 / (6 * d ^ 2)
        from by field_simp] at hm
    have hp3 : Real.pi ^ 3 / (6 * d ^ 2) ≤ Real.pi ^ 3 / 294 := by
      gcongr
      nlinarith [hd7]
    have hpisq : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
    have hpicube : Real.pi ^ 3 ≤ 32 := by nlinarith [Real.pi_lt_d4, Real.pi_pos, hpisq]
    have hds : (3:ℝ) < (d : ℝ) * Real.sin (Real.pi / d) := by
      nlinarith [h1, hp3, hpicube, Real.pi_gt_d4]
    have hcos1 : Real.cos (Real.pi / d) ≤ 1 := Real.cos_le_one _
    nlinarith [hds, hcos1, mul_pos (by linarith : (0:ℝ) < (d:ℝ) * Real.sin (Real.pi/d) - 3)
      (by linarith : (0:ℝ) < (d:ℝ) * Real.sin (Real.pi/d) + 3)]



/-- Endpoint lower bound: `cot((d-k)h) + cot((d-k+1)h) ≥ tan h` (`h = π/2d`). -/
lemma cot_endpoints_ge {d k : ℕ} (hd : 3 ≤ d) (hk0 : 0 < k) (hkd : k < d) :
    Real.tan (Real.pi / (2 * d))
      ≤ Real.cot (((d - k : ℕ) : ℝ) * Real.pi / (2 * d))
        + Real.cot (((d - k + 1 : ℕ) : ℝ) * Real.pi / (2 * d)) := by
  have hd0 : (0:ℝ) < d := by positivity
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk0
  have hkdR : (k:ℝ) ≤ d - 1 := by
    have : (k:ℝ) < d := by exact_mod_cast hkd
    have : k + 1 ≤ d := hkd
    have : (k:ℝ) + 1 ≤ d := by exact_mod_cast this
    linarith
  -- cot((d-k)h) = tan(kh)
  have e1 : Real.cot (((d - k : ℕ) : ℝ) * Real.pi / (2 * d)) = Real.tan ((k:ℝ) * Real.pi / (2 * d)) := by
    rw [Nat.cast_sub (le_of_lt hkd),
      show ((d:ℝ) - k) * Real.pi / (2 * d) = Real.pi / 2 - (k:ℝ) * Real.pi / (2 * d)
        from by field_simp, cot_half_pi_sub]
  -- cot((d-k+1)h) = tan((k-1)h)
  have e2 : Real.cot (((d - k + 1 : ℕ) : ℝ) * Real.pi / (2 * d))
      = Real.tan (((k:ℝ) - 1) * Real.pi / (2 * d)) := by
    rw [Nat.cast_add, Nat.cast_sub (le_of_lt hkd), Nat.cast_one,
      show (((d:ℝ) - k) + 1) * Real.pi / (2 * d)
          = Real.pi / 2 - ((k:ℝ) - 1) * Real.pi / (2 * d) from by field_simp; ring, cot_half_pi_sub]
  rw [e1, e2]
  have hdR : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hhpos : (0:ℝ) < Real.pi / (2 * d) := by positivity
  have hh_lt2 : Real.pi / (2 * d) < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by nlinarith)
  have hkh_lt : (k:ℝ) * Real.pi / (2 * d) < Real.pi / 2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos, hkdR]
  -- tan(h) ≤ tan(kh)
  have hmono : Real.tan (Real.pi / (2 * d)) ≤ Real.tan ((k:ℝ) * Real.pi / (2 * d)) := by
    rcases eq_or_lt_of_le hkR with hk1 | hk1
    · rw [← hk1]; simp
    · apply le_of_lt
      have hkhpos : (0:ℝ) < (k:ℝ) * Real.pi / (2 * d) := by positivity
      apply Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos, hhpos], hh_lt2⟩
        ⟨by linarith [hkhpos, Real.pi_pos], hkh_lt⟩
      rw [div_lt_div_iff_of_pos_right (by positivity)]
      nlinarith [mul_pos (by linarith : (0:ℝ) < (k:ℝ) - 1) Real.pi_pos]
  -- tan((k-1)h) ≥ 0
  have hnn : 0 ≤ Real.tan (((k:ℝ) - 1) * Real.pi / (2 * d)) := by
    apply Real.tan_nonneg_of_nonneg_of_le_pi_div_two
    · rw [le_div_iff₀ (by positivity)]; nlinarith [Real.pi_pos, hkR]
    · rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos, hkdR]
  linarith



/-- Reindex `∑_{i∈Ico(k+1)d} φ(i-k) = ∑_{r∈Ico 1 (d-k)} φ r`. -/
lemma sum_shift_sub {d k : ℕ} (φ : ℕ → ℝ) :
    ∑ i ∈ Finset.Ico (k + 1) d, φ (i - k) = ∑ r ∈ Finset.Ico 1 (d - k), φ r := by
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by congr 1) (fun j _ => ?_)
  congr 1; omega

/-- **Part (i) of prop:sharpthreshold**: the sharpened one-sided sum bound
`T_k^+ = ∑_{i=k+1}^{d-1} (ξ_i - ξ_k)^{-1}`, by the exact two-step cotangent
telescope: the tight `≤ 3cos(π/d)/sin²(π/d)` form (`tk_plus_le_cos`) and its
`≤ d²/3` corollary (`tk_plus_sharp`). -/
lemma tk_plus_le_cos {d k : ℕ} (hd : 3 ≤ d) (hk0 : 0 < k) (hkd : k < d) :
    ∑ i ∈ Finset.Ico (k + 1) d,
        1 / (Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
      ≤ 3 * Real.cos (Real.pi / d) / Real.sin (Real.pi / d) ^ 2 := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdR : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hcospd_nonneg : 0 ≤ Real.cos (Real.pi / d) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · have : (0:ℝ) < Real.pi / d := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_iff₀ hd0]; nlinarith [Real.pi_pos]
  rcases Nat.lt_or_ge (k + 1) d with hkd2 | hkfull
  swap
  · rw [show Finset.Ico (k + 1) d = ∅ from by rw [Finset.Ico_eq_empty]; omega, Finset.sum_empty]
    exact div_nonneg (mul_nonneg (by norm_num) hcospd_nonneg) (sq_nonneg _)
  -- main case: k + 1 < d, so m = d - k ≥ 2
  -- positivity of the relevant sines/cosine
  have hsinh_pos : 0 < Real.sin (Real.pi / (2 * d)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
  have hcosh_pos : 0 < Real.cos (Real.pi / (2 * d)) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : (0:ℝ) < Real.pi / (2 * d) := by positivity
      linarith [Real.pi_pos]
    · rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hpd_eq : (2:ℝ) * Real.pi / (2 * d) = Real.pi / d := by field_simp
  have hsinpd_pos : 0 < Real.sin (Real.pi / d) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [div_lt_iff₀ hd0]; nlinarith [Real.pi_pos])
  have hsin2_pos : 0 < Real.sin (2 * Real.pi / (2 * d)) := by rw [hpd_eq]; exact hsinpd_pos
  -- Step A: per-term bound, factor out 1/sin(2h)
  have hA : ∑ i ∈ Finset.Ico (k + 1) d,
        1 / (Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
      ≤ (∑ i ∈ Finset.Ico (k + 1) d,
          (Real.cot (((i - k : ℕ) : ℝ) * Real.pi / (2 * d))
            - Real.cot (((i - k + 2 : ℕ) : ℝ) * Real.pi / (2 * d)))) / Real.sin (2 * Real.pi / (2 * d)) := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi; rw [Finset.mem_Ico] at hi
    exact tk_plus_term_le (by omega) hk0 hi.1 hi.2
  -- Step B: reindex + telescope
  have hB : (∑ i ∈ Finset.Ico (k + 1) d,
        (Real.cot (((i - k : ℕ) : ℝ) * Real.pi / (2 * d))
          - Real.cot (((i - k + 2 : ℕ) : ℝ) * Real.pi / (2 * d))))
      = Real.cot ((1 : ℝ) * Real.pi / (2 * d)) + Real.cot ((2 : ℝ) * Real.pi / (2 * d))
        - Real.cot (((d - k : ℕ) : ℝ) * Real.pi / (2 * d))
        - Real.cot (((d - k + 1 : ℕ) : ℝ) * Real.pi / (2 * d)) := by
    rw [sum_shift_sub (fun r => Real.cot ((r : ℝ) * Real.pi / (2 * d))
      - Real.cot (((r + 2 : ℕ) : ℝ) * Real.pi / (2 * d)))]
    have h := step2_telescope (fun r => Real.cot ((r : ℝ) * Real.pi / (2 * d))) (m := d - k) (by omega)
    rw [Nat.cast_one, Nat.cast_ofNat] at h
    exact h
  -- combine A + B
  have hchain := hA
  rw [hB] at hchain
  -- Step C: endpoint bound
  have hnum : Real.cot ((1 : ℝ) * Real.pi / (2 * d)) + Real.cot ((2 : ℝ) * Real.pi / (2 * d))
        - Real.cot (((d - k : ℕ) : ℝ) * Real.pi / (2 * d))
        - Real.cot (((d - k + 1 : ℕ) : ℝ) * Real.pi / (2 * d))
      ≤ Real.cot ((1 : ℝ) * Real.pi / (2 * d)) + Real.cot ((2 : ℝ) * Real.pi / (2 * d))
        - Real.tan (Real.pi / (2 * d)) := by
    have := cot_endpoints_ge hd hk0 hkd
    linarith
  -- Step D: cot - tan = 2 cot(2h); clean to 3 cos/sin²
  have hct : Real.cot (Real.pi / (2 * d)) - Real.tan (Real.pi / (2 * d)) = 2 * Real.cot (Real.pi / d) := by
    have h := cot_sub_tan (x := Real.pi / (2 * d)) hsinh_pos.ne' hcosh_pos.ne'
    rwa [show 2 * (Real.pi / (2 * d)) = Real.pi / d from by field_simp] at h
  have hclean : (Real.cot ((1 : ℝ) * Real.pi / (2 * d)) + Real.cot ((2 : ℝ) * Real.pi / (2 * d))
        - Real.tan (Real.pi / (2 * d))) / Real.sin (2 * Real.pi / (2 * d))
      = 3 * Real.cos (Real.pi / d) / Real.sin (Real.pi / d) ^ 2 := by
    rw [one_mul, show (2 : ℝ) * Real.pi / (2 * d) = Real.pi / d from by field_simp,
      show Real.cot (Real.pi / (2 * d)) + Real.cot (Real.pi / d) - Real.tan (Real.pi / (2 * d))
        = 3 * Real.cot (Real.pi / d) from by linarith [hct], Real.cot_eq_cos_div_sin]
    field_simp
  calc ∑ i ∈ Finset.Ico (k + 1) d,
        1 / (Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
      ≤ _ := hchain
    _ ≤ (Real.cot ((1 : ℝ) * Real.pi / (2 * d)) + Real.cot ((2 : ℝ) * Real.pi / (2 * d))
          - Real.tan (Real.pi / (2 * d))) / Real.sin (2 * Real.pi / (2 * d)) := by
        gcongr
    _ = 3 * Real.cos (Real.pi / d) / Real.sin (Real.pi / d) ^ 2 := hclean

/-- The `≤ d²/3` corollary of `tk_plus_le_cos`, via `nine_cos_le`. -/
lemma tk_plus_sharp {d k : ℕ} (hd : 3 ≤ d) (hk0 : 0 < k) (hkd : k < d) :
    ∑ i ∈ Finset.Ico (k + 1) d,
        1 / (Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
      ≤ (d : ℝ) ^ 2 / 3 := by
  refine (tk_plus_le_cos hd hk0 hkd).trans ?_
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdR : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hsinpd_pos : 0 < Real.sin (Real.pi / d) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [div_lt_iff₀ hd0]; nlinarith [Real.pi_pos])
  rw [div_le_div_iff₀ (pow_pos hsinpd_pos 2) (by norm_num)]
  nlinarith [nine_cos_le hd]

/-- **Part (ii), the case `k ≤ d/2`**: `Q_k^+ ≤ (2/3) d²` (< 0.7 d²), directly from
the sharpened `T_k^+ ≤ d²/3` and `ξ_k ≤ 1/2`. -/
theorem Qk_plus_sharp_half {d : ℕ} (hd : 3 ≤ d) {k : ℕ} (hk0 : 0 < k) (hkd : k < d)
    (hkhalf : 2 * k ≤ d) :
    ∑ i ∈ Finset.Ico (k + 1) d,
        Real.sin (k * Real.pi / (2 * d)) ^ 2 * (1 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
          / (Real.sin (i * Real.pi / (2 * d)) ^ 2 * (1 - Real.sin (i * Real.pi / (2 * d)) ^ 2)
             * (Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2))
      ≤ (2 / 3) * (d : ℝ) ^ 2 := by
  have hd2 : 2 ≤ d := by omega
  have hT := tk_plus_sharp hd hk0 hkd
  set ξ : ℕ → ℝ := fun i => Real.sin (i * Real.pi / (2 * d)) ^ 2 with hξ
  obtain ⟨hξk0, hξk1⟩ := sin_sq_bounds hk0 hkd
  have hred : ∀ i ∈ Finset.Ico (k + 1) d,
      ξ k * (1 - ξ k) / (ξ i * (1 - ξ i) * (ξ i - ξ k)) ≤ 1 / (ξ i - ξ k) + ξ k / (1 - ξ i) := by
    intro i hi; simp only [Finset.mem_Ico] at hi
    obtain ⟨hξi0, hξi1⟩ := sin_sq_bounds (d := d) (i := i) (by omega) (by omega)
    have hlt : ξ k < ξ i := sin_sq_mono (d := d) (i := k) (j := i) (by omega) (by omega)
    rw [partial_fraction (x := ξ i) (y := ξ k) hξi0.ne' hξi1.ne hlt.ne']
    have hmid : 0 ≤ (1 - ξ k) / ξ i := div_nonneg (by linarith) (le_of_lt hξi0)
    linarith
  have hmulsum : ∑ i ∈ Finset.Ico (k + 1) d, ξ k / (1 - ξ i)
      = ξ k * ∑ i ∈ Finset.Ico (k + 1) d, 1 / (1 - ξ i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [mul_one_div]
  have hrefl : ∑ i ∈ Finset.Ico (k + 1) d, 1 / (1 - ξ i) ≤ 2 * ((d : ℝ) ^ 2 - 1) / 3 :=
    sum_inv_one_sub_le hd2 hkd
  have hsumnn : 0 ≤ ∑ i ∈ Finset.Ico (k + 1) d, 1 / (1 - ξ i) := by
    apply Finset.sum_nonneg; intro i hi; simp only [Finset.mem_Ico] at hi
    obtain ⟨_, hξi1⟩ := sin_sq_bounds (d := d) (i := i) (by omega) (by omega)
    exact div_nonneg zero_le_one (by linarith)
  -- ξ_k ≤ 1/2
  have hξkhalf : ξ k ≤ 1 / 2 := by
    have hmem1 : (k : ℝ) * Real.pi / (2 * d) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      refine ⟨?_, ?_⟩
      · have : (0 : ℝ) ≤ (k : ℝ) * Real.pi / (2 * d) := by positivity
        linarith [Real.pi_pos]
      · rw [div_le_iff₀ (by positivity)]
        have : (k : ℝ) ≤ d := by exact_mod_cast le_of_lt hkd
        nlinarith [Real.pi_pos]
    have hmem2 : Real.pi / 4 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> [linarith [Real.pi_pos]; linarith [Real.pi_pos]]
    have hle : (k : ℝ) * Real.pi / (2 * d) ≤ Real.pi / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : (2 * k : ℝ) ≤ d := by exact_mod_cast hkhalf
      nlinarith [Real.pi_pos]
    have hsin := Real.strictMonoOn_sin.monotoneOn hmem1 hmem2 hle
    rw [Real.sin_pi_div_four] at hsin
    have hsinnn : 0 ≤ Real.sin ((k : ℝ) * Real.pi / (2 * d)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [hmem1.2, Real.pi_pos])
    simp only [hξ]
    nlinarith [hsin, hsinnn, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  calc ∑ i ∈ Finset.Ico (k + 1) d, ξ k * (1 - ξ k) / (ξ i * (1 - ξ i) * (ξ i - ξ k))
      ≤ ∑ i ∈ Finset.Ico (k + 1) d, (1 / (ξ i - ξ k) + ξ k / (1 - ξ i)) := Finset.sum_le_sum hred
    _ = (∑ i ∈ Finset.Ico (k + 1) d, 1 / (ξ i - ξ k)) + ξ k * ∑ i ∈ Finset.Ico (k + 1) d, 1 / (1 - ξ i) := by
        rw [Finset.sum_add_distrib, hmulsum]
    _ ≤ (d : ℝ) ^ 2 / 3 + (1 / 2) * (2 * ((d : ℝ) ^ 2 - 1) / 3) := by
        apply add_le_add hT
        exact mul_le_mul hξkhalf hrefl hsumnn (by norm_num)
    _ ≤ (2 / 3) * (d : ℝ) ^ 2 := by nlinarith

end ApproxDegOr
