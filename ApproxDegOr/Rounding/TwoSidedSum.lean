import ApproxDegOr.Rounding.QkBound

set_option linter.style.header false
set_option maxHeartbeats 1000000

/-!
# The two-sided sum bound `T_k ≤ 1.39 d²` (Step 3, first sum of `thm:inwardexp`)

For `ξ_j = sin²(jh)` (`h = π/2d`), the two-sided sum
`T_k = ∑_{j≠k} 1/|ξ_j − ξ_k|` obeys `T_k ≤ 1.39 d²` (for `d ≥ 3`, `2k ≤ d`;
the general case follows by the reflection `T_k = T_{d−k}`).

The cotangent identities `1/(ξ_k − ξ_{k∓m}) = (cot(mh) ± cot((2k∓m)h))/λ_k`
turn the sum into cotangent sums; a telescoping (`sum_Ico_consecutive`) and the
symmetric-range collapse `∑_{[d−k+1,d+k]} cot(mh) = −tan(kh)` reduce it to
`λ_k T_k ≤ 2∑_{m=1}^{2k} cot(mh) + cot(kh) + tan(kh)`.  With `cot x ≤ 1/x`,
`H_{2k} ≤ 3k/2`, `λ_k ≥ 2k/d`, and `tan(kh)/λ_k = 1/(2cos²(kh)) ≤ 1`, this gives
`T_k ≤ 4d²/π + 1 ≤ 1.39 d²`.
-/

namespace ApproxDegOr

open Real Finset

lemma cot_le_inv {x : ℝ} (h0 : 0 < x) (h1 : x < π / 2) : Real.cot x ≤ 1 / x := by
  have hx := Real.lt_tan h0 h1
  have hcot : Real.cot x = 1 / Real.tan x := by
    rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, one_div_div]
  rw [hcot]; exact one_div_le_one_div_of_le h0 (le_of_lt hx)

-- H_{2k} ≤ 3k/2 : ∑_{r=1}^{2k} 1/r ≤ 3k/2
lemma harm_two_mul_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ r ∈ Ico 1 (2 * k + 1), (1 : ℝ) / r ≤ 3 * k / 2 := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; norm_num [show Ico 1 (2*1+1) = {1, 2} from by decide]
    · have hstep : ∑ r ∈ Ico 1 (2 * (n+1) + 1), (1:ℝ)/r
          = ∑ r ∈ Ico 1 (2*n+1), (1:ℝ)/r + 1/(2*n+1) + 1/(2*n+2) := by
        rw [show 2*(n+1)+1 = (2*n+1)+1+1 from by ring,
            Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
        push_cast; ring
      rw [hstep]
      have hb := ih hn
      have h1 : (1:ℝ)/(2*n+1) + 1/(2*n+2) ≤ 3/2 := by
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
        nlinarith [(by exact_mod_cast hn : (1:ℝ) ≤ n)]
      push_cast; linarith



-- sin(r π/2d) > 0 for 0 < r < 2d
lemma sin_rθ_pos {d r : ℕ} (h0 : 0 < r) (h1 : r < 2 * d) :
    0 < Real.sin (r * Real.pi / (2 * d)) := by
  have hd0 : (0 : ℝ) < 2 * d := by
    have h : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    linarith
  refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
  · exact div_pos (by positivity) hd0
  · rw [div_lt_iff₀ hd0]
    have hr : (r : ℝ) < 2 * d := by exact_mod_cast h1
    nlinarith [Real.pi_pos, hr]

-- below term: 1/(ξ_k - ξ_j) = (cot((k-j)θ)+cot((k+j)θ))/sin(2kθ), j < k ≤ d
lemma below_term {d k j : ℕ} (hjk : j < k) (hkd : k < d) (_hd : 1 ≤ d) :
    1 / (Real.sin (k * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2)
      = (Real.cot ((k - j : ℕ) * Real.pi / (2 * d)) + Real.cot ((k + j : ℕ) * Real.pi / (2 * d)))
        / Real.sin (2 * k * Real.pi / (2 * d)) := by
  have e1 : (k : ℝ) * Real.pi / (2 * d) - j * Real.pi / (2 * d)
      = ((k - j : ℕ) : ℝ) * Real.pi / (2 * d) := by rw [Nat.cast_sub (by omega)]; ring
  have e2 : (k : ℝ) * Real.pi / (2 * d) + j * Real.pi / (2 * d)
      = ((k + j : ℕ) : ℝ) * Real.pi / (2 * d) := by push_cast; ring
  have e3 : 2 * ((k : ℝ) * Real.pi / (2 * d)) = 2 * k * Real.pi / (2 * d) := by ring
  have hAB : Real.sin ((k - j : ℕ) * Real.pi / (2 * d)) ≠ 0 :=
    ne_of_gt (sin_rθ_pos (d := d) (r := k - j) (by omega) (by omega))
  have hApB : Real.sin ((k + j : ℕ) * Real.pi / (2 * d)) ≠ 0 :=
    ne_of_gt (sin_rθ_pos (d := d) (r := k + j) (by omega) (by omega))
  have h2A : Real.sin (2 * k * Real.pi / (2 * d)) ≠ 0 := by
    have hh := sin_rθ_pos (d := d) (r := 2 * k) (by omega) (by omega)
    rw [show ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) from by push_cast; ring] at hh
    exact ne_of_gt hh
  have key := inv_sin_sq_sub_sin_sq (A := k * Real.pi / (2 * d)) (B := j * Real.pi / (2 * d))
    (by rw [e1]; exact hAB) (by rw [e2]; exact hApB) (by rw [e3]; exact h2A)
  rw [one_div, key, e1, e2, e3]

-- above term: 1/(ξ_j - ξ_k) = (cot((j-k)θ)-cot((j+k)θ))/sin(2kθ), k < j ≤ d
lemma above_term {d k j : ℕ} (hk0 : 0 < k) (hkj : k < j) (hjd : j ≤ d) :
    1 / (Real.sin (j * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
      = (Real.cot ((j - k : ℕ) * Real.pi / (2 * d)) - Real.cot ((j + k : ℕ) * Real.pi / (2 * d)))
        / Real.sin (2 * k * Real.pi / (2 * d)) := by
  have hb1 : 0 < j - k := by omega
  have hb2 : j - k < 2 * d := by omega
  have hb3 : 0 < j + k := by omega
  have hb4 : j + k < 2 * d := by omega
  have hb5 : 0 < 2 * k := by omega
  have hb6 : 2 * k < 2 * d := by omega
  have hjmk : Real.sin ((j - k : ℕ) * Real.pi / (2 * d)) ≠ 0 := ne_of_gt (sin_rθ_pos hb1 hb2)
  have hjpk : Real.sin ((j + k : ℕ) * Real.pi / (2 * d)) ≠ 0 := ne_of_gt (sin_rθ_pos hb3 hb4)
  have h2A : Real.sin (2 * k * Real.pi / (2 * d)) ≠ 0 := by
    have hh := sin_rθ_pos hb5 hb6
    rw [show ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) from by push_cast; ring] at hh
    exact ne_of_gt hh
  have hcs := ApproxDegOr.cot_sub_cot hjmk hjpk
  have ea : (j : ℝ) * Real.pi / (2 * d) - k * Real.pi / (2 * d)
      = ((j - k : ℕ) : ℝ) * Real.pi / (2 * d) := by rw [Nat.cast_sub (by omega)]; ring
  have eb : (j : ℝ) * Real.pi / (2 * d) + k * Real.pi / (2 * d)
      = ((j + k : ℕ) : ℝ) * Real.pi / (2 * d) := by push_cast; ring
  have hfac : Real.sin (j * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2
      = Real.sin ((j - k : ℕ) * Real.pi / (2 * d)) * Real.sin ((j + k : ℕ) * Real.pi / (2 * d)) := by
    rw [ApproxDegOr.sin_sq_sub_sin_sq, ea, eb]
  have hang : ((j + k : ℕ) : ℝ) * Real.pi / (2 * d) - ((j - k : ℕ) : ℝ) * Real.pi / (2 * d)
      = 2 * k * Real.pi / (2 * d) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hang] at hcs
  rw [hfac, hcs, div_right_comm, div_self h2A]

lemma cot_half_pi_sub (x : ℝ) : Real.cot (Real.pi / 2 - x) = Real.tan x := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    Real.tan_eq_sin_div_cos]

lemma cot_half_pi_add (x : ℝ) : Real.cot (Real.pi / 2 + x) = -Real.tan x := by
  rw [show Real.pi / 2 + x = Real.pi / 2 - (-x) from by ring, cot_half_pi_sub, Real.tan_neg]

-- cot(r π/2d) ≤ 2d/(π r) for 1 ≤ r ≤ d
lemma cot_rθ_le {d r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ d) :
    Real.cot (r * Real.pi / (2 * d)) ≤ 2 * d / (Real.pi * r) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rcases eq_or_lt_of_le h2 with heq | hlt
  · have : (r : ℝ) * Real.pi / (2 * d) = Real.pi / 2 := by
      rw [show (r : ℝ) = (d : ℝ) from by exact_mod_cast heq]; field_simp
    rw [this, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
    positivity
  · have hlt' : (r : ℝ) < d := by exact_mod_cast hlt
    have hxlt : (r : ℝ) * Real.pi / (2 * d) < Real.pi / 2 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    have hx0 : 0 < (r : ℝ) * Real.pi / (2 * d) := by positivity
    calc Real.cot (r * Real.pi / (2 * d)) ≤ 1 / (r * Real.pi / (2 * d)) := cot_le_inv hx0 hxlt
      _ = 2 * d / (Real.pi * r) := by rw [one_div_div]; ring

-- tan(k π/2d) ≤ sin(2k π/2d) = λ_k  (for 2k ≤ d)
lemma tan_le_lambda {d k : ℕ} (hk0 : 0 < k) (hk2 : 2 * k ≤ d) :
    Real.tan (k * Real.pi / (2 * d)) ≤ Real.sin (2 * k * Real.pi / (2 * d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hx0 : 0 < (k : ℝ) * Real.pi / (2 * d) := by positivity
  have hxlt2 : (k : ℝ) * Real.pi / (2 * d) < Real.pi / 2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos, (by exact_mod_cast (by omega : k < d) : (k:ℝ) < d)]
  have hsin_pos : 0 < Real.sin (k * Real.pi / (2 * d)) := sin_rθ_pos (by omega) (by omega)
  have hcos_pos : 0 < Real.cos (k * Real.pi / (2 * d)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx0], hxlt2⟩
  -- cos(2kθ) ≥ 0
  have h2x : (2 * k : ℝ) * Real.pi / (2 * d) = 2 * ((k : ℝ) * Real.pi / (2 * d)) := by ring
  have hcos2 : 0 ≤ Real.cos (2 * ((k : ℝ) * Real.pi / (2 * d))) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · nlinarith [Real.pi_pos]
    · rw [← h2x, div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos,
        mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hk2 : (2 * (k:ℝ)) ≤ (d:ℝ))) Real.pi_pos.le]
  have hcossq : (1 : ℝ) / 2 ≤ Real.cos (k * Real.pi / (2 * d)) ^ 2 := by
    have := Real.cos_two_mul ((k : ℝ) * Real.pi / (2 * d)); nlinarith [hcos2]
  have hsin2 : Real.sin (2 * k * Real.pi / (2 * d))
      = 2 * Real.sin (k * Real.pi / (2 * d)) * Real.cos (k * Real.pi / (2 * d)) := by
    rw [h2x, Real.sin_two_mul]
  rw [Real.tan_eq_sin_div_cos, hsin2, div_le_iff₀ hcos_pos]
  nlinarith [hsin_pos, hcossq, hcos_pos]

-- λ_k = sin(2k π/2d) ≥ 2k/d
lemma lambda_ge {d k : ℕ} (hk0 : 0 < k) (hk2 : 2 * k ≤ d) :
    (2 * k : ℝ) / d ≤ Real.sin (2 * k * Real.pi / (2 * d)) := by
  have := ApproxDegOr.sin_ge_lin (d := d) (s := 2 * k) (by omega) hk2
  rwa [show ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) from by push_cast; ring] at this

-- symmetric range collapse: ∑_{m=d-k+1}^{d+k} cot(mθ) = -tan(kθ)
lemma sym_range_eq {d k : ℕ} (hk0 : 0 < k) (hkd : k ≤ d) :
    ∑ m ∈ Ico (d - k + 1) (d + k + 1), Real.cot (m * Real.pi / (2 * d))
      = -Real.tan (k * Real.pi / (2 * d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [← Finset.sum_Ico_consecutive _ (show d - k + 1 ≤ d + 1 by omega)
      (show d + 1 ≤ d + k + 1 by omega)]
  have e1 : ∑ m ∈ Ico (d - k + 1) (d + 1), Real.cot (m * Real.pi / (2 * d))
      = ∑ s ∈ Ico 0 k, Real.tan (s * Real.pi / (2 * d)) := by
    refine Finset.sum_nbij' (fun m => d - m) (fun s => d - s) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [mem_Ico] at hm ⊢; omega
    · intro s hs; simp only [mem_Ico] at hs ⊢; omega
    · intro m hm; simp only [mem_Ico] at hm; omega
    · intro s hs; simp only [mem_Ico] at hs; omega
    · intro m hm; simp only [mem_Ico] at hm
      rw [show (m : ℝ) * Real.pi / (2 * d) = Real.pi / 2 - ((d - m : ℕ) : ℝ) * Real.pi / (2 * d)
        from by rw [Nat.cast_sub (by omega)]; field_simp; ring, cot_half_pi_sub]
  have e2 : ∑ m ∈ Ico (d + 1) (d + k + 1), Real.cot (m * Real.pi / (2 * d))
      = ∑ s ∈ Ico 1 (k + 1), -Real.tan (s * Real.pi / (2 * d)) := by
    refine Finset.sum_nbij' (fun m => m - d) (fun s => s + d) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [mem_Ico] at hm ⊢; omega
    · intro s hs; simp only [mem_Ico] at hs ⊢; omega
    · intro m hm; simp only [mem_Ico] at hm; omega
    · intro s hs; simp only [mem_Ico] at hs; omega
    · intro m hm; simp only [mem_Ico] at hm
      rw [show (m : ℝ) * Real.pi / (2 * d) = Real.pi / 2 + ((m - d : ℕ) : ℝ) * Real.pi / (2 * d)
        from by rw [Nat.cast_sub (by omega)]; field_simp; ring, cot_half_pi_add]
  rw [e1, e2, Finset.sum_neg_distrib]
  have h0 : ∑ s ∈ Ico 0 k, Real.tan (s * Real.pi / (2 * d))
      = ∑ s ∈ Ico 1 k, Real.tan (s * Real.pi / (2 * d)) := by
    rw [← Finset.sum_Ico_consecutive _ (show 0 ≤ 1 by omega) (show 1 ≤ k by omega)]
    rw [show Ico 0 1 = {0} from rfl, Finset.sum_singleton]
    simp [Real.tan_zero]
  have hk : ∑ s ∈ Ico 1 (k + 1), Real.tan (s * Real.pi / (2 * d))
      = ∑ s ∈ Ico 1 k, Real.tan (s * Real.pi / (2 * d)) + Real.tan (k * Real.pi / (2 * d)) :=
    Finset.sum_Ico_succ_top (by omega) _
  rw [h0, hk]; ring

-- reindex helpers (all term-equalities are rfl)
lemma reB1 {d k : ℕ} :
    ∑ j ∈ Ico 0 k, Real.cot ((k - j : ℕ) * Real.pi / (2 * d))
      = ∑ m ∈ Ico 1 (k + 1), Real.cot (m * Real.pi / (2 * d)) := by
  refine Finset.sum_nbij' (fun j => k - j) (fun m => k - m) ?_ ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp only [mem_Ico] at hx ⊢ <;> try omega

lemma reB2 {d k : ℕ} :
    ∑ j ∈ Ico 0 k, Real.cot ((k + j : ℕ) * Real.pi / (2 * d))
      = ∑ m ∈ Ico k (2 * k), Real.cot (m * Real.pi / (2 * d)) := by
  refine Finset.sum_nbij' (fun j => k + j) (fun m => m - k) ?_ ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp only [mem_Ico] at hx ⊢ <;> try omega

lemma reA1 {d k : ℕ} (_hkd : k < d) :
    ∑ j ∈ Ico (k + 1) (d + 1), Real.cot ((j - k : ℕ) * Real.pi / (2 * d))
      = ∑ m ∈ Ico 1 (d - k + 1), Real.cot (m * Real.pi / (2 * d)) := by
  refine Finset.sum_nbij' (fun j => j - k) (fun m => m + k) ?_ ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp only [mem_Ico] at hx ⊢ <;> try omega

lemma reA2 {d k : ℕ} (_hkd : k < d) :
    ∑ j ∈ Ico (k + 1) (d + 1), Real.cot ((j + k : ℕ) * Real.pi / (2 * d))
      = ∑ m ∈ Ico (2 * k + 1) (d + k + 1), Real.cot (m * Real.pi / (2 * d)) := by
  refine Finset.sum_nbij' (fun j => j + k) (fun m => m - k) ?_ ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp only [mem_Ico] at hx ⊢ <;> try omega

lemma cot_rθ_nonneg {d r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ d) :
    0 ≤ Real.cot (r * Real.pi / (2 * d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [Real.cot_eq_cos_div_sin]
  apply div_nonneg _ (le_of_lt (sin_rθ_pos (by omega) (by omega)))
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · nlinarith [Real.pi_pos, (show (0:ℝ) < (r:ℝ)*Real.pi/(2*d) by positivity)]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, (by exact_mod_cast h2 : (r:ℝ) ≤ d)]

lemma Tk_le {d k : ℕ} (hd : 3 ≤ d) (hk0 : 0 < k) (hk2 : 2 * k ≤ d) :
    (∑ j ∈ Ico 0 k,
        1 / (Real.sin (k * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2))
    + (∑ j ∈ Ico (k + 1) (d + 1),
        1 / (Real.sin (j * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2))
      ≤ 1.39 * (d : ℝ) ^ 2 := by
  have hkd : k < d := by omega
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hLpos : 0 < Real.sin (2 * k * Real.pi / (2 * d)) := by
    have hh := sin_rθ_pos (d := d) (r := 2 * k) (by omega) (by omega)
    rwa [show ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) from by push_cast; ring] at hh
  -- below = (B1 + B2)/L
  have hbelow : (∑ j ∈ Ico 0 k,
        1 / (Real.sin (k * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2))
      = (∑ m ∈ Ico 1 (k + 1), Real.cot (m * Real.pi / (2 * d))
          + ∑ m ∈ Ico k (2 * k), Real.cot (m * Real.pi / (2 * d)))
        / Real.sin (2 * k * Real.pi / (2 * d)) := by
    rw [show (∑ j ∈ Ico 0 k,
          1 / (Real.sin (k * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2))
        = (∑ j ∈ Ico 0 k, (Real.cot ((k - j : ℕ) * Real.pi / (2 * d))
            + Real.cot ((k + j : ℕ) * Real.pi / (2 * d))))
          / Real.sin (2 * k * Real.pi / (2 * d)) from by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j hj => by
        rw [below_term (by simp only [mem_Ico] at hj; omega) hkd hd1]]
    rw [Finset.sum_add_distrib, reB1, reB2]
  -- above = (A1 - A2)/L
  have habove : (∑ j ∈ Ico (k + 1) (d + 1),
        1 / (Real.sin (j * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2))
      = (∑ m ∈ Ico 1 (d - k + 1), Real.cot (m * Real.pi / (2 * d))
          - ∑ m ∈ Ico (2 * k + 1) (d + k + 1), Real.cot (m * Real.pi / (2 * d)))
        / Real.sin (2 * k * Real.pi / (2 * d)) := by
    rw [show (∑ j ∈ Ico (k + 1) (d + 1),
          1 / (Real.sin (j * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2))
        = (∑ j ∈ Ico (k + 1) (d + 1), (Real.cot ((j - k : ℕ) * Real.pi / (2 * d))
            - Real.cot ((j + k : ℕ) * Real.pi / (2 * d))))
          / Real.sin (2 * k * Real.pi / (2 * d)) from by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j hj => by
        rw [above_term hk0 (by simp only [mem_Ico] at hj; omega) (by simp only [mem_Ico] at hj; omega)]]
    rw [Finset.sum_sub_distrib, reA1 hkd, reA2 hkd]
  -- telescope + symmetric range
  have htel : (∑ m ∈ Ico 1 (d - k + 1), Real.cot (m * Real.pi / (2 * d))
        - ∑ m ∈ Ico (2 * k + 1) (d + k + 1), Real.cot (m * Real.pi / (2 * d)))
      = ∑ m ∈ Ico 1 (2 * k + 1), Real.cot (m * Real.pi / (2 * d))
        + Real.tan (k * Real.pi / (2 * d)) := by
    have c1 := Finset.sum_Ico_consecutive (fun m => Real.cot (m * Real.pi / (2 * d)))
      (show 1 ≤ d - k + 1 by omega) (show d - k + 1 ≤ d + k + 1 by omega)
    have c2 := Finset.sum_Ico_consecutive (fun m => Real.cot (m * Real.pi / (2 * d)))
      (show 1 ≤ 2 * k + 1 by omega) (show 2 * k + 1 ≤ d + k + 1 by omega)
    have hsym := sym_range_eq hk0 hkd.le
    linarith
  -- overlap identity
  have hov3 : ∑ m ∈ Ico k (k + 1), Real.cot (m * Real.pi / (2 * d))
      = Real.cot (k * Real.pi / (2 * d)) := by
    rw [show Ico k (k + 1) = {k} from by ext x; simp only [mem_Ico, mem_singleton]; omega,
      Finset.sum_singleton]
  have hoverlap : (∑ m ∈ Ico 1 (k + 1), Real.cot (m * Real.pi / (2 * d)))
        + (∑ m ∈ Ico k (2 * k), Real.cot (m * Real.pi / (2 * d)))
      = (∑ m ∈ Ico 1 (2 * k), Real.cot (m * Real.pi / (2 * d)))
        + Real.cot (k * Real.pi / (2 * d)) := by
    have hov1 := Finset.sum_Ico_consecutive (fun m => Real.cot (m * Real.pi / (2 * d)))
      (show 1 ≤ k + 1 by omega) (show k + 1 ≤ 2 * k by omega)
    have hov2 := Finset.sum_Ico_consecutive (fun m => Real.cot (m * Real.pi / (2 * d)))
      (show k ≤ k + 1 by omega) (show k + 1 ≤ 2 * k by omega)
    linarith [hov1, hov2, hov3]
  -- assemble the identity
  rw [hbelow, habove, ← add_div, htel]
  -- bounds
  set Scot := ∑ m ∈ Ico 1 (2 * k + 1), Real.cot (m * Real.pi / (2 * d)) with hScotdef
  have hScot_nonneg : 0 ≤ Scot := Finset.sum_nonneg fun m hm => by
    simp only [mem_Ico] at hm; exact cot_rθ_nonneg (by omega) (by omega)
  have hB1_nonneg : 0 ≤ ∑ m ∈ Ico 1 (k + 1), Real.cot (m * Real.pi / (2 * d)) :=
    Finset.sum_nonneg fun m hm => by simp only [mem_Ico] at hm; exact cot_rθ_nonneg (by omega) (by omega)
  have hB2_nonneg : 0 ≤ ∑ m ∈ Ico k (2 * k), Real.cot (m * Real.pi / (2 * d)) :=
    Finset.sum_nonneg fun m hm => by simp only [mem_Ico] at hm; exact cot_rθ_nonneg (by omega) (by omega)
  -- Σ_{Ico 1 (2k)} ≤ Scot
  have hsub : (∑ m ∈ Ico 1 (2 * k), Real.cot (m * Real.pi / (2 * d))) ≤ Scot := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx; simp only [mem_Ico] at hx ⊢; omega
    · intro m hm _; simp only [mem_Ico] at hm; exact cot_rθ_nonneg (by omega) (by omega)
  -- Scot ≤ (2d/π) * harm
  have hScot_le : Scot ≤ 2 * d / Real.pi * ∑ m ∈ Ico 1 (2 * k + 1), (1 : ℝ) / m := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm; simp only [mem_Ico] at hm
    have := cot_rθ_le (d := d) (r := m) (by omega) (by omega)
    calc Real.cot (m * Real.pi / (2 * d)) ≤ 2 * d / (Real.pi * m) := this
      _ = 2 * d / Real.pi * (1 / m) := by rw [mul_one_div, div_div]
  have hcotk : Real.cot (k * Real.pi / (2 * d)) ≤ 2 * d / (Real.pi * k) :=
    cot_rθ_le (by omega) (by omega)
  have hharm : (∑ m ∈ Ico 1 (2 * k + 1), (1 : ℝ) / m) ≤ 3 * k / 2 := harm_two_mul_le k hk0
  have hX_le : (∑ m ∈ Ico 1 (k + 1), Real.cot (m * Real.pi / (2 * d))
        + ∑ m ∈ Ico k (2 * k), Real.cot (m * Real.pi / (2 * d))) + Scot
      ≤ 2 * d / Real.pi * (3 * k + 1 / k) := by
    rw [hoverlap]
    have h2Scot : 2 * d / Real.pi * ∑ m ∈ Ico 1 (2 * k + 1), (1 : ℝ) / m ≤ 2 * d / Real.pi * (3 * k / 2) := by
      apply mul_le_mul_of_nonneg_left hharm (by positivity)
    have hcotk' : 2 * d / (Real.pi * k) = 2 * d / Real.pi * (1 / k) := by rw [mul_one_div, div_div]
    calc (∑ m ∈ Ico 1 (2 * k), Real.cot (m * Real.pi / (2 * d)))
            + Real.cot (k * Real.pi / (2 * d)) + Scot
        ≤ Scot + (2 * d / (Real.pi * k)) + Scot := by linarith [hsub, hcotk]
      _ ≤ 2 * d / Real.pi * (3 * k / 2) + 2 * d / Real.pi * (1 / k) + 2 * d / Real.pi * (3 * k / 2) := by
          rw [hcotk']; linarith [hScot_le, h2Scot]
      _ = 2 * d / Real.pi * (3 * k + 1 / k) := by ring
  have hX_nonneg : 0 ≤ (∑ m ∈ Ico 1 (k + 1), Real.cot (m * Real.pi / (2 * d))
        + ∑ m ∈ Ico k (2 * k), Real.cot (m * Real.pi / (2 * d))) + Scot := by
    have := hScot_nonneg; linarith [hB1_nonneg, hB2_nonneg]
  have htan := tan_le_lambda hk0 hk2
  have hLlb := lambda_ge hk0 hk2
  -- final assembly
  rw [← add_assoc]
  set X := (∑ m ∈ Ico 1 (k + 1), Real.cot (m * Real.pi / (2 * d))
        + ∑ m ∈ Ico k (2 * k), Real.cot (m * Real.pi / (2 * d))) + Scot with hXdef
  set L := Real.sin (2 * k * Real.pi / (2 * d)) with hLdef
  rw [add_div]
  have hkge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hLd : 2 * (k : ℝ) ≤ L * d := by have h := hLlb; rw [div_le_iff₀ hd0] at h; linarith
  have hXpi : X * Real.pi ≤ 2 * d * (3 * k + 1 / k) := by
    have h := hX_le
    rw [show 2 * (d : ℝ) / Real.pi * (3 * k + 1 / k) = 2 * d * (3 * k + 1 / k) / Real.pi from by ring,
      le_div_iff₀ Real.pi_pos] at h
    exact h
  have hXL2 : X / L ≤ 4 * (d : ℝ) ^ 2 / Real.pi := by
    rw [div_le_div_iff₀ hLpos Real.pi_pos]
    have h8 : 8 * (d : ℝ) * k ≤ 4 * d ^ 2 * L := by
      nlinarith [hLd, hd0, mul_nonneg (show (0 : ℝ) ≤ 4 * d by positivity)
        (show (0 : ℝ) ≤ L * d - 2 * k by linarith)]
    have hik : 1 / (k : ℝ) ≤ k := by rw [div_le_iff₀ hk0']; nlinarith [hkge1]
    have h67 : 2 * (d : ℝ) * (3 * k + 1 / k) ≤ 8 * d * k := by nlinarith [hik, hd0, hk0']
    linarith [hXpi, h67, h8]
  have htanL : Real.tan (k * Real.pi / (2 * d)) / L ≤ 1 := (div_le_one hLpos).mpr htan
  have hfin : 4 * (d : ℝ) ^ 2 / Real.pi ≤ 1.39 * d ^ 2 - 1 := by
    rw [div_le_iff₀ Real.pi_pos]
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [Real.pi_gt_d2, hd3,
      mul_nonneg (show (0 : ℝ) ≤ 1.39 * (d : ℝ) ^ 2 - 1 by nlinarith [hd3])
        (show (0 : ℝ) ≤ Real.pi - 3.14 by linarith [Real.pi_gt_d2])]
  linarith [hXL2, htanL, hfin]

end ApproxDegOr
