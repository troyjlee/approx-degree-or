import ApproxDegOr.Rounding.SharperSums

set_option linter.style.header false
set_option maxHeartbeats 1000000

/-!
# The signed node-difference identity (`prop:sharpthreshold`, part (iii))

Part (iii) bounds the two-sided sum `T_k` by `(5/6) d²` via the exact signed sum
`∑_{j≠k} 1/(ξ_k - ξ_j) = (1-2ξ_k)/(4ξ_k(1-ξ_k)) = cos(2kh)/sin²(2kh)`.  The paper
derives this from the `U_{d-1}` ODE; here it is obtained by the **equivalent
cotangent route**, avoiding Chebyshev polynomials entirely:

* the per-term identity `inv_sin_sq_sub_sin_sq` gives
  `1/(ξ_k - ξ_j) = (cot((k-j)h) + cot((k+j)h))/sin(2kh)`;
* `cot_full_sum` proves `∑_{j=0}^{d} (cot((k-j)h) + cot((k+j)h)) = 2cot(2kh)`, by
  reindexing the two halves (`Usum`, `Tfsum`) to consecutive cotangent ranges and
  collapsing via `sym_range_eq` (`∑_{d-k+1}^{d+k} cot = -tan(kh)`) and
  `cot(kh) - tan(kh) = 2cot(2kh)` (`cot_sub_tan`);
* summing the per-term identity over `j ≠ k` and using `cot(0) = 0` for the `j=k`
  term yields `signed_node_sum`.

From this, `Tk_sharp` assembles the full part (iii) bound `T_k ≤ (5/6) d²` for
`d ≥ 4`, `k ≤ d/2`: with `T_k = L_k + R_k` and `L_k - R_k = signed_node_sum`,
`T_k = signed + 2R_k ≤ 6cos/sin² + 1/(4ξ_k) + 7/(4(1-ξ_k))` (via `Rk_bound`,
`sgn_val`), and the convex `1/(4ξ) + 7/(4(1-ξ))` (`f_le_max`) is bounded on
`[ξ_1, 1/2]` by `max{f(ξ_1), f(1/2)}`, each of which yields `≤ (5/6) d²`
(`endpoint_A`, `endpoint_B`).  `Tk_sharp_all` extends this to every interior `k`
by the reflection `k ↦ d-k` (which swaps `L_k ↔ R_{d-k}`), completing part (iii).
-/

open ApproxDegOr Real Finset

namespace ApproxDegOr

lemma cot_neg' (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

lemma cot_zero' : Real.cot 0 = 0 := by
  rw [Real.cot_eq_cos_div_sin, Real.sin_zero, div_zero]

-- ∑_{j=0}^d cot((k+j)h) = ∑_{m=k}^{k+d} cot(mh)
lemma Tfsum {d k : ℕ} :
    ∑ j ∈ Finset.range (d + 1), Real.cot (((k : ℝ) + j) * Real.pi / (2 * d))
      = ∑ m ∈ Finset.Ico k (k + d + 1), Real.cot ((m : ℝ) * Real.pi / (2 * d)) := by
  rw [Finset.range_eq_Ico]
  refine Finset.sum_nbij' (fun j => k + j) (fun m => m - k) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
  · intro m hm; simp only [Finset.mem_Ico] at hm ⊢; omega
  · intro j hj; simp only [Finset.mem_Ico] at hj; omega
  · intro m hm; simp only [Finset.mem_Ico] at hm; omega
  · intro j hj; rw [Nat.cast_add]

-- ∑_{j=0}^d cot((k-j)h) = ∑_{m=1}^{k} cot(mh) - ∑_{m=1}^{d-k} cot(mh)
lemma Usum {d k : ℕ} (hkd : k ≤ d) :
    ∑ j ∈ Finset.range (d + 1), Real.cot (((k : ℝ) - j) * Real.pi / (2 * d))
      = ∑ m ∈ Finset.Ico 1 (k + 1), Real.cot ((m : ℝ) * Real.pi / (2 * d))
        - ∑ m ∈ Finset.Ico 1 (d - k + 1), Real.cot ((m : ℝ) * Real.pi / (2 * d)) := by
  rw [Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le (k + 1)) (show k + 1 ≤ d + 1 by omega)]
  have part1 : ∑ j ∈ Finset.Ico 0 (k + 1), Real.cot (((k : ℝ) - j) * Real.pi / (2 * d))
      = ∑ m ∈ Finset.Ico 1 (k + 1), Real.cot ((m : ℝ) * Real.pi / (2 * d)) := by
    have hb : ∑ j ∈ Finset.Ico 0 (k + 1), Real.cot (((k : ℝ) - j) * Real.pi / (2 * d))
        = ∑ m ∈ Finset.Ico 0 (k + 1), Real.cot ((m : ℝ) * Real.pi / (2 * d)) := by
      refine Finset.sum_nbij' (fun j => k - j) (fun m => k - m) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro m hm; simp only [Finset.mem_Ico] at hm ⊢; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; omega
      · intro m hm; simp only [Finset.mem_Ico] at hm; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj
        rw [show ((k : ℝ) - (j : ℝ)) = ((k - j : ℕ) : ℝ) from by rw [Nat.cast_sub (by omega)]]
    rw [hb, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (show 1 ≤ k + 1 by omega),
      show Finset.Ico 0 1 = {0} from rfl, Finset.sum_singleton, Nat.cast_zero, zero_mul,
      zero_div, cot_zero', zero_add]
  have part2 : ∑ j ∈ Finset.Ico (k + 1) (d + 1), Real.cot (((k : ℝ) - j) * Real.pi / (2 * d))
      = -∑ m ∈ Finset.Ico 1 (d - k + 1), Real.cot ((m : ℝ) * Real.pi / (2 * d)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun j => j - k) (fun m => m + k) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
    · intro m hm; simp only [Finset.mem_Ico] at hm ⊢; omega
    · intro j hj; simp only [Finset.mem_Ico] at hj; omega
    · intro m hm; simp only [Finset.mem_Ico] at hm; omega
    · intro j hj; simp only [Finset.mem_Ico] at hj
      rw [show ((k : ℝ) - (j : ℝ)) = -(((j - k : ℕ) : ℝ)) from by
        rw [Nat.cast_sub (by omega)]; ring, neg_mul, neg_div, cot_neg']
  rw [part1, part2]; ring

-- The cotangent full-sum identity: FS = 2 cot(2kh).
lemma cot_full_sum {d k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    ∑ j ∈ Finset.range (d + 1),
        (Real.cot (((k : ℝ) - j) * Real.pi / (2 * d))
          + Real.cot (((k : ℝ) + j) * Real.pi / (2 * d)))
      = 2 * Real.cot (2 * k * Real.pi / (2 * d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkd' : (k : ℝ) < d := by exact_mod_cast hkd
  rw [Finset.sum_add_distrib, Usum (le_of_lt hkd), Tfsum]
  have hkset : Finset.Ico k (k + 1) = {k} := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  have hD : ∑ m ∈ Finset.Ico k (k + d + 1), Real.cot ((m : ℝ) * Real.pi / (2 * d))
      = Real.cot ((k : ℝ) * Real.pi / (2 * d))
        + ∑ m ∈ Finset.Ico (k + 1) (k + d + 1), Real.cot ((m : ℝ) * Real.pi / (2 * d)) := by
    rw [← Finset.sum_Ico_consecutive _ (show k ≤ k + 1 by omega) (show k + 1 ≤ k + d + 1 by omega),
      hkset, Finset.sum_singleton]
  have hA : ∑ m ∈ Finset.Ico 1 (k + 1), Real.cot ((m : ℝ) * Real.pi / (2 * d))
        + ∑ m ∈ Finset.Ico (k + 1) (k + d + 1), Real.cot ((m : ℝ) * Real.pi / (2 * d))
      = ∑ m ∈ Finset.Ico 1 (k + d + 1), Real.cot ((m : ℝ) * Real.pi / (2 * d)) :=
    Finset.sum_Ico_consecutive _ (by omega) (by omega)
  have hB : ∑ m ∈ Finset.Ico 1 (d - k + 1), Real.cot ((m : ℝ) * Real.pi / (2 * d))
        + ∑ m ∈ Finset.Ico (d - k + 1) (k + d + 1), Real.cot ((m : ℝ) * Real.pi / (2 * d))
      = ∑ m ∈ Finset.Ico 1 (k + d + 1), Real.cot ((m : ℝ) * Real.pi / (2 * d)) :=
    Finset.sum_Ico_consecutive _ (by omega) (by omega)
  have hsym : ∑ m ∈ Finset.Ico (d - k + 1) (d + k + 1), Real.cot ((m : ℝ) * Real.pi / (2 * d))
      = -Real.tan ((k : ℝ) * Real.pi / (2 * d)) := sym_range_eq hk0 (le_of_lt hkd)
  rw [show d + k + 1 = k + d + 1 from by omega] at hsym
  have hsin : Real.sin ((k : ℝ) * Real.pi / (2 * d)) ≠ 0 := by
    apply ne_of_gt; apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  have hcos : Real.cos ((k : ℝ) * Real.pi / (2 * d)) ≠ 0 := by
    apply ne_of_gt; apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : (0 : ℝ) < (k : ℝ) * Real.pi / (2 * d) := by positivity
      linarith [Real.pi_pos]
    · rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  have hct : Real.cot ((k : ℝ) * Real.pi / (2 * d)) - Real.tan ((k : ℝ) * Real.pi / (2 * d))
      = 2 * Real.cot (2 * k * Real.pi / (2 * d)) := by
    have h := cot_sub_tan hsin hcos
    rwa [show 2 * ((k : ℝ) * Real.pi / (2 * d)) = 2 * k * Real.pi / (2 * d) from by ring] at h
  have key : ∑ m ∈ Finset.Ico 1 (k + 1), Real.cot ((m : ℝ) * Real.pi / (2 * d))
        - ∑ m ∈ Finset.Ico 1 (d - k + 1), Real.cot ((m : ℝ) * Real.pi / (2 * d))
        + ∑ m ∈ Finset.Ico k (k + d + 1), Real.cot ((m : ℝ) * Real.pi / (2 * d))
      = Real.cot ((k : ℝ) * Real.pi / (2 * d)) - Real.tan ((k : ℝ) * Real.pi / (2 * d)) := by
    rw [hD]; linarith [hA, hB, hsym]
  rw [key, hct]

-- The signed node-difference identity.
theorem signed_node_sum {d k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    ∑ j ∈ (Finset.range (d + 1)).erase k,
        1 / (Real.sin ((k : ℝ) * Real.pi / (2 * d)) ^ 2 - Real.sin ((j : ℝ) * Real.pi / (2 * d)) ^ 2)
      = Real.cos (2 * k * Real.pi / (2 * d)) / Real.sin (2 * k * Real.pi / (2 * d)) ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkd' : (k : ℝ) < d := by exact_mod_cast hkd
  have h2k : Real.sin (2 * k * Real.pi / (2 * d)) ≠ 0 := by
    apply ne_of_gt; apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  have hterm : ∀ j ∈ (Finset.range (d + 1)).erase k,
      1 / (Real.sin ((k : ℝ) * Real.pi / (2 * d)) ^ 2 - Real.sin ((j : ℝ) * Real.pi / (2 * d)) ^ 2)
        = (Real.cot (((k : ℝ) - j) * Real.pi / (2 * d))
            + Real.cot (((k : ℝ) + j) * Real.pi / (2 * d))) / Real.sin (2 * k * Real.pi / (2 * d)) := by
    intro j hj; simp only [Finset.mem_erase, Finset.mem_range] at hj
    obtain ⟨hjk, hjd⟩ := hj
    have hAB : Real.sin ((k : ℝ) * Real.pi / (2 * d) - (j : ℝ) * Real.pi / (2 * d)) ≠ 0 := by
      rw [show (k : ℝ) * Real.pi / (2 * d) - (j : ℝ) * Real.pi / (2 * d)
          = ((k : ℝ) - j) * Real.pi / (2 * d) from by ring]
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · rw [show ((k : ℝ) - (j : ℝ)) = ((k - j : ℕ) : ℝ) from by rw [Nat.cast_sub (le_of_lt hlt)]]
        exact ne_of_gt (sin_rθ_pos (by omega) (by omega))
      · rw [show ((k : ℝ) - (j : ℝ)) = -(((j - k : ℕ) : ℝ)) from by
          rw [Nat.cast_sub (le_of_lt hgt)]; ring, neg_mul, neg_div, Real.sin_neg]
        exact neg_ne_zero.mpr (ne_of_gt (sin_rθ_pos (by omega) (by omega)))
    have hApB : Real.sin ((k : ℝ) * Real.pi / (2 * d) + (j : ℝ) * Real.pi / (2 * d)) ≠ 0 := by
      rw [show (k : ℝ) * Real.pi / (2 * d) + (j : ℝ) * Real.pi / (2 * d)
          = ((k + j : ℕ) : ℝ) * Real.pi / (2 * d) from by push_cast; ring]
      exact ne_of_gt (sin_rθ_pos (by omega) (by omega))
    have h2A : Real.sin (2 * ((k : ℝ) * Real.pi / (2 * d))) ≠ 0 := by
      rw [show 2 * ((k : ℝ) * Real.pi / (2 * d)) = 2 * k * Real.pi / (2 * d) from by ring]; exact h2k
    rw [one_div, inv_sin_sq_sub_sin_sq hAB hApB h2A,
      show (k : ℝ) * Real.pi / (2 * d) - (j : ℝ) * Real.pi / (2 * d)
        = ((k : ℝ) - j) * Real.pi / (2 * d) from by ring,
      show (k : ℝ) * Real.pi / (2 * d) + (j : ℝ) * Real.pi / (2 * d)
        = ((k : ℝ) + j) * Real.pi / (2 * d) from by ring,
      show 2 * ((k : ℝ) * Real.pi / (2 * d)) = 2 * k * Real.pi / (2 * d) from by ring]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hmem : k ∈ Finset.range (d + 1) := by simp only [Finset.mem_range]; omega
  have hjkterm : Real.cot (((k : ℝ) - k) * Real.pi / (2 * d)) + Real.cot (((k : ℝ) + k) * Real.pi / (2 * d))
      = Real.cot (2 * k * Real.pi / (2 * d)) := by
    rw [sub_self, zero_mul, zero_div, cot_zero', zero_add,
      show ((k : ℝ) + k) * Real.pi / (2 * d) = 2 * k * Real.pi / (2 * d) from by ring]
  have hS : ∑ j ∈ (Finset.range (d + 1)).erase k,
        (Real.cot (((k : ℝ) - j) * Real.pi / (2 * d)) + Real.cot (((k : ℝ) + j) * Real.pi / (2 * d)))
      = Real.cot (2 * k * Real.pi / (2 * d)) := by
    have hcf := cot_full_sum hk0 hkd
    rw [← Finset.sum_erase_add (Finset.range (d + 1)) _ hmem, hjkterm] at hcf
    linarith
  rw [hS, Real.cot_eq_cos_div_sin, div_div, sq]

-- SGN value in ξ form
lemma sgn_val (θ : ℝ) :
    Real.cos (2 * θ) / Real.sin (2 * θ) ^ 2
      = (1 - 2 * Real.sin θ ^ 2) / (4 * Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2)) := by
  rw [Real.cos_two_mul, sin_two_mul_sq,
    show 2 * Real.cos θ ^ 2 - 1 = 1 - 2 * Real.sin θ ^ 2 from by
      nlinarith [Real.sin_sq_add_cos_sq θ]]

-- R_k bound
lemma Rk_bound {d k : ℕ} (hd : 3 ≤ d) (hk0 : 0 < k) (hkd : k < d) :
    ∑ j ∈ Finset.Ico (k + 1) (d + 1),
        1 / (Real.sin (j * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
      ≤ 3 * Real.cos (Real.pi / d) / Real.sin (Real.pi / d) ^ 2
        + 1 / (1 - Real.sin (k * Real.pi / (2 * d)) ^ 2) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [Finset.sum_Ico_succ_top (by omega : k + 1 ≤ d)]
  have hfd : Real.sin ((d : ℝ) * Real.pi / (2 * d)) ^ 2 = 1 := by
    rw [show (d : ℝ) * Real.pi / (2 * d) = Real.pi / 2 from by field_simp, Real.sin_pi_div_two, one_pow]
  rw [hfd]
  gcongr
  exact tk_plus_le_cos hd hk0 hkd

-- d sin(π/d) ≥ 3 for d ≥ 7 (so d² sin²(π/d) ≥ 9), via the cubic sine bound.
lemma dsin_ge {d : ℕ} (hd : 7 ≤ d) : (3 : ℝ) ≤ (d : ℝ) * Real.sin (Real.pi / d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd7 : (7 : ℝ) ≤ d := by exact_mod_cast hd
  have hcubic : Real.pi / d - (Real.pi / d) ^ 3 / 6 < Real.sin (Real.pi / d) :=
    Real.sin_gt_sub_cube (by positivity)
  have h1 : Real.pi - Real.pi ^ 3 / (6 * d ^ 2) < (d : ℝ) * Real.sin (Real.pi / d) := by
    have hm := mul_lt_mul_of_pos_left hcubic hd0
    rwa [show (d : ℝ) * (Real.pi / d - (Real.pi / d) ^ 3 / 6) = Real.pi - Real.pi ^ 3 / (6 * d ^ 2)
      from by field_simp] at hm
  have hp3 : Real.pi ^ 3 / (6 * d ^ 2) ≤ Real.pi ^ 3 / 294 := by
    gcongr; nlinarith [hd7]
  have hpisq : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
  have hpicube : Real.pi ^ 3 ≤ 32 := by nlinarith [Real.pi_lt_d4, Real.pi_pos, hpisq]
  nlinarith [h1, hp3, hpicube, Real.pi_gt_d4]

-- Endpoint bound (A): at ξ_k = 1/2
lemma endpoint_A {d : ℕ} (hd : 4 ≤ d) :
    6 * Real.cos (Real.pi / d) / Real.sin (Real.pi / d) ^ 2 + 4 ≤ (5 / 6) * (d : ℝ) ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hsinpd_pos : 0 < Real.sin (Real.pi / d) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [div_lt_iff₀ hd0]; nlinarith [Real.pi_pos, (show (4:ℝ) ≤ d from by exact_mod_cast hd)])
  have hS : (0 : ℝ) < Real.sin (Real.pi / d) ^ 2 := pow_pos hsinpd_pos 2
  have key : 6 * Real.cos (Real.pi / d) + 4 * Real.sin (Real.pi / d) ^ 2
      ≤ (5 / 6) * (d : ℝ) ^ 2 * Real.sin (Real.pi / d) ^ 2 := by
    rcases Nat.lt_or_ge d 5 with h4 | h5
    · interval_cases d
      rw [show ((4 : ℕ) : ℝ) = 4 from by norm_num, Real.cos_pi_div_four, Real.sin_pi_div_four]
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    · have h9 := nine_cos_le (by omega : 3 ≤ d)
      have hdR : (5 : ℝ) ≤ d := by exact_mod_cast h5
      nlinarith [h9, hS, sq_nonneg ((d : ℝ) - 5)]
  calc 6 * Real.cos (Real.pi / d) / Real.sin (Real.pi / d) ^ 2 + 4
      = (6 * Real.cos (Real.pi / d) + 4 * Real.sin (Real.pi / d) ^ 2) / Real.sin (Real.pi / d) ^ 2 := by
        field_simp
    _ ≤ ((5 / 6) * (d : ℝ) ^ 2 * Real.sin (Real.pi / d) ^ 2) / Real.sin (Real.pi / d) ^ 2 := by gcongr
    _ = (5 / 6) * (d : ℝ) ^ 2 := by field_simp

-- Endpoint bound (B): at ξ_k = ξ_1
lemma endpoint_B {d : ℕ} (hd : 4 ≤ d) :
    (4 + 3 * Real.cos (Real.pi / d)) / Real.sin (Real.pi / d) ^ 2 ≤ (5 / 6) * (d : ℝ) ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hsinpd_pos : 0 < Real.sin (Real.pi / d) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [div_lt_iff₀ hd0]; nlinarith [Real.pi_pos, (show (4:ℝ) ≤ d from by exact_mod_cast hd)])
  have hS : (0 : ℝ) < Real.sin (Real.pi / d) ^ 2 := pow_pos hsinpd_pos 2
  have hcos1 : Real.cos (Real.pi / d) ≤ 1 := Real.cos_le_one _
  have key : 4 + 3 * Real.cos (Real.pi / d) ≤ (5 / 6) * (d : ℝ) ^ 2 * Real.sin (Real.pi / d) ^ 2 := by
    rcases Nat.lt_or_ge d 7 with h6 | h7
    · interval_cases d
      · rw [show ((4 : ℕ) : ℝ) = 4 from by norm_num, Real.cos_pi_div_four, Real.sin_pi_div_four]
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      · rw [show ((5 : ℕ) : ℝ) = 5 from by norm_num, Real.cos_pi_div_five]
        have hsin5 : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := by
          have := Real.sin_sq_add_cos_sq (Real.pi / 5)
          rw [Real.cos_pi_div_five] at this
          nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), this]
        rw [hsin5]
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
      · rw [show ((6 : ℕ) : ℝ) = 6 from by norm_num, Real.cos_pi_div_six, Real.sin_pi_div_six]
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    · have hds := dsin_ge h7
      have h9 : (9 : ℝ) ≤ (d : ℝ) ^ 2 * Real.sin (Real.pi / d) ^ 2 := by
        nlinarith [hds, hsinpd_pos, mul_nonneg (show (0:ℝ) ≤ (d:ℝ)*Real.sin (Real.pi/d) - 3 by linarith)
          (show (0:ℝ) ≤ (d:ℝ)*Real.sin (Real.pi/d) + 3 by linarith)]
      nlinarith [h9, hcos1]
  rw [div_le_iff₀ hS]; exact key

/-- Convexity of `f(y) = 1/(4y) + 7/(4(1-y))`: on `[a,b] ⊆ (0,1)` it is bounded by
the max of its endpoint values. -/
lemma f_le_max {a x b : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) (hb1 : b < 1) :
    1 / (4 * x) + 7 / (4 * (1 - x))
      ≤ max (1 / (4 * a) + 7 / (4 * (1 - a))) (1 / (4 * b) + 7 / (4 * (1 - b))) := by
  have hx0 : 0 < x := lt_of_lt_of_le ha hax
  have hb0 : 0 < b := lt_of_lt_of_le hx0 hxb
  have hx1 : (0 : ℝ) < 1 - x := by linarith [lt_of_le_of_lt hxb hb1]
  have ha1 : (0 : ℝ) < 1 - a := by linarith [lt_of_le_of_lt (le_trans hax hxb) hb1]
  have hb1' : (0 : ℝ) < 1 - b := by linarith
  have hEg : 0 ≤ (b - x) * (1 / (4 * a) - 1 / (4 * x)) + (x - a) * (1 / (4 * b) - 1 / (4 * x)) := by
    rw [show (b - x) * (1 / (4 * a) - 1 / (4 * x)) + (x - a) * (1 / (4 * b) - 1 / (4 * x))
        = (x - a) * (b - x) * (b - a) / (4 * x * a * b) from by field_simp; ring]
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by positivity)
  have hEh : 0 ≤ (b - x) * (7 / (4 * (1 - a)) - 7 / (4 * (1 - x)))
      + (x - a) * (7 / (4 * (1 - b)) - 7 / (4 * (1 - x))) := by
    rw [show (b - x) * (7 / (4 * (1 - a)) - 7 / (4 * (1 - x)))
          + (x - a) * (7 / (4 * (1 - b)) - 7 / (4 * (1 - x)))
        = 7 * (x - a) * (b - x) * (b - a) / (4 * (1 - x) * (1 - a) * (1 - b)) from by field_simp; ring]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
      (by linarith)) (by positivity)
  set fx := 1 / (4 * x) + 7 / (4 * (1 - x)) with hfx
  set fa := 1 / (4 * a) + 7 / (4 * (1 - a)) with hfa
  set fb := 1 / (4 * b) + 7 / (4 * (1 - b)) with hfb
  have hE : (b - a) * fx ≤ (b - x) * fa + (x - a) * fb := by rw [hfx, hfa, hfb]; nlinarith [hEg, hEh]
  rcases eq_or_lt_of_le (le_trans hax hxb) with hab | hab
  · have hxa : x = a := le_antisymm (by linarith) hax
    have hfxa : fx = fa := by rw [hfx, hfa, hxa]
    rw [hfxa]; exact le_max_left _ _
  · have hba : 0 < b - a := by linarith
    have hbx : 0 ≤ b - x := by linarith
    have hxa : 0 ≤ x - a := by linarith
    have : (b - a) * fx ≤ (b - a) * max fa fb := by
      calc (b - a) * fx ≤ (b - x) * fa + (x - a) * fb := hE
        _ ≤ (b - x) * max fa fb + (x - a) * max fa fb := by
            apply add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hbx)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hxa)
        _ = (b - a) * max fa fb := by ring
    exact le_of_mul_le_mul_left this hba

/-- **Part (iii), the case `k ≤ d/2`**: `T_k = L_k + R_k ≤ (5/6) d²` for `d ≥ 4`. -/
theorem Tk_sharp {d k : ℕ} (hd : 4 ≤ d) (hk0 : 0 < k) (hkhalf : 2 * k ≤ d) :
    (∑ j ∈ Finset.Ico 0 k,
        1 / (Real.sin (k * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2))
    + (∑ j ∈ Finset.Ico (k + 1) (d + 1),
        1 / (Real.sin (j * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2))
      ≤ (5 / 6) * (d : ℝ) ^ 2 := by
  have hkd : k < d := by omega
  have hd3 : 3 ≤ d := by omega
  have hsgn := signed_node_sum hk0 hkd
  obtain ⟨hξk0, hξk1⟩ := sin_sq_bounds hk0 hkd
  set ξ : ℕ → ℝ := fun j => Real.sin (j * Real.pi / (2 * d)) ^ 2 with hξ
  -- SGN split: erase-sum = L - R
  have hset : (Finset.range (d + 1)).erase k = Finset.Ico 0 k ∪ Finset.Ico (k + 1) (d + 1) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 0 k) (Finset.Ico (k + 1) (d + 1)) := by
    rw [Finset.disjoint_left]; intro j hj hj'; simp only [Finset.mem_Ico] at hj hj'; omega
  have hRneg : ∑ j ∈ Finset.Ico (k + 1) (d + 1), 1 / (ξ k - ξ j)
      = -∑ j ∈ Finset.Ico (k + 1) (d + 1), 1 / (ξ j - ξ k) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _; rw [show ξ k - ξ j = -(ξ j - ξ k) from by ring, div_neg]
  have hLR : (∑ j ∈ Finset.Ico 0 k, 1 / (ξ k - ξ j))
      - (∑ j ∈ Finset.Ico (k + 1) (d + 1), 1 / (ξ j - ξ k))
      = Real.cos (2 * k * Real.pi / (2 * d)) / Real.sin (2 * k * Real.pi / (2 * d)) ^ 2 := by
    rw [← hsgn, hset, Finset.sum_union hdisj, hRneg]; abel
  -- SGN in ξ form
  have hsgnval : Real.cos (2 * k * Real.pi / (2 * d)) / Real.sin (2 * k * Real.pi / (2 * d)) ^ 2
      = (1 - 2 * ξ k) / (4 * ξ k * (1 - ξ k)) := by
    rw [show (2 : ℝ) * k * Real.pi / (2 * d) = 2 * (k * Real.pi / (2 * d)) from by ring, sgn_val]
  -- R bound
  have hRb : ∑ j ∈ Finset.Ico (k + 1) (d + 1), 1 / (ξ j - ξ k)
      ≤ 3 * Real.cos (Real.pi / d) / Real.sin (Real.pi / d) ^ 2 + 1 / (1 - ξ k) := Rk_bound hd3 hk0 hkd
  -- assemble: L + R = SGN + 2R
  have hLReq : (∑ j ∈ Finset.Ico 0 k, 1 / (ξ k - ξ j))
      + (∑ j ∈ Finset.Ico (k + 1) (d + 1), 1 / (ξ j - ξ k))
      = (1 - 2 * ξ k) / (4 * ξ k * (1 - ξ k))
        + 2 * ∑ j ∈ Finset.Ico (k + 1) (d + 1), 1 / (ξ j - ξ k) := by
    rw [hsgnval] at hLR; linarith [hLR]
  rw [hLReq]
  -- ≤ 6cos/sin² + [ (1-2ξ)/(4ξ(1-ξ)) + 2/(1-ξ) ] = 6cos/sin² + 1/(4ξ) + 7/(4(1-ξ))
  have hstep : (1 - 2 * ξ k) / (4 * ξ k * (1 - ξ k))
        + 2 * ∑ j ∈ Finset.Ico (k + 1) (d + 1), 1 / (ξ j - ξ k)
      ≤ 6 * Real.cos (Real.pi / d) / Real.sin (Real.pi / d) ^ 2
        + (1 / (4 * ξ k) + 7 / (4 * (1 - ξ k))) := by
    have hne1 : ξ k ≠ 0 := ne_of_gt hξk0
    have hne2 : (1 : ℝ) - ξ k ≠ 0 := ne_of_gt (by linarith [hξk1])
    have halg : (1 - 2 * ξ k) / (4 * ξ k * (1 - ξ k)) + 2 * (1 / (1 - ξ k))
        = 1 / (4 * ξ k) + 7 / (4 * (1 - ξ k)) := by
      field_simp
      ring
    have h6 : (6 : ℝ) * Real.cos (Real.pi / d) / Real.sin (Real.pi / d) ^ 2
        = 2 * (3 * Real.cos (Real.pi / d) / Real.sin (Real.pi / d) ^ 2) := by ring
    nlinarith [hRb, halg, h6]
  refine le_trans hstep ?_
  -- ξ_1 ≤ ξ_k ≤ 1/2
  have hξ1le : ξ 1 ≤ ξ k := by
    rcases eq_or_lt_of_le (show 1 ≤ k from hk0) with h1 | h1
    · exact le_of_eq (congrArg ξ h1)
    · exact le_of_lt (sin_sq_mono (d := d) (i := 1) (j := k) h1 (by omega))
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
  -- positivity of ξ 1, and the arg simplification
  have harg1 : ((1 : ℕ) : ℝ) * Real.pi / (2 * d) = Real.pi / (2 * d) := by push_cast; ring
  have hsh : 0 < Real.sin (Real.pi / (2 * d)) := by
    have := sin_rθ_pos (d := d) (r := 1) (by omega) (by omega); rwa [harg1] at this
  have hch : 0 < Real.cos (Real.pi / (2 * d)) := by
    have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hdR : (4:ℝ) ≤ d := by exact_mod_cast hd
    have hpos : (0:ℝ) < Real.pi / (2 * d) := by positivity
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨by linarith [Real.pi_pos], ?_⟩
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hξ10 : 0 < ξ 1 := by simp only [hξ, harg1]; positivity
  -- f(ξ_k) ≤ max{f(ξ_1), f(1/2)}
  have hf := f_le_max hξ10 hξ1le hξkhalf (show (1:ℝ)/2 < 1 by norm_num)
  -- f(1/2) = 4
  have hf2 : 1 / (4 * (1/2:ℝ)) + 7 / (4 * (1 - 1/2)) = 4 := by norm_num
  -- f(ξ_1) = (4 - 3cos(π/d))/sin²(π/d)
  have hsin2 : Real.sin (Real.pi / d) ^ 2
      = 4 * Real.sin (Real.pi / (2*d)) ^ 2 * Real.cos (Real.pi / (2*d)) ^ 2 := by
    rw [show Real.pi / d = 2 * (Real.pi / (2*d)) from by field_simp, Real.sin_two_mul]; ring
  have hcosd : Real.cos (Real.pi / d) = 1 - 2 * Real.sin (Real.pi / (2*d)) ^ 2 := by
    rw [show Real.pi / d = 2 * (Real.pi / (2*d)) from by field_simp, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (Real.pi / (2*d))
  have hident : (1:ℝ) - Real.sin (Real.pi / (2*d)) ^ 2 = Real.cos (Real.pi / (2*d)) ^ 2 := by
    linear_combination -Real.sin_sq_add_cos_sq (Real.pi / (2*d))
  have hf1 : 1 / (4 * ξ 1) + 7 / (4 * (1 - ξ 1))
      = (4 - 3 * Real.cos (Real.pi / d)) / Real.sin (Real.pi / d) ^ 2 := by
    simp only [hξ, harg1]
    rw [hsin2, hcosd, hident,
      show (4:ℝ) - 3 * (1 - 2 * Real.sin (Real.pi / (2*d)) ^ 2)
        = Real.cos (Real.pi / (2*d)) ^ 2 + 7 * Real.sin (Real.pi / (2*d)) ^ 2 from by
          linear_combination -Real.sin_sq_add_cos_sq (Real.pi / (2*d))]
    have hsh2 : Real.sin (Real.pi / (2*d)) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hsh)
    have hch2 : Real.cos (Real.pi / (2*d)) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hch)
    field_simp
  -- finish via endpoint bounds
  have hSpd : (0:ℝ) < Real.sin (Real.pi / d) ^ 2 := by
    rw [hsin2]; positivity
  calc 6 * Real.cos (Real.pi / d) / Real.sin (Real.pi / d) ^ 2
        + (1 / (4 * ξ k) + 7 / (4 * (1 - ξ k)))
      ≤ 6 * Real.cos (Real.pi / d) / Real.sin (Real.pi / d) ^ 2
        + max (1 / (4 * ξ 1) + 7 / (4 * (1 - ξ 1))) (1 / (4 * (1/2:ℝ)) + 7 / (4 * (1 - 1/2))) := by
        linarith [hf]
    _ ≤ (5 / 6) * (d : ℝ) ^ 2 := by
        rw [hf1, hf2]
        rcases le_total ((4 - 3 * Real.cos (Real.pi / d)) / Real.sin (Real.pi / d) ^ 2) (4:ℝ) with h | h
        · rw [max_eq_right h]; exact endpoint_A hd
        · rw [max_eq_left h, ← add_div,
            show 6 * Real.cos (Real.pi / d) + (4 - 3 * Real.cos (Real.pi / d))
              = 4 + 3 * Real.cos (Real.pi / d) from by ring]
          exact endpoint_B hd

/-- **Part (iii), all interior `k`**: `T_k ≤ (5/6) d²` for every `0 < k < d`, `d ≥ 4`.
The case `k > d/2` follows from `Tk_sharp` at `d - k` by the reflection `j ↦ d - j`
(`ξ_{d-j} = 1 - ξ_j`), which swaps the lower and upper sums. -/
theorem Tk_sharp_all {d k : ℕ} (hd : 4 ≤ d) (hk0 : 0 < k) (hkd : k < d) :
    (∑ j ∈ Finset.Ico 0 k,
        1 / (Real.sin (k * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2))
    + (∑ j ∈ Finset.Ico (k + 1) (d + 1),
        1 / (Real.sin (j * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2))
      ≤ (5 / 6) * (d : ℝ) ^ 2 := by
  rcases le_or_gt (2 * k) d with h | h
  · exact Tk_sharp hd hk0 h
  · -- k > d/2: reflect to m = d - k
    have hLkRm : ∑ j ∈ Finset.Ico 0 k,
          1 / (Real.sin (k * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2)
        = ∑ j ∈ Finset.Ico ((d - k) + 1) (d + 1),
          1 / (Real.sin (j * Real.pi / (2 * d)) ^ 2 - Real.sin (((d - k : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2) := by
      refine Finset.sum_nbij' (fun j => d - j) (fun j => d - j) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj
        rw [one_sub_sin_sq (d := d) (i := j) (by omega) (by omega),
          one_sub_sin_sq (d := d) (i := k) (by omega) (by omega)]
        congr 1; ring
    have hRkLm : ∑ j ∈ Finset.Ico (k + 1) (d + 1),
          1 / (Real.sin (j * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
        = ∑ j ∈ Finset.Ico 0 (d - k),
          1 / (Real.sin (((d - k : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2) := by
      refine Finset.sum_nbij' (fun j => d - j) (fun j => d - j) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj
        rw [one_sub_sin_sq (d := d) (i := k) (by omega) (by omega),
          one_sub_sin_sq (d := d) (i := j) (by omega) (by omega)]
        congr 1; ring
    rw [hLkRm, hRkLm]
    have hTm := Tk_sharp hd (show 0 < d - k by omega) (show 2 * (d - k) ≤ d by omega)
    linarith [hTm]

end ApproxDegOr
