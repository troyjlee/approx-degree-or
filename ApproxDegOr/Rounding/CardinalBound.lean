import ApproxDegOr.Rounding.LagrangeValue
import ApproxDegOr.Rounding.SignedSum

set_option linter.style.header false

/-!
# The concrete sharp cardinal bound `L_k(w) ≤ 1.190` (`prop:sharpthreshold` (iv))

Instantiates the abstract `abs_basis_le_sharp` (LagrangeValue.lean) on the
Chebyshev grid `ξ_j = sin²(jπ/2d)`:

* `grid_gap_ge` / `grid_gap_abs` — every grid difference dominates the first
  gap `sin²(π/2d)`, since `ξ_k - ξ_j = sin((k-j)h)·sin((k+j)h)` and both sine
  factors are minimized at the endpoint (`sin_endpoint_ge`);
* `min_gap_sharp` — `d ≥ 4`, `N ≥ (729/128)d²` give
  `N sin²(π/2d) ≥ (9/4)·(729/128) = 6561/512` via `sin(π/2d) ≥ 3/(2d)`;
* `abs_spacing_sum_le` — the absolute spacing sum is the two-block `T_k` of
  `Tk_sharp_all`, hence `≤ (5/6)d²`;
* `cardinal_bound_sharp` — the concrete `|L_k(w)| ≤ 1.190`.
-/

namespace ApproxDegOr

open Real Finset

/-- Any grid difference dominates the first gap: for `j < k ≤ d`,
`ξ_k - ξ_j = sin((k-j)h)·sin((k+j)h) ≥ sin²(π/2d)` with `h = π/(2d)`. -/
lemma grid_gap_ge {d j k : ℕ} (hd : 0 < d) (hjk : j < k) (hkd : k ≤ d) :
    Real.sin (Real.pi / (2 * d)) ^ 2
      ≤ Real.sin (k * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2 := by
  have h1 : Real.sin (Real.pi / (2 * d)) ≤ Real.sin (((k - j : ℕ)) * Real.pi / (2 * d)) := by
    have := sin_endpoint_ge (d := d) (a := 1) (q := k - j) hd (by omega) (by omega)
    simpa using this
  have h2 : Real.sin (Real.pi / (2 * d)) ≤ Real.sin (((k + j : ℕ)) * Real.pi / (2 * d)) := by
    have := sin_endpoint_ge (d := d) (a := 1) (q := k + j) hd (by omega) (by omega)
    simpa using this
  have hs0 : 0 < Real.sin (Real.pi / (2 * d)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have hcast1 : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by
    push_cast [Nat.cast_sub hjk.le]; ring
  rw [sin_sq_sub_sin_sq,
      show (k : ℝ) * Real.pi / (2 * d) - (j : ℝ) * Real.pi / (2 * d)
        = ((k : ℝ) - (j : ℝ)) * Real.pi / (2 * d) from by ring,
      show (k : ℝ) * Real.pi / (2 * d) + (j : ℝ) * Real.pi / (2 * d)
        = ((k : ℝ) + (j : ℝ)) * Real.pi / (2 * d) from by ring,
      ← hcast1, show (k : ℝ) + (j : ℝ) = ((k + j : ℕ) : ℝ) from by push_cast; ring,
      pow_two]
  exact mul_le_mul h1 h2 hs0.le (le_trans hs0.le h1)

/-- Absolute-value form of the grid-gap bound (any `j ≠ k`, both `≤ d`). -/
lemma grid_gap_abs {d j k : ℕ} (hd : 0 < d) (hj : j ≤ d) (hk : k ≤ d) (hne : j ≠ k) :
    Real.sin (Real.pi / (2 * d)) ^ 2
      ≤ |Real.sin (k * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2| := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hge := grid_gap_ge hd h hk
    rw [abs_of_nonneg (le_trans (sq_nonneg _) hge)]
    exact hge
  · have hge := grid_gap_ge hd h hj
    rw [abs_sub_comm, abs_of_nonneg (le_trans (sq_nonneg _) hge)]
    exact hge

/-- **Sharp-regime minimal gap.**  For `d ≥ 4` and `N ≥ (729/128)d²`,
`N sin²(π/2d) ≥ (9/4)·(729/128) = 6561/512`, via `sin(π/2d) ≥ 3/(2d)`
(cubic Taylor: `π - π³/(24d²) ≥ 3` for `d ≥ 4`). -/
lemma min_gap_sharp {d : ℕ} {N : ℝ} (hd : 4 ≤ d) (hN : 729 / 128 * (d : ℝ) ^ 2 ≤ N) :
    6561 / 512 ≤ N * Real.sin (Real.pi / (2 * d)) ^ 2 := by
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hπl := Real.pi_gt_d4
  have hπu := Real.pi_lt_d4
  have hπ3 : Real.pi ^ 3 ≤ 32 :=
    le_trans (pow_le_pow_left₀ Real.pi_pos.le hπu.le 3) (by norm_num)
  have hd2 : (16 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith [hd4, sq_nonneg ((d : ℝ) - 4)]
  have hcube := Real.sin_gt_sub_cube (show (0 : ℝ) < Real.pi / (2 * d) by positivity)
  have hkey : 3 / (2 * (d : ℝ)) ≤ Real.pi / (2 * (d : ℝ)) - (Real.pi / (2 * (d : ℝ))) ^ 3 / 6 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ)),
      show (Real.pi / (2 * (d : ℝ)) - (Real.pi / (2 * (d : ℝ))) ^ 3 / 6) * (2 * (d : ℝ))
        = Real.pi - Real.pi ^ 3 / (24 * (d : ℝ) ^ 2) from by field_simp; ring]
    have hfrac : Real.pi ^ 3 / (24 * (d : ℝ) ^ 2) ≤ 1 / 12 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hπ3, hd2]
    linarith
  have hs32 : 3 / (2 * (d : ℝ)) ≤ Real.sin (Real.pi / (2 * d)) := by linarith
  have hsq : 9 / (4 * (d : ℝ) ^ 2) ≤ Real.sin (Real.pi / (2 * d)) ^ 2 := by
    have hmul := mul_le_mul hs32 hs32 (by positivity) (le_trans (by positivity) hs32)
    calc 9 / (4 * (d : ℝ) ^ 2) = 3 / (2 * (d : ℝ)) * (3 / (2 * (d : ℝ))) := by
          field_simp; norm_num
      _ ≤ Real.sin (Real.pi / (2 * d)) * Real.sin (Real.pi / (2 * d)) := hmul
      _ = Real.sin (Real.pi / (2 * d)) ^ 2 := (pow_two _).symm
  have hprod : 729 / 128 * (d : ℝ) ^ 2 * (9 / (4 * (d : ℝ) ^ 2)) = 6561 / 512 := by
    field_simp; norm_num
  have := mul_le_mul hN hsq (by positivity) (le_trans (by positivity) hN)
  linarith [this, hprod.symm.le, hprod.le]

/-- The absolute spacing sum on the grid is the two-block `T_k` of
`Tk_sharp_all`, hence `≤ (5/6)d²`. -/
lemma abs_spacing_sum_le {d k : ℕ} (hd : 4 ≤ d) (hk0 : 0 < k) (hkd : k < d) :
    ∑ j ∈ (Finset.range (d + 1)).erase k,
        1 / |Real.sin (k * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2|
      ≤ 5 / 6 * (d : ℝ) ^ 2 := by
  have hset : (Finset.range (d + 1)).erase k = Finset.Ico 0 k ∪ Finset.Ico (k + 1) (d + 1) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 0 k) (Finset.Ico (k + 1) (d + 1)) := by
    rw [Finset.disjoint_left]; intro j hj hj'
    simp only [Finset.mem_Ico] at hj hj'; omega
  rw [hset, Finset.sum_union hdisj]
  have h1 : ∑ j ∈ Finset.Ico 0 k,
      1 / |Real.sin (k * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2|
      = ∑ j ∈ Finset.Ico 0 k,
      1 / (Real.sin (k * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Ico] at hj
    rw [abs_of_pos (sub_pos.mpr (sin_sq_mono (d := d) (i := j) (j := k) hj.2 hkd.le))]
  have h2 : ∑ j ∈ Finset.Ico (k + 1) (d + 1),
      1 / |Real.sin (k * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2|
      = ∑ j ∈ Finset.Ico (k + 1) (d + 1),
      1 / (Real.sin (j * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Ico] at hj
    rw [abs_sub_comm,
      abs_of_pos (sub_pos.mpr (sin_sq_mono (d := d) (i := k) (j := j) (by omega) (by omega)))]
  rw [h1, h2]
  exact Tk_sharp_all hd hk0 hkd

/-- **The concrete sharp cardinal bound** (`prop:sharpthreshold` (iv),
certificate side).  On the Chebyshev grid `ξ_j = sin²(jπ/2d)` with nodes `t_j`
within `1` of the targets `N ξ_j` (rounding + unit displacement), `d ≥ 4`,
interior `k`, `N ≥ (729/128)d²`, and evaluation point `w` with `|w - t_k| ≤ 1`:
`|L_k(w)| ≤ 1.190`. -/
theorem cardinal_bound_sharp {d k : ℕ} {N w : ℝ} {t : ℕ → ℝ}
    (hd : 4 ≤ d) (hk0 : 0 < k) (hkd : k < d) (hN : 729 / 128 * (d : ℝ) ^ 2 ≤ N)
    (hclose : ∀ j ∈ Finset.range (d + 1), |t j - N * Real.sin (j * Real.pi / (2 * d)) ^ 2| ≤ 1)
    (hw : |w - t k| ≤ 1) :
    |(Lagrange.basis (Finset.range (d + 1)) t k).eval w| ≤ 119 / 100 := by
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by nlinarith [sq_nonneg ((d : ℝ) - 4)]) hN
  have hkmem : k ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  refine abs_basis_le_sharp (ξ := fun j : ℕ => Real.sin (j * Real.pi / (2 * d)) ^ 2)
    (d := (d : ℝ)) w hN0 hN hclose hkmem (fun j hj => ?_) ?_ hw
  · have hj' : j ≤ d ∧ j ≠ k := by
      simp only [Finset.mem_erase, Finset.mem_range] at hj
      omega
    calc (6561 / 512 : ℝ) ≤ N * Real.sin (Real.pi / (2 * d)) ^ 2 := min_gap_sharp hd hN
      _ ≤ N * |Real.sin (k * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2| :=
          mul_le_mul_of_nonneg_left
            (grid_gap_abs (by omega) hj'.1 (by omega) hj'.2) hN0.le
  · exact abs_spacing_sum_le hd hk0 hkd

end ApproxDegOr
