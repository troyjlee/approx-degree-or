import ApproxDegOr.Rounding.Windows

set_option linter.style.header false

/-!
# `prop:sharpthreshold` from the rounding data alone (`sharp_mirror_rounded`)

The corollary massaging: all angular hypotheses of `sharp_mirror` are
constructed here from the rounding geometry.  Given only

* an oscillating interpolant `D` on nodes `t_j` within `1` of the Chebyshev
  targets `N ξ_j` (`hclose`), with exact endpoints `t_0 = 0`, `t_d = N`,
* the reduced orientation `δ_k = t_k - N ξ_k ≤ 0` at the interior node `k`,

the mirror bound `σ_k D(t_k - 1) ≤ 1 - 0.55 κ_k/N²` follows: the angles
`φ_i` come from `displacement_window` (zero at the endpoints), the mirror
point `w = t_k - 1` satisfies `|w - N ξ_k| = 1 + u` with `u = -δ_k ∈ [0,1]`,
its angle is nonpositive by monotonicity, and the windows convert to the
division forms of `sharp_mirror` (`dΔ/2 ≤ 0.131` via `N λ_k ≥ 16.106 d`).
-/

namespace ApproxDegOr

open Real Finset Polynomial

/-- The grid targets are the `xNode`-values: `x(jπ/d) = N sin²(jπ/2d)`. -/
lemma xNode_grid {N : ℝ} {d : ℕ} (hd : (d : ℝ) ≠ 0) (j : ℕ) :
    xNode N (j * Real.pi / d) = N * Real.sin (j * Real.pi / (2 * d)) ^ 2 := by
  unfold xNode
  rw [show (j : ℝ) * Real.pi / d = 2 * ((j : ℝ) * Real.pi / (2 * d)) from by field_simp,
    Real.cos_two_mul]
  linear_combination (-N) * Real.sin_sq_add_cos_sq ((j : ℝ) * Real.pi / (2 * d))

lemma xNode_zero (N : ℝ) : xNode N 0 = 0 := by simp [xNode]

lemma xNode_pi (N : ℝ) : xNode N Real.pi = N := by
  unfold xNode
  rw [Real.cos_pi]
  ring

set_option maxHeartbeats 1000000 in
-- The single proof assembles every geometric hypothesis of `sharp_mirror`;
-- the accumulated context needs extra heartbeats.
/-- **`prop:sharpthreshold` from the rounding data.**  For `d ≥ 4`,
`N ≥ (729/128)d²`, an oscillating interpolant `D` (`D(t_i) = (-1)^{d+i}`,
`deg ≤ d`) on nodes within `1` of the Chebyshev targets with exact endpoints,
and the reduced orientation `t_k ≤ N ξ_k` at the interior node `k`:
`σ_k D(t_k - 1) ≤ 1 - 0.55·(2d²/λ_k²)/N²`. -/
theorem sharp_mirror_rounded {d k : ℕ} {N : ℝ} {t : ℕ → ℝ} {D : ℝ[X]}
    (hd : 4 ≤ d) (hk0 : 0 < k) (hkd : k < d)
    (hNreg : 729 / 128 * (d : ℝ) ^ 2 ≤ N)
    (hDdeg : D.natDegree ≤ d)
    (hDval : ∀ i, i ≤ d → D.eval (t i) = (-1 : ℝ) ^ (d + i))
    (hclose : ∀ j ∈ Finset.range (d + 1), |t j - N * Real.sin (j * Real.pi / (2 * d)) ^ 2| ≤ 1)
    (ht0 : t 0 = 0) (htd : t d = N)
    (hdel : t k ≤ N * Real.sin (k * Real.pi / (2 * d)) ^ 2) :
    (-1 : ℝ) ^ (d + k) * D.eval (t k - 1)
      ≤ 1 - 0.55 * (2 * (d : ℝ) ^ 2 / Real.sin (k * Real.pi / d) ^ 2) / N ^ 2 := by
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hdne : (d : ℝ) ≠ 0 := hd0.ne'
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by nlinarith [sq_nonneg ((d : ℝ) - 4)]) hNreg
  have hπ := Real.pi_pos
  have hmingap : (6561 / 512 : ℝ) ≤ N * Real.sin (Real.pi / (2 * d)) ^ 2 := min_gap_sharp hd hNreg
  -- interior grid values are `≥ 6561/512` and `≤ N - 6561/512`
  have hgrid_lb : ∀ i : ℕ, 0 < i → i ≤ d →
      6561 / 512 ≤ N * Real.sin (i * Real.pi / (2 * d)) ^ 2 := by
    intro i hi0 hid
    have h := grid_gap_ge (by omega : 0 < d) (show 0 < i from hi0) hid
    norm_num at h
    linarith [mul_le_mul_of_nonneg_left h hN0.le, hmingap]
  have hgrid_ub : ∀ i : ℕ, i < d →
      N * Real.sin (i * Real.pi / (2 * d)) ^ 2 ≤ N - 6561 / 512 := by
    intro i hid
    have h1 := one_sub_sin_sq (d := d) (by omega : 0 < d) hid.le
    have h2 := hgrid_lb (d - i) (by omega) (by omega)
    rw [h1] at h2
    nlinarith [h2]
  -- node bounds
  have hnode : ∀ i : ℕ, i ≤ d → |t i - N * Real.sin (i * Real.pi / (2 * d)) ^ 2| ≤ 1 :=
    fun i hid => hclose i (Finset.mem_range.mpr (by omega))
  have hnode_lb : ∀ i : ℕ, 0 < i → i ≤ d → 6561 / 512 - 1 ≤ t i := by
    intro i hi0 hid
    have h := abs_le.mp (hnode i hid)
    linarith [hgrid_lb i hi0 hid, h.1]
  have hnode_ub : ∀ i : ℕ, i < d → t i ≤ N - 6561 / 512 + 1 := by
    intro i hid
    have h := abs_le.mp (hnode i hid.le)
    linarith [hgrid_ub i hid, h.2]
  -- adjacency: consecutive nodes increase (integer gaps at least `6561/512 - 2`)
  have hstep : ∀ i : ℕ, i < d → t i + (6561 / 512 - 2) ≤ t (i + 1) := by
    intro i hi
    have hgap := grid_gap_ge (d := d) (by omega : 0 < d) (by omega : i < i + 1)
      (by omega : i + 1 ≤ d)
    have h1 := abs_le.mp (hnode i (by omega))
    have h2 := abs_le.mp (hnode (i + 1) (by omega))
    nlinarith [mul_le_mul_of_nonneg_left hgap hN0.le, hmingap, h1.2, h2.1]
  have hadj : ∀ i, i < d → t i < t (i + 1) := fun i hi => by linarith [hstep i hi]
  -- angles for the interior nodes, via `displacement_window`
  have hwin : ∀ i, 0 < i → i < d → ∃ ψ : ℝ,
      t i = xNode N (i * Real.pi / d + ψ) ∧ |ψ| ≤ Real.pi / d ∧
      N * Real.sin (i * Real.pi / d) * |ψ| ≤ 2.104 * |t i - xNode N (i * Real.pi / d)| ∧
      1.91 * |t i - xNode N (i * Real.pi / d)| ≤ N * Real.sin (i * Real.pi / d) * |ψ| ∧
      (|t i - xNode N (i * Real.pi / d)| ≤ 1 →
        N * Real.sin (i * Real.pi / d) * |ψ| ≤ 2.049 * |t i - xNode N (i * Real.pi / d)|) := by
    intro i hi0 hid
    apply displacement_window hd hi0 hid hNreg
    · linarith [hnode_lb i hi0 hid.le]
    · linarith [hnode_ub i hid]
    · rw [xNode_grid hdne]
      linarith [hnode i hid.le]
  choose! ψf hψeq hψloc hψup hψlow hψc1 using hwin
  -- the angle function: `ψf` at interior nodes, `0` at the exact endpoints
  set φ : ℕ → ℝ := fun i => if 0 < i ∧ i < d then ψf i else 0 with hφdef
  have hφ_int : ∀ i, 0 < i → i < d → φ i = ψf i := by
    intro i hi0 hid
    simp only [hφdef]
    rw [if_pos ⟨hi0, hid⟩]
  have hφd : φ d = 0 := by
    simp only [hφdef]
    rw [if_neg (by omega)]
  have ht : ∀ i, i ≤ d → t i = xNode N (i * Real.pi / d + φ i) := by
    intro i hid
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [hφdef]
      rw [if_neg (by omega), ht0,
        show ((0 : ℕ) : ℝ) * Real.pi / d + 0 = 0 from by push_cast; ring, xNode_zero]
    rcases eq_or_lt_of_le hid with heq | hidlt
    · subst heq
      simp only [hφdef]
      rw [if_neg (by omega), htd,
        show ((i : ℕ) : ℝ) * Real.pi / i + 0 = Real.pi from by
          have : ((i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
          field_simp
          ring, xNode_pi]
    · rw [hφ_int i hi0 hidlt]
      exact hψeq i hi0 hidlt
  -- the `k`-node data
  have hlamk : 0 < Real.sin (k * Real.pi / d) := lam_pos hk0 hkd
  have hNlamk_pos : 0 < N * Real.sin (k * Real.pi / d) := mul_pos hN0 hlamk
  set u : ℝ := N * Real.sin (k * Real.pi / (2 * d)) ^ 2 - t k with hudef
  have hu0 : 0 ≤ u := by rw [hudef]; linarith [hdel]
  have hu1 : u ≤ 1 := by
    have h := (abs_le.mp (hnode k hkd.le)).1
    rw [hudef]
    linarith
  have hck : |t k - xNode N (k * Real.pi / d)| = u := by
    rw [xNode_grid hdne, abs_sub_comm, abs_of_nonneg (by linarith [hdel]), hudef]
  have hφk : |φ k| ≤ 2.049 * u / (N * Real.sin (k * Real.pi / d)) := by
    rw [hφ_int k hk0 hkd, le_div_iff₀ hNlamk_pos]
    have h1 := hψc1 k hk0 hkd (by rw [hck]; exact hu1)
    rw [hck] at h1
    linarith [h1]
  -- the interior penalty windows
  have hφi : ∀ i, k < i → i < d → |φ i| ≤ 2.049 / (N * Real.sin (i * Real.pi / d)) := by
    intro i hik hid
    have hi0 : 0 < i := by omega
    have hlami := lam_pos hi0 hid
    rw [hφ_int i hi0 hid, le_div_iff₀ (mul_pos hN0 hlami)]
    have hci : |t i - xNode N (i * Real.pi / d)| ≤ 1 := by
      rw [xNode_grid hdne]
      exact hnode i hid.le
    have h1 := hψc1 i hi0 hid hci
    have h2 : 2.049 * |t i - xNode N (i * Real.pi / d)| ≤ 2.049 := by linarith [hci]
    linarith [h1, h2]
  -- the mirror point `w = t_k - 1`
  have hw0 : (0 : ℝ) ≤ t k - 1 := by linarith [hnode_lb k hk0 hkd.le]
  have hwN : t k - 1 ≤ N := by linarith [hnode_ub k hkd]
  have hcw_eq : |t k - 1 - xNode N (k * Real.pi / d)| = 1 + u := by
    rw [xNode_grid hdne,
      show t k - 1 - N * Real.sin (k * Real.pi / (2 * d)) ^ 2 = -(1 + u) from by
        rw [hudef]; ring,
      abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + u)]
  obtain ⟨ψw, hweq, hwloc, hwup, hwlow, -⟩ :=
    displacement_window hd hk0 hkd hNreg hw0 hwN (by rw [hcw_eq]; linarith)
  rw [hcw_eq] at hwup hwlow
  -- the mirror angle is nonpositive (inward side)
  have hθk0 : (0 : ℝ) ≤ (k : ℝ) * Real.pi / d := by positivity
  have hθkπ : (k : ℝ) * Real.pi / d + Real.pi / d ≤ Real.pi := by
    have hk1 : ((k : ℝ) + 1) ≤ (d : ℝ) := by
      exact_mod_cast (show k + 1 ≤ d from hkd)
    rw [show (k : ℝ) * Real.pi / d + Real.pi / d = ((k : ℝ) + 1) * Real.pi / d from by ring,
      div_le_iff₀ hd0]
    nlinarith [hπ]
  have hψw_le : ψw ≤ 0 := by
    by_contra hcon
    have hcon' : 0 < ψw := not_le.mp hcon
    have h1 : xNode N ((k : ℝ) * Real.pi / d) ≤ xNode N ((k : ℝ) * Real.pi / d + ψw) := by
      apply xNode_mono hN0.le hθk0 (by linarith)
      have := le_abs_self ψw
      linarith [hwloc, hθkπ]
    rw [← hweq, xNode_grid hdne] at h1
    linarith [hdel]
  have hΔ_abs : |ψw| = -ψw := abs_of_nonpos hψw_le
  have hΔ0 : (0 : ℝ) ≤ -ψw := by linarith [hψw_le]
  have hweq' : t k - 1 = xNode N ((k : ℝ) * Real.pi / d - -ψw) := by
    rw [hweq]
    congr 1
    ring
  have hΔlo : 1.91 * (1 + u) / (N * Real.sin (k * Real.pi / d)) ≤ -ψw := by
    rw [div_le_iff₀ hNlamk_pos]
    rw [hΔ_abs] at hwlow
    linarith [hwlow]
  have hNlamk_lin : 16.106 * (d : ℝ) ≤ N * Real.sin (k * Real.pi / d) := by
    have hlamd := lam_d_ge hd hk0 hkd
    nlinarith [mul_nonneg (sub_nonneg.mpr hNreg) hlamk.le,
      mul_nonneg (sub_nonneg.mpr hlamd) hd0.le, hd4, hd0]
  have hΔhi : (d : ℝ) * -ψw / 2 ≤ 0.131 := by
    rw [hΔ_abs] at hwup
    have h1 : N * Real.sin (k * Real.pi / d) * -ψw ≤ 4.208 := by linarith [hwup, hu1]
    linarith [h1, mul_le_mul_of_nonneg_right hNlamk_lin hΔ0]
  have hwlo : t (k - 1) < t k - 1 := by
    have h := hstep (k - 1) (by omega)
    rw [show k - 1 + 1 = k from by omega] at h
    linarith
  exact sharp_mirror hd hk0 hkd hNreg hadj hDdeg hDval hclose ht hφd hweq' hwlo
    (by linarith) (by rw [show t k - 1 - t k = -1 from by ring]; norm_num)
    hu0 hu1 hΔlo hΔhi hφk hφi

end ApproxDegOr
