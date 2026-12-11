import ApproxDegOr.Rounding.KThreshold
import ApproxDegOr.Rounding.SharpMirrorRounded
import ApproxDegOr.Rounding.SharpInward
import ApproxDegOr.Rounding.ThreeCase

set_option linter.style.header false
-- `show` is used below to beta-reduce applications of the reflected node
-- function; the linter flags this usage style.
set_option linter.style.show false

/-!
# `prop:kthreshold` end-to-end: certification at `N ≥ 3.9 d²` (`main_certifies`)

The `3.9d²` analogues of `sharp_mirror_rounded` / `sharp_inward` /
`sharp_certifies`, and the final combined theorem: for **`d ≥ 3` and
`N ≥ (39/10) d²`**, adjacency-minimal roundings of the Chebyshev targets
certify (`d = 3` is covered by `three_certifies` at every `N`).  This
realizes the threshold of `thm:main`'s proof chain: together with the
variational framework, every `B_P`-minimizing rounding at `n > 3.9 d² + 1`
certifies.
-/

namespace ApproxDegOr

open Real Finset Polynomial

/-- Quantitative adjacency at `3.9d²` from closeness. -/
lemma close_step_39 {d : ℕ} {N : ℝ} {t : ℕ → ℝ} (hd : 4 ≤ d)
    (hNreg : 39 / 10 * (d : ℝ) ^ 2 ≤ N)
    (hclose : ∀ j ∈ Finset.range (d + 1), |t j - N * Real.sin (j * Real.pi / (2 * d)) ^ 2| ≤ 1) :
    ∀ i, i < d → t i + (351 / 40 - 2) ≤ t (i + 1) := by
  intro i hi
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by nlinarith [sq_nonneg ((d : ℝ) - 4)]) hNreg
  have hmingap := min_gap_39 hd hNreg
  have hgap := grid_gap_ge (d := d) (by omega : 0 < d) (by omega : i < i + 1)
    (by omega : i + 1 ≤ d)
  have h1 := abs_le.mp (hclose i (Finset.mem_range.mpr (by omega)))
  have h2 := abs_le.mp (hclose (i + 1) (Finset.mem_range.mpr (by omega)))
  nlinarith [mul_le_mul_of_nonneg_left hgap hN0.le, hmingap, h1.2, h2.1]

set_option maxHeartbeats 1000000 in
-- The single proof assembles every geometric hypothesis of `k_mirror`;
-- the accumulated context needs extra heartbeats.
/-- **`prop:kthreshold` from the rounding data**: `d ≥ 4`, `N ≥ (39/10)d²`,
oscillating interpolant on nodes within `1` of the Chebyshev targets with
exact endpoints, reduced orientation `t_k ≤ N ξ_k` ⟹
`σ_k D(t_k - 1) ≤ 1 - 0.02·κ_k/N²`. -/
theorem k_mirror_rounded {d k : ℕ} {N : ℝ} {t : ℕ → ℝ} {D : ℝ[X]}
    (hd : 4 ≤ d) (hk0 : 0 < k) (hkd : k < d)
    (hNreg : 39 / 10 * (d : ℝ) ^ 2 ≤ N)
    (hDdeg : D.natDegree ≤ d)
    (hDval : ∀ i, i ≤ d → D.eval (t i) = (-1 : ℝ) ^ (d + i))
    (hclose : ∀ j ∈ Finset.range (d + 1), |t j - N * Real.sin (j * Real.pi / (2 * d)) ^ 2| ≤ 1)
    (ht0 : t 0 = 0) (htd : t d = N)
    (hdel : t k ≤ N * Real.sin (k * Real.pi / (2 * d)) ^ 2) :
    (-1 : ℝ) ^ (d + k) * D.eval (t k - 1)
      ≤ 1 - 0.02 * (2 * (d : ℝ) ^ 2 / Real.sin (k * Real.pi / d) ^ 2) / N ^ 2 := by
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hdne : (d : ℝ) ≠ 0 := hd0.ne'
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by nlinarith [sq_nonneg ((d : ℝ) - 4)]) hNreg
  have hπ := Real.pi_pos
  have hmingap : (351 / 40 : ℝ) ≤ N * Real.sin (Real.pi / (2 * d)) ^ 2 := min_gap_39 hd hNreg
  have hgrid_lb : ∀ i : ℕ, 0 < i → i ≤ d →
      351 / 40 ≤ N * Real.sin (i * Real.pi / (2 * d)) ^ 2 := by
    intro i hi0 hid
    have h := grid_gap_ge (by omega : 0 < d) (show 0 < i from hi0) hid
    norm_num at h
    linarith [mul_le_mul_of_nonneg_left h hN0.le, hmingap]
  have hgrid_ub : ∀ i : ℕ, i < d →
      N * Real.sin (i * Real.pi / (2 * d)) ^ 2 ≤ N - 351 / 40 := by
    intro i hid
    have h1 := one_sub_sin_sq (d := d) (by omega : 0 < d) hid.le
    have h2 := hgrid_lb (d - i) (by omega) (by omega)
    rw [h1] at h2
    nlinarith [h2]
  have hnode : ∀ i : ℕ, i ≤ d → |t i - N * Real.sin (i * Real.pi / (2 * d)) ^ 2| ≤ 1 :=
    fun i hid => hclose i (Finset.mem_range.mpr (by omega))
  have hnode_lb : ∀ i : ℕ, 0 < i → i ≤ d → 351 / 40 - 1 ≤ t i := by
    intro i hi0 hid
    have h := abs_le.mp (hnode i hid)
    linarith [hgrid_lb i hi0 hid, h.1]
  have hnode_ub : ∀ i : ℕ, i < d → t i ≤ N - 351 / 40 + 1 := by
    intro i hid
    have h := abs_le.mp (hnode i hid.le)
    linarith [hgrid_ub i hid, h.2]
  have hstep := close_step_39 hd hNreg hclose
  have hadj : ∀ i, i < d → t i < t (i + 1) := fun i hi => by linarith [hstep i hi]
  have hwin : ∀ i, 0 < i → i < d → ∃ ψ : ℝ,
      t i = xNode N (i * Real.pi / d + ψ) ∧ |ψ| ≤ Real.pi / d ∧
      N * Real.sin (i * Real.pi / d) * |ψ| ≤ 2.151 * |t i - xNode N (i * Real.pi / d)| ∧
      1.87 * |t i - xNode N (i * Real.pi / d)| ≤ N * Real.sin (i * Real.pi / d) * |ψ| ∧
      (|t i - xNode N (i * Real.pi / d)| ≤ 1 →
        N * Real.sin (i * Real.pi / d) * |ψ| ≤ 2.071 * |t i - xNode N (i * Real.pi / d)|) := by
    intro i hi0 hid
    apply displacement_window_39 hd hi0 hid hNreg
    · linarith [hnode_lb i hi0 hid.le]
    · linarith [hnode_ub i hid]
    · rw [xNode_grid hdne]
      linarith [hnode i hid.le]
  choose! ψf hψeq hψloc hψup hψlow hψc1 using hwin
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
  have hφk : |φ k| ≤ 2.071 * u / (N * Real.sin (k * Real.pi / d)) := by
    rw [hφ_int k hk0 hkd, le_div_iff₀ hNlamk_pos]
    have h1 := hψc1 k hk0 hkd (by rw [hck]; exact hu1)
    rw [hck] at h1
    linarith [h1]
  have hφi : ∀ i, k < i → i < d → |φ i| ≤ 2.071 / (N * Real.sin (i * Real.pi / d)) := by
    intro i hik hid
    have hi0 : 0 < i := by omega
    have hlami := lam_pos hi0 hid
    rw [hφ_int i hi0 hid, le_div_iff₀ (mul_pos hN0 hlami)]
    have hci : |t i - xNode N (i * Real.pi / d)| ≤ 1 := by
      rw [xNode_grid hdne]
      exact hnode i hid.le
    have h1 := hψc1 i hi0 hid hci
    have h2 : 2.071 * |t i - xNode N (i * Real.pi / d)| ≤ 2.071 := by linarith [hci]
    linarith [h1, h2]
  have hw0 : (0 : ℝ) ≤ t k - 1 := by linarith [hnode_lb k hk0 hkd.le]
  have hwN : t k - 1 ≤ N := by linarith [hnode_ub k hkd]
  have hcw_eq : |t k - 1 - xNode N (k * Real.pi / d)| = 1 + u := by
    rw [xNode_grid hdne,
      show t k - 1 - N * Real.sin (k * Real.pi / (2 * d)) ^ 2 = -(1 + u) from by
        rw [hudef]; ring,
      abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + u)]
  obtain ⟨ψw, hweq, hwloc, hwup, hwlow, -⟩ :=
    displacement_window_39 hd hk0 hkd hNreg hw0 hwN (by rw [hcw_eq]; linarith)
  rw [hcw_eq] at hwup hwlow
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
  have hΔlo : 1.87 * (1 + u) / (N * Real.sin (k * Real.pi / d)) ≤ -ψw := by
    rw [div_le_iff₀ hNlamk_pos]
    rw [hΔ_abs] at hwlow
    linarith [hwlow]
  have hNlamk_lin : 11.029 * (d : ℝ) ≤ N * Real.sin (k * Real.pi / d) := by
    have hlamd := lam_d_ge hd hk0 hkd
    nlinarith [mul_nonneg (sub_nonneg.mpr hNreg) hlamk.le,
      mul_nonneg (sub_nonneg.mpr hlamd) hd0.le, hd4, hd0]
  have hΔhi : (d : ℝ) * -ψw / 2 ≤ 0.1951 := by
    rw [hΔ_abs] at hwup
    have h1 : N * Real.sin (k * Real.pi / d) * -ψw ≤ 4.302 := by linarith [hwup, hu1]
    linarith [h1, mul_le_mul_of_nonneg_right hNlamk_lin hΔ0]
  have hwlo : t (k - 1) < t k - 1 := by
    have h := hstep (k - 1) (by omega)
    rw [show k - 1 + 1 = k from by omega] at h
    linarith
  exact k_mirror hd hk0 hkd hNreg hadj hDdeg hDval hclose ht hφd hweq' hwlo
    (by linarith) (by rw [show t k - 1 - t k = -1 from by ring]; norm_num)
    hu0 hu1 hΔlo hΔhi hφk hφi

/-- **The instantiated `3.9d²` inward bound**: both orientations for the
`DP` interpolant, via Step 0's reflection. -/
theorem k_inward {d k : ℕ} {N : ℝ} {t : ℕ → ℝ}
    (hd : 4 ≤ d) (hk0 : 0 < k) (hkd : k < d)
    (hNreg : 39 / 10 * (d : ℝ) ^ 2 ≤ N)
    (hclose : ∀ j ∈ Finset.range (d + 1), |t j - N * Real.sin (j * Real.pi / (2 * d)) ^ 2| ≤ 1)
    (ht0 : t 0 = 0) (htd : t d = N) :
    (t k ≤ N * Real.sin (k * Real.pi / (2 * d)) ^ 2 →
      (-1 : ℝ) ^ (d + k) * (DP d t).eval (t k - 1)
        ≤ 1 - 0.02 * (2 * (d : ℝ) ^ 2 / Real.sin (k * Real.pi / d) ^ 2) / N ^ 2) ∧
    (N * Real.sin (k * Real.pi / (2 * d)) ^ 2 ≤ t k →
      (-1 : ℝ) ^ (d + k) * (DP d t).eval (t k + 1)
        ≤ 1 - 0.02 * (2 * (d : ℝ) ^ 2 / Real.sin (k * Real.pi / d) ^ 2) / N ^ 2) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by
    have h : (0 : ℕ) < d := by omega
    exact_mod_cast h
  have hdne : (d : ℝ) ≠ 0 := hd0.ne'
  have hstep := close_step_39 hd hNreg hclose
  have hadj : ∀ i, i < d → t i < t (i + 1) := fun i hi => by linarith [hstep i hi]
  have hinj := injOn_of_adj hadj
  constructor
  · intro hdel
    exact k_mirror_rounded hd hk0 hkd hNreg (DP_natDegree_le hinj)
      (fun i hi => DP_eval_node hinj hi) hclose ht0 htd hdel
  · intro hdel2
    set t' : ℕ → ℝ := fun j => N - t (d - j) with ht'def
    have hclose' : ∀ j ∈ Finset.range (d + 1),
        |t' j - N * Real.sin (j * Real.pi / (2 * d)) ^ 2| ≤ 1 := by
      intro j hj
      have hjd : j ≤ d := by have := Finset.mem_range.mp hj; omega
      have h1 := hclose (d - j) (Finset.mem_range.mpr (by omega))
      have hrefl := one_sub_sin_sq (d := d) (by omega : 0 < d) hjd
      rw [show t' j - N * Real.sin (j * Real.pi / (2 * d)) ^ 2
          = -(t (d - j) - N * Real.sin (((d - j : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2) from by
        simp only [ht'def]
        rw [hrefl]
        ring, abs_neg]
      exact h1
    have hadj' : ∀ i, i < d → t' i < t' (i + 1) := by
      intro i hi
      show N - t (d - i) < N - t (d - (i + 1))
      have h := hadj (d - i - 1) (by omega)
      rw [show d - i - 1 + 1 = d - i from by omega] at h
      rw [show d - (i + 1) = d - i - 1 from by omega]
      linarith
    have hinj' := injOn_of_adj hadj'
    have ht0' : t' 0 = 0 := by
      show N - t (d - 0) = 0
      rw [Nat.sub_zero, htd]
      ring
    have htd' : t' d = N := by
      show N - t (d - d) = N
      rw [Nat.sub_self, ht0]
      ring
    have ht'dk : t' (d - k) = N - t k := by
      show N - t (d - (d - k)) = N - t k
      rw [show d - (d - k) = k from by omega]
    have hdel' : t' (d - k) ≤ N * Real.sin (((d - k : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2 := by
      rw [ht'dk, one_sub_sin_sq (d := d) (by omega : 0 < d) hkd.le]
      nlinarith [hdel2]
    have hmain := k_mirror_rounded (t := t') hd (by omega : 0 < d - k)
      (by omega : d - k < d) hNreg (DP_natDegree_le hinj')
      (fun i hi => DP_eval_node hinj' hi) hclose' ht0' htd' hdel'
    have harg : t' (d - k) - 1 = N - (t k + 1) := by rw [ht'dk]; ring
    rw [harg] at hmain
    have hlam : Real.sin (((d - k : ℕ) : ℝ) * Real.pi / d) = Real.sin (k * Real.pi / d) := by
      rw [show ((d - k : ℕ) : ℝ) * Real.pi / d = Real.pi - (k : ℝ) * Real.pi / d from by
        rw [Nat.cast_sub hkd.le]
        field_simp, Real.sin_pi_sub]
    rw [hlam] at hmain
    have hre : (DP d t).eval (t k + 1) = (-1 : ℝ) ^ d * (DP d t').eval (N - (t k + 1)) := by
      have h := DP_reflect (N := N) hadj (N - (t k + 1))
      rw [show N - (N - (t k + 1)) = t k + 1 from by ring] at h
      exact h
    have key : (-1 : ℝ) ^ (d + k) * (DP d t).eval (t k + 1)
        = (-1 : ℝ) ^ (d + (d - k)) * (DP d t').eval (N - (t k + 1)) := by
      rw [hre, ← mul_assoc, ← pow_add,
        show d + k + d = d + (d - k) + 2 * k from by omega, pow_add, pow_mul]
      norm_num
    rw [key]
    exact hmain

/-- **Adjacency-minimal roundings certify at `N ≥ (39/10)d²`, `d ≥ 4`.** -/
theorem k_certifies {d : ℕ} {t : ℕ → ℤ} {n : ℤ} {s : ℕ → ℝ}
    (hs : ∀ k, s k = ((t d : ℤ) : ℝ) * Real.sin (k * Real.pi / (2 * d)) ^ 2)
    (hd : 4 ≤ d)
    (hNreg : 39 / 10 * (d : ℝ) ^ 2 ≤ ((t d : ℤ) : ℝ))
    (ht0 : t 0 = 0)
    (hround : ∀ k, 0 < k → k < d → t k = ⌊s k⌋ ∨ t k = ⌈s k⌉)
    (hn : t d < n)
    (hadjmin : ∀ k, 0 < k → k < d →
      Bval d (fun i => (t i : ℝ)) (n : ℝ) ≤
        Bval d (fun i => ((if i = k then ⌊s k⌋ + ⌈s k⌉ - t k else t i : ℤ) : ℝ)) (n : ℝ)) :
    ∀ z : ℤ, 0 ≤ z → z ≤ t d → |(DP d (fun i => (t i : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1 := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by
    have h : (0 : ℕ) < d := by omega
    exact_mod_cast h
  have hdne : (d : ℝ) ≠ 0 := hd0.ne'
  have hξ0 : Real.sin (((0 : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2 = 0 := by norm_num
  have hξd : Real.sin (((d : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2 = 1 := by
    rw [show ((d : ℕ) : ℝ) * Real.pi / (2 * d) = Real.pi / 2 from by field_simp,
      Real.sin_pi_div_two]
    norm_num
  have hclose : ∀ j ∈ Finset.range (d + 1),
      |((t j : ℤ) : ℝ) - ((t d : ℤ) : ℝ) * Real.sin (j * Real.pi / (2 * d)) ^ 2| ≤ 1 := by
    intro j hj
    have hjd : j ≤ d := by have := Finset.mem_range.mp hj; omega
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [ht0, hξ0]
      norm_num
    rcases eq_or_lt_of_le hjd with heq | hjlt
    · subst heq
      rw [hξd]
      norm_num
    · rw [← hs j]
      rcases hround j hj0 hjlt with hf | hc
      · rw [hf, abs_le]
        constructor
        · linarith [Int.lt_floor_add_one (s j)]
        · linarith [Int.floor_le (s j)]
      · rw [hc, abs_le]
        constructor
        · linarith [Int.le_ceil (s j)]
        · linarith [Int.ceil_lt_add_one (s j)]
  have hstep := close_step_39 (t := fun i => ((t i : ℤ) : ℝ)) hd hNreg hclose
  have hgapZ : ∀ i, i < d → t i + 2 ≤ t (i + 1) := by
    intro i hi
    have h := hstep i hi
    have hr : ((t i + 2 : ℤ) : ℝ) ≤ ((t (i + 1) : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hr
  have hnlt : ∀ i, i ≤ d → t i < n := by
    intro i hi
    have key : ∀ j : ℕ, i + j ≤ d → t i ≤ t (i + j) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ m ih =>
        intro hij
        have h1 := ih (by omega)
        have h2 := hgapZ (i + m) (by omega)
        rw [show i + (m + 1) = i + m + 1 from by omega]
        omega
    have h := key (d - i) (by omega)
    rw [show i + (d - i) = d from by omega] at h
    omega
  have hinward : ∀ k, 0 < k → k < d →
      (((t k : ℤ) : ℝ) ≤ s k →
        (-1 : ℝ) ^ (d + k) * (DP d (fun i => (t i : ℝ))).eval ((t k - 1 : ℤ) : ℝ) ≤ 1) ∧
      (s k ≤ ((t k : ℤ) : ℝ) →
        (-1 : ℝ) ^ (d + k) * (DP d (fun i => (t i : ℝ))).eval ((t k + 1 : ℤ) : ℝ) ≤ 1) := by
    intro k hk0 hkd
    obtain ⟨h1, h2⟩ := k_inward (t := fun i => ((t i : ℤ) : ℝ)) hd hk0 hkd hNreg
      hclose (by show ((t 0 : ℤ) : ℝ) = 0; rw [ht0]; norm_num) rfl
    have hlamk : 0 < Real.sin (k * Real.pi / d) := lam_pos hk0 hkd
    have hmargin : 0 ≤ 0.02 * (2 * (d : ℝ) ^ 2 / Real.sin (k * Real.pi / d) ^ 2)
        / ((t d : ℤ) : ℝ) ^ 2 := by positivity
    constructor
    · intro hts
      have hb := h1 (by rw [hs k] at hts; exact hts)
      rw [show ((t k - 1 : ℤ) : ℝ) = ((t k : ℤ) : ℝ) - 1 from by push_cast; ring]
      linarith [hb]
    · intro hts
      have hb := h2 (by rw [hs k] at hts; exact hts)
      rw [show ((t k + 1 : ℤ) : ℝ) = ((t k : ℤ) : ℝ) + 1 from by push_cast; ring]
      linarith [hb]
  exact rounding_certifies s (by omega) hgapZ ht0 hnlt hround hadjmin hinward

/-- **The `3.9d²` certification theorem** (`prop:kthreshold` + `d = 3`,
combined): for `d ≥ 3` and `N = t_d ≥ (39/10)d²`, adjacency-minimal
roundings of the Chebyshev targets certify. -/
theorem main_certifies {d : ℕ} {t : ℕ → ℤ} {n : ℤ} {s : ℕ → ℝ}
    (hs : ∀ k, s k = ((t d : ℤ) : ℝ) * Real.sin (k * Real.pi / (2 * d)) ^ 2)
    (hd : 3 ≤ d)
    (hNreg : 39 / 10 * (d : ℝ) ^ 2 ≤ ((t d : ℤ) : ℝ))
    (ht0 : t 0 = 0)
    (hround : ∀ k, 0 < k → k < d → t k = ⌊s k⌋ ∨ t k = ⌈s k⌉)
    (hn : t d < n)
    (hadjmin : ∀ k, 0 < k → k < d →
      Bval d (fun i => (t i : ℝ)) (n : ℝ) ≤
        Bval d (fun i => ((if i = k then ⌊s k⌋ + ⌈s k⌉ - t k else t i : ℤ) : ℝ)) (n : ℝ)) :
    ∀ z : ℤ, 0 ≤ z → z ≤ t d → |(DP d (fun i => (t i : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1 := by
  rcases eq_or_lt_of_le hd with heq | hd4
  · subst heq
    have hs1 : s 1 = ((t 3 : ℤ) : ℝ) / 4 := by
      rw [hs 1,
        show ((1 : ℕ) : ℝ) * Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 6 from by
          push_cast; ring,
        Real.sin_pi_div_six]
      ring
    have hs2 : s 2 = 3 * ((t 3 : ℤ) : ℝ) / 4 := by
      rw [hs 2,
        show ((2 : ℕ) : ℝ) * Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 3 from by
          push_cast; ring,
        Real.sin_pi_div_three,
        show (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 from by ring,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    have hN141 : 141 ≤ 4 * t 3 := by
      have hr : (140.4 : ℝ) ≤ 4 * ((t 3 : ℤ) : ℝ) := by
        have h0 := hNreg
        norm_num at h0
        linarith
      have h140 : ((140 : ℤ) : ℝ) < 4 * ((t 3 : ℤ) : ℝ) := by
        push_cast
        linarith
      have h : (140 : ℤ) < 4 * t 3 := by exact_mod_cast h140
      omega
    have hwin1 := round_window (hround 1 (by omega) (by omega))
    have hwin2 := round_window (hround 2 (by omega) (by omega))
    rw [hs1] at hwin1
    rw [hs2] at hwin2
    have h1a : t 3 - 3 ≤ 4 * t 1 := by
      have hr : (t 3 : ℝ) - 4 < 4 * (t 1 : ℝ) := by linarith [hwin1.1]
      have h : (t 3 : ℤ) - 4 < 4 * t 1 := by exact_mod_cast hr
      omega
    have h1b : 4 * t 1 ≤ t 3 + 3 := by
      have hr : 4 * (t 1 : ℝ) < (t 3 : ℝ) + 4 := by linarith [hwin1.2]
      have h : 4 * t 1 < t 3 + 4 := by exact_mod_cast hr
      omega
    have h2a : 3 * t 3 - 3 ≤ 4 * t 2 := by
      have hr : 3 * (t 3 : ℝ) - 4 < 4 * (t 2 : ℝ) := by linarith [hwin2.1]
      have h : 3 * t 3 - 4 < 4 * t 2 := by exact_mod_cast hr
      omega
    have h2b : 4 * t 2 ≤ 3 * t 3 + 3 := by
      have hr : 4 * (t 2 : ℝ) < 3 * (t 3 : ℝ) + 4 := by linarith [hwin2.2]
      have h : 4 * t 2 < 3 * t 3 + 4 := by exact_mod_cast hr
      omega
    have hgap : ∀ i, i < 3 → t i + 2 ≤ t (i + 1) := by
      intro i hi
      interval_cases i
      · show t 0 + 2 ≤ t 1
        omega
      · show t 1 + 2 ≤ t 2
        omega
      · show t 2 + 2 ≤ t 3
        omega
    exact three_certifies hs1 hs2 hgap ht0 hround hn hadjmin
  · exact k_certifies hs (by omega) hNreg ht0 hround hn hadjmin

end ApproxDegOr
