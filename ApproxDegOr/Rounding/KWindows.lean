import ApproxDegOr.Rounding.Windows

set_option linter.style.header false

/-!
# Step-4 displacement windows at the `3.9 d²` threshold (`prop:kthreshold`)

The `K`-refined windows: for `d ≥ 4` and `N ≥ (39/10)d²`, the per-node
regime constant is `K = Nλ² ≥ 3.9·(λd)² ≥ 3.9·8 = 31.2` (using the exact
`(λd)² ≥ 8` of `lam_d_sq_ge`), and the quadratic bootstrap gives

* `N λ_i |ψ| ≤ 2.151·c`  (`c ≤ 2`),
* `1.87·c ≤ N λ_i |ψ|`,
* `N λ_i |ψ| ≤ 2.071·c`  (`c ≤ 1`),

sharpening the `729/16`-regime constants `2.104/1.91/2.049` in the *lower*
`N`-range.  Same architecture as `Windows.lean`: Jordan a-priori
(`|ψ|d ≤ 1.075`), a second a-priori through `perturb_lower_c`
(`Nλ|ψ| ≤ 2.479·c`, which restores `ψ² ≤ 24/1000` for `master_ineq`), then
`psi_refine` rounds `2.479 → 2.175 → 2.153 → 2.151` (`c ≤ 2`) and
`2.151 → 2.074 → 2.071` (`c ≤ 1`); the lower window via
`perturb_lower_disp` (`psi_lower_39`).  The minimal trig gap is
`N sin²(π/2d) ≥ (9/4)·3.9 = 351/40 > 2`, which localizes the angles.
-/

namespace ApproxDegOr

open Real Finset

/-- Minimal trig gap at the `3.9d²` threshold: `N sin²(π/2d) ≥ 351/40`. -/
lemma min_gap_39 {d : ℕ} {N : ℝ} (hd : 4 ≤ d) (hN : 39 / 10 * (d : ℝ) ^ 2 ≤ N) :
    351 / 40 ≤ N * Real.sin (Real.pi / (2 * d)) ^ 2 := by
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hs32 := sin_half_grid_ge hd
  have hsq : 9 / (4 * (d : ℝ) ^ 2) ≤ Real.sin (Real.pi / (2 * d)) ^ 2 := by
    have hmul := mul_le_mul hs32 hs32 (by positivity) (le_trans (by positivity) hs32)
    calc 9 / (4 * (d : ℝ) ^ 2) = 3 / (2 * (d : ℝ)) * (3 / (2 * (d : ℝ))) := by
          field_simp
          norm_num
      _ ≤ Real.sin (Real.pi / (2 * d)) * Real.sin (Real.pi / (2 * d)) := hmul
      _ = Real.sin (Real.pi / (2 * d)) ^ 2 := (pow_two _).symm
  have hprod : 39 / 10 * (d : ℝ) ^ 2 * (9 / (4 * (d : ℝ) ^ 2)) = 351 / 40 := by
    field_simp
    norm_num
  have := mul_le_mul hN hsq (by positivity) (le_trans (by positivity) hN)
  linarith [this, hprod.symm.le, hprod.le]

/-- **Localization at `3.9d²`**: a point of `[0,π]` whose `xNode`-value is
within `2` of an interior target is within `π/d` of the target angle
(the trig gaps are `≥ 351/40 > 2`). -/
lemma angle_localized_39 {d i : ℕ} {N θ' : ℝ} (hd : 4 ≤ d) (hi0 : 0 < i) (hid : i < d)
    (hNreg : 39 / 10 * (d : ℝ) ^ 2 ≤ N)
    (hθ0 : 0 ≤ θ') (hθπ : θ' ≤ Real.pi)
    (hc : |xNode N θ' - xNode N (i * Real.pi / d)| ≤ 2) :
    |θ' - i * Real.pi / d| ≤ Real.pi / d := by
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by nlinarith [sq_nonneg ((d : ℝ) - 4)]) hNreg
  have hπ := Real.pi_pos
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi0
  have hi2 : (i : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show i + 1 ≤ d from hid)
  have hgap : (351 / 40 : ℝ) ≤ N * Real.sin (Real.pi / (2 * d)) ^ 2 := min_gap_39 hd hNreg
  have hs0 : 0 < Real.sin (Real.pi / (2 * d)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hhalf : Real.pi / (d : ℝ) = 2 * (Real.pi / (2 * d)) := by field_simp
  have hmid_ub : ∀ m : ℝ, Real.pi / (2 * d) ≤ m → m ≤ Real.pi - Real.pi / (2 * d) →
      Real.sin (Real.pi / (2 * d)) ≤ Real.sin m := fun m h1 h2 => by
    apply sin_ge_min_real (by positivity) ?_ h1 h2
    rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 2 * d) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  by_contra hcon
  rcases lt_abs.mp (not_le.mp hcon) with h | h
  · have hθub : (i : ℝ) * Real.pi / d + Real.pi / d ≤ θ' := by linarith
    have hmono := xNode_mono hN0.le (by positivity) hθub hθπ
    have hgapval : xNode N ((i : ℝ) * Real.pi / d + Real.pi / d) - xNode N ((i : ℝ) * Real.pi / d)
        = N * Real.sin ((i : ℝ) * Real.pi / d + Real.pi / (2 * d))
          * Real.sin (Real.pi / (2 * d)) := by
      rw [xNode_sub]
      congr 2 <;> field_simp <;> try ring
    have hsin1 : Real.sin (Real.pi / (2 * d))
        ≤ Real.sin ((i : ℝ) * Real.pi / d + Real.pi / (2 * d)) := by
      apply hmid_ub
      · have : Real.pi / d ≤ (i : ℝ) * Real.pi / d :=
          (div_le_div_iff_of_pos_right hd0).mpr (by nlinarith)
        linarith [hhalf, div_pos hπ hd0]
      · have : (i : ℝ) * Real.pi / d ≤ ((d : ℝ) - 1) * Real.pi / d :=
          (div_le_div_iff_of_pos_right hd0).mpr (by nlinarith)
        have hexp : ((d : ℝ) - 1) * Real.pi / d = Real.pi - Real.pi / d := by field_simp
        linarith [hhalf]
    have hchain : (351 / 40 : ℝ) ≤ xNode N θ' - xNode N ((i : ℝ) * Real.pi / d) := by
      calc (351 / 40 : ℝ) ≤ N * Real.sin (Real.pi / (2 * d)) ^ 2 := hgap
        _ = N * Real.sin (Real.pi / (2 * d)) * Real.sin (Real.pi / (2 * d)) := by ring
        _ ≤ N * Real.sin ((i : ℝ) * Real.pi / d + Real.pi / (2 * d))
              * Real.sin (Real.pi / (2 * d)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin1 hN0.le) hs0.le
        _ = xNode N ((i : ℝ) * Real.pi / d + Real.pi / d)
              - xNode N ((i : ℝ) * Real.pi / d) := hgapval.symm
        _ ≤ xNode N θ' - xNode N ((i : ℝ) * Real.pi / d) := by linarith
    have := le_trans (le_abs_self _) hc
    linarith
  · have hθlb : θ' ≤ (i : ℝ) * Real.pi / d - Real.pi / d := by linarith
    have hangleπ : (i : ℝ) * Real.pi / d ≤ Real.pi := by
      have : (i : ℝ) * Real.pi / d ≤ ((d : ℝ)) * Real.pi / d :=
        (div_le_div_iff_of_pos_right hd0).mpr (by nlinarith)
      rw [show (d : ℝ) * Real.pi / d = Real.pi from by field_simp] at this
      exact this
    have hmono := xNode_mono hN0.le hθ0 hθlb (by linarith [div_pos hπ hd0])
    have hgapval : xNode N ((i : ℝ) * Real.pi / d)
          - xNode N ((i : ℝ) * Real.pi / d - Real.pi / d)
        = N * Real.sin ((i : ℝ) * Real.pi / d - Real.pi / (2 * d))
          * Real.sin (Real.pi / (2 * d)) := by
      rw [xNode_sub]
      congr 2 <;> field_simp <;> try ring
    have hsin1 : Real.sin (Real.pi / (2 * d))
        ≤ Real.sin ((i : ℝ) * Real.pi / d - Real.pi / (2 * d)) := by
      apply hmid_ub
      · have : Real.pi / d ≤ (i : ℝ) * Real.pi / d :=
          (div_le_div_iff_of_pos_right hd0).mpr (by nlinarith)
        linarith [hhalf]
      · have : (i : ℝ) * Real.pi / d ≤ ((d : ℝ) - 1) * Real.pi / d :=
          (div_le_div_iff_of_pos_right hd0).mpr (by nlinarith)
        have hexp : ((d : ℝ) - 1) * Real.pi / d = Real.pi - Real.pi / d := by field_simp
        have hh : 0 < Real.pi / (2 * d) := by positivity
        linarith [hhalf]
    have hchain : (351 / 40 : ℝ) ≤ xNode N ((i : ℝ) * Real.pi / d) - xNode N θ' := by
      calc (351 / 40 : ℝ) ≤ N * Real.sin (Real.pi / (2 * d)) ^ 2 := hgap
        _ = N * Real.sin (Real.pi / (2 * d)) * Real.sin (Real.pi / (2 * d)) := by ring
        _ ≤ N * Real.sin ((i : ℝ) * Real.pi / d - Real.pi / (2 * d))
              * Real.sin (Real.pi / (2 * d)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin1 hN0.le) hs0.le
        _ = xNode N ((i : ℝ) * Real.pi / d)
              - xNode N ((i : ℝ) * Real.pi / d - Real.pi / d) := hgapval.symm
        _ ≤ xNode N ((i : ℝ) * Real.pi / d) - xNode N θ' := by linarith
    have := neg_abs_le (xNode N θ' - xNode N ((i : ℝ) * Real.pi / d))
    linarith [hc]

/-- The `eq:psi` lower constant at `K ≥ 156/5`: `|ψ| ≥ 1.87·c/(Nλ)`. -/
lemma psi_lower_39 {N lam ψ c B : ℝ} (hN : 0 < N) (hlam : 0 < lam) (_hc : 0 < c)
    (hcd : c ≤ |ψ| * (N * (lam / 2 + B / 4)))
    (hBval : B ≤ 2.151 * c / (N * lam))
    (hNlam2 : 156 / 5 ≤ N * lam ^ 2) (hcle : c ≤ 2) :
    1.87 * c / (N * lam) ≤ |ψ| := by
  have hψabs : 0 ≤ |ψ| := abs_nonneg ψ
  have hd : (0 : ℝ) < N * lam := by positivity
  have hh : B * (N * lam) ≤ 2.151 * c := (le_div_iff₀ hd).mp hBval
  have hBlam : B ≤ 0.1379 * lam := by nlinarith [hh, hNlam2, hcle, hd, hlam]
  have hkey : (0 : ℝ) ≤ lam - 1.87 * (lam / 2 + B / 4) := by nlinarith [hBlam, hlam]
  refine (div_le_iff₀ hd).mpr ?_
  nlinarith [hcd, mul_nonneg (mul_nonneg hψabs hN.le) hkey]

set_option maxHeartbeats 1000000 in
-- The bootstrap chain accumulates a large context of nonlinear facts.
/-- **The Step-4 displacement windows at the `3.9d²` threshold.**  For
`d ≥ 4`, `N ≥ (39/10)d²`, interior `i`, and `y ∈ [0, N]` within `2` of the
target `x(θ_i)`: the angle `ψ` exists, `|ψ| ≤ π/d`, and
`1.87·c ≤ N λ_i |ψ| ≤ 2.151·c` (with `≤ 2.071·c` when `c ≤ 1`). -/
theorem displacement_window_39 {d i : ℕ} {N y : ℝ}
    (hd : 4 ≤ d) (hi0 : 0 < i) (hid : i < d)
    (hNreg : 39 / 10 * (d : ℝ) ^ 2 ≤ N)
    (hy0 : 0 ≤ y) (hyN : y ≤ N)
    (hc2 : |y - xNode N (i * Real.pi / d)| ≤ 2) :
    ∃ ψ : ℝ, y = xNode N (i * Real.pi / d + ψ) ∧ |ψ| ≤ Real.pi / d ∧
      N * Real.sin (i * Real.pi / d) * |ψ| ≤ 2.151 * |y - xNode N (i * Real.pi / d)| ∧
      1.87 * |y - xNode N (i * Real.pi / d)| ≤ N * Real.sin (i * Real.pi / d) * |ψ| ∧
      (|y - xNode N (i * Real.pi / d)| ≤ 1 →
        N * Real.sin (i * Real.pi / d) * |ψ| ≤ 2.071 * |y - xNode N (i * Real.pi / d)|) := by
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by nlinarith [sq_nonneg ((d : ℝ) - 4)]) hNreg
  have hπ := Real.pi_pos
  obtain ⟨θ', hθ'0, hθ'π, hyθ⟩ := exists_angle hN0 hy0 hyN
  set θi : ℝ := (i : ℝ) * Real.pi / d with hθidef
  set lam : ℝ := Real.sin θi with hlamdef
  set c : ℝ := |y - xNode N θi| with hcdef
  have hlam_pos : 0 < lam := lam_pos hi0 hid
  have hlamd : 2.828 ≤ lam * d := lam_d_ge hd hi0 hid
  have h8 : (8 : ℝ) ≤ lam ^ 2 * (d : ℝ) ^ 2 := lam_d_sq_ge hd hi0 hid
  clear_value θi lam c
  have hNlam2 : 156 / 5 ≤ N * lam ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hNreg) (sq_nonneg lam), h8, sq_nonneg lam]
  have hθi0 : 0 ≤ θi := by rw [hθidef]; positivity
  have hθi_lb : Real.pi / d ≤ θi := by
    rw [hθidef]
    exact (div_le_div_iff_of_pos_right hd0).mpr
      (by nlinarith [hπ, (by exact_mod_cast hi0 : (1 : ℝ) ≤ (i : ℝ))])
  have hθi_ub : θi ≤ Real.pi - Real.pi / d := by
    rw [hθidef, show Real.pi - Real.pi / d = ((d : ℝ) - 1) * Real.pi / d from by field_simp]
    refine (div_le_div_iff_of_pos_right hd0).mpr ?_
    have hi2 : (i : ℝ) ≤ (d : ℝ) - 1 := by
      have : (i : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show i + 1 ≤ d from hid)
      linarith
    nlinarith [hπ]
  have hθiπ : θi ≤ Real.pi := by
    have : 0 < Real.pi / d := by positivity
    linarith
  have hloc : |θ' - θi| ≤ Real.pi / d := by
    rw [hθidef]
    apply angle_localized_39 hd hi0 hid hNreg hθ'0 hθ'π
    rw [← hyθ, ← hθidef, ← hcdef]
    exact hc2
  have harg : θi + (θ' - θi) = θ' := by ring
  rcases eq_or_ne θ' θi with heq | hne
  · have hψ0 : θ' - θi = 0 := by rw [heq, sub_self]
    have hczero : c = 0 := by rw [hcdef, hyθ, heq, sub_self, abs_zero]
    have hc0 : 0 ≤ c := by rw [hcdef]; positivity
    refine ⟨θ' - θi, by rw [harg]; exact hyθ, hloc, ?_, ?_, fun _ => ?_⟩
    · rw [hψ0, abs_zero, mul_zero]
      linarith
    · rw [hψ0, abs_zero, mul_zero, hczero]
      norm_num
    · rw [hψ0, abs_zero, mul_zero]
      linarith
  · set ψ : ℝ := θ' - θi with hψdef
    have hψne : ψ ≠ 0 := sub_ne_zero.mpr hne
    clear_value ψ
    have hψpos : 0 < |ψ| := abs_pos.mpr hψne
    have hxne : xNode N θ' ≠ xNode N θi := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ne_of_lt (xNode_strict hN0 hθ'0 h hθiπ)
      · exact ne_of_gt (xNode_strict hN0 hθi0 h hθ'π)
    have hcpos : 0 < c := by
      rw [hcdef, hyθ]
      exact abs_pos.mpr (sub_ne_zero.mpr hxne)
    have hhalfeq : Real.pi / (d : ℝ) = 2 * (Real.pi / (2 * d)) := by field_simp
    have habs_ψ := abs_le.mp hloc
    have hmid : Real.sin (Real.pi / (2 * d)) ≤ Real.sin (θi + ψ / 2) := by
      apply sin_ge_min_real (by positivity) ?_ ?_ ?_
      · rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 2 * d) (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      · linarith [hθi_lb, habs_ψ.1, hhalfeq]
      · linarith [hθi_ub, habs_ψ.2, hhalfeq]
    have h32 := sin_half_grid_ge hd
    have habs_mid : 3 / (2 * (d : ℝ)) ≤ |Real.sin (θi + ψ / 2)| :=
      le_trans (le_trans h32 hmid) (le_abs_self _)
    have hψπ : |ψ| ≤ Real.pi := le_trans hloc (by rw [div_le_iff₀ hd0]; nlinarith)
    -- a-priori round 1 (Jordan)
    have hap1 := perturb_apriori N θi ψ (3 / (2 * (d : ℝ))) hN0.le (by positivity) habs_mid hψπ
    rw [harg, ← hyθ, ← hcdef] at hap1
    have hψ_ub : |ψ| * (3 * N) ≤ 4 * Real.pi * d := by
      have h2c : 2 * (d : ℝ) * Real.pi / 3 * c ≤ 2 * (d : ℝ) * Real.pi / 3 * 2 :=
        mul_le_mul_of_nonneg_left hc2 (by positivity)
      have h3 := mul_le_mul_of_nonneg_left hap1
        (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ) * Real.pi / 3)
      rw [show 2 * (d : ℝ) * Real.pi / 3 * (N * (3 / (2 * (d : ℝ))) / Real.pi * |ψ|)
          = N * |ψ| from by field_simp] at h3
      nlinarith [h3, h2c]
    have hψd : |ψ| * (d : ℝ) ≤ 1.075 := by
      have h1 := mul_le_mul_of_nonneg_right hψ_ub hd0.le
      have hdd : (d : ℝ) * (d : ℝ) ≤ 10 / 39 * N := by nlinarith [hNreg]
      have h2 : 4 * Real.pi * (d : ℝ) * (d : ℝ) ≤ 4 * Real.pi * (10 / 39 * N) := by
        nlinarith [hdd, hπ]
      have hplt := Real.pi_lt_d4
      nlinarith [h1, h2, hN0, abs_nonneg ψ,
        mul_le_mul_of_nonneg_right hplt.le hN0.le]
    have hψlam : |ψ| ≤ 0.381 * lam := by
      nlinarith [hψd, mul_le_mul_of_nonneg_left hlamd (by norm_num : (0 : ℝ) ≤ 0.381),
        hd0, abs_nonneg ψ, hlam_pos]
    have hd216 : (16 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith [hd4]
    have hψsq1 : ψ ^ 2 ≤ 0.0723 := by
      have hsq := mul_le_mul hψd hψd (by positivity) (by norm_num)
      nlinarith [hsq, sq_abs ψ, mul_nonneg (sq_nonneg ψ) (sub_nonneg.mpr hd216)]
    have hψ2lam : |ψ| / 2 ≤ lam := by linarith [hψlam, hlam_pos]
    -- a-priori round 2 (through the geometric `c`-lower bound)
    have hψ2L : |ψ| / 2 ≤ |Real.sin θi| := by
      rw [← hlamdef, abs_of_pos hlam_pos]
      exact hψ2lam
    have hcl := perturb_lower_c (N := N) (θ := θi) (ψ := ψ) hN0.le hψpos hψπ hψ2L
    rw [harg, ← hyθ, ← hcdef, ← hlamdef, abs_of_pos hlam_pos] at hcl
    have hfac1 : 0.8095 * lam ≤ lam - |ψ| / 2 := by linarith [hψlam]
    have hfac2 : (0.99698 : ℝ) ≤ 1 - ψ ^ 2 / 24 := by linarith [hψsq1]
    have hchain : 0.40350 * (N * lam * |ψ|) ≤ c := by
      have hstep : N * (0.8095 * lam) * (|ψ| / 2 * 0.99698)
          ≤ N * (lam - |ψ| / 2) * (|ψ| / 2 * (1 - ψ ^ 2 / 24)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hfac1 hN0.le)
          (mul_le_mul_of_nonneg_left hfac2 (by positivity))
          (by positivity)
          (mul_nonneg hN0.le (by nlinarith [hfac1, hlam_pos]))
      calc 0.40350 * (N * lam * |ψ|)
          ≤ N * (0.8095 * lam) * (|ψ| / 2 * 0.99698) := by
            nlinarith [mul_nonneg (mul_nonneg hN0.le hlam_pos.le) (abs_nonneg ψ)]
        _ ≤ N * (lam - |ψ| / 2) * (|ψ| / 2 * (1 - ψ ^ 2 / 24)) := hstep
        _ ≤ c := hcl
    have hx_ap2 : N * lam * |ψ| ≤ 2.479 * c := by
      nlinarith [hchain, mul_nonneg (mul_nonneg hN0.le hlam_pos.le) (abs_nonneg ψ)]
    have hNlam : 44.11 ≤ N * lam := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hNreg) hlam_pos.le,
        mul_nonneg (sub_nonneg.mpr hlamd) hd0.le, hd4, hd0, hlam_pos]
    have hψ005 : ψ ^ 2 ≤ 24 / 1000 := by
      have h1 : 44.11 * |ψ| ≤ 4.958 := by
        nlinarith [hx_ap2, hc2, mul_nonneg (sub_nonneg.mpr hNlam) (abs_nonneg ψ)]
      nlinarith [mul_le_mul h1 h1 (by positivity) (by norm_num), sq_abs ψ]
    -- the quadratic bootstrap
    have hmaster := master_ineq hN0 hlam_pos hcpos hψ2lam hψ005 hcl
    have hx0 : 0 ≤ N * lam * |ψ| / c :=
      div_nonneg (mul_nonneg (mul_nonneg hN0.le hlam_pos.le) (abs_nonneg ψ)) hcpos.le
    have hA0 : (0 : ℝ) ≤ c / (2 * N * lam ^ 2) :=
      div_nonneg hcpos.le (by positivity)
    have hA_le2 : c / (2 * N * lam ^ 2) ≤ 5 / 156 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hNlam2, hc2]
    have hxap : N * lam * |ψ| / c ≤ 2.479 := by
      rw [div_le_iff₀ hcpos]
      linarith [hx_ap2]
    have r1 : N * lam * |ψ| / c ≤ 2.175 :=
      le_trans (psi_refine hx0 hA0 hA_le2 hxap hmaster (by norm_num)) (by norm_num)
    have r2 : N * lam * |ψ| / c ≤ 2.153 :=
      le_trans (psi_refine hx0 hA0 hA_le2 r1 hmaster (by norm_num)) (by norm_num)
    have r3 : N * lam * |ψ| / c ≤ 2.151 :=
      le_trans (psi_refine hx0 hA0 hA_le2 r2 hmaster (by norm_num)) (by norm_num)
    have hupper : N * lam * |ψ| ≤ 2.151 * c := by
      have := (div_le_iff₀ hcpos).mp r3
      linarith
    -- the lower window
    have hψB : |ψ| ≤ 2.151 * c / (N * lam) := by
      rw [le_div_iff₀ (mul_pos hN0 hlam_pos)]
      linarith only [hupper]
    have hdisp := perturb_lower_disp N θi ψ (2.151 * c / (N * lam)) hN0.le hψB
    rw [harg, ← hyθ, ← hcdef, ← hlamdef, abs_of_pos hlam_pos] at hdisp
    have hlower := psi_lower_39 hN0 hlam_pos hcpos hdisp le_rfl hNlam2 hc2
    have hlow : 1.87 * c ≤ N * lam * |ψ| := by
      have := (div_le_iff₀ (mul_pos hN0 hlam_pos)).mp hlower
      linarith only [this]
    -- the `c ≤ 1` refinement
    have hc1refine : c ≤ 1 → N * lam * |ψ| ≤ 2.071 * c := by
      intro hc1
      have hA_le1 : c / (2 * N * lam ^ 2) ≤ 5 / 312 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hNlam2, hc1]
      have s1 : N * lam * |ψ| / c ≤ 2.074 :=
        le_trans (psi_refine hx0 hA0 hA_le1 r3 hmaster (by norm_num)) (by norm_num)
      have s2 : N * lam * |ψ| / c ≤ 2.071 :=
        le_trans (psi_refine hx0 hA0 hA_le1 s1 hmaster (by norm_num)) (by norm_num)
      have := (div_le_iff₀ hcpos).mp s2
      linarith
    exact ⟨ψ, by rw [harg]; exact hyθ, hloc, hupper, hlow, hc1refine⟩

end ApproxDegOr
