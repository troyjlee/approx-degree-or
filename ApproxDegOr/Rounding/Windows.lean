import ApproxDegOr.Rounding.SharpMirror

set_option linter.style.header false
/-!
# Step 4: the displacement windows (`eq:psi`), derived

`sharp_mirror` consumes the `eq:psi` displacement windows as hypotheses.  This
file derives them from the rounding geometry in the sharp regime: for any
point `y ∈ [0, N]` within `2` of an interior Chebyshev target
`s_i = x(θ_i)`, the angle `ψ` with `y = x(θ_i + ψ)` exists
(`exists_angle`, arccos), is localized to `|ψ| ≤ π/d` (`angle_localized`,
because the trig gap `N sin²(π/2d) ≥ 6561/512` exceeds `2`), and satisfies

* `N λ_i |ψ| ≤ 2.104·c`  (`c ≤ 2`),
* `1.91·c ≤ N λ_i |ψ|`,
* `N λ_i |ψ| ≤ 2.049·c`  (`c ≤ 1`),

with `c = |y - s_i|`, `λ_i = sin(iπ/d)` — via the Jordan a-priori bound, a
second a-priori round through `perturb_lower_c`, and the quadratic bootstrap
`master_ineq`/`psi_refine`/`psi_upper`/`psi_lower` (Perturbation.lean).
-/

namespace ApproxDegOr

open Real Finset

/-- `sin` is minimized at the left endpoint on `[x, π - x]` (real form). -/
lemma sin_ge_min_real {x α : ℝ} (hx0 : 0 ≤ x) (hxh : x ≤ Real.pi / 2)
    (h1 : x ≤ α) (h2 : α ≤ Real.pi - x) : Real.sin x ≤ Real.sin α := by
  have hpi := Real.pi_pos
  rcases le_or_gt α (Real.pi / 2) with h | h
  · exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, hxh⟩ ⟨by linarith, h⟩ h1
  · rw [show Real.sin α = Real.sin (Real.pi - α) from (Real.sin_pi_sub α).symm]
    have hm1 : x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, hxh⟩
    have hm2 : Real.pi - α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith, by linarith⟩
    exact Real.strictMonoOn_sin.monotoneOn hm1 hm2 (by linarith)

/-- `xNode` is monotone in the angle on `[0, π]`. -/
lemma xNode_mono {N α β : ℝ} (hN : 0 ≤ N) (h0 : 0 ≤ α) (hab : α ≤ β) (hπ : β ≤ Real.pi) :
    xNode N α ≤ xNode N β := by
  have hcos : Real.cos β ≤ Real.cos α :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0 hπ hab
  unfold xNode
  nlinarith [hcos, hN]

/-- `xNode` is strictly monotone in the angle on `[0, π]`. -/
lemma xNode_strict {N α β : ℝ} (hN : 0 < N) (h0 : 0 ≤ α) (hab : α < β) (hπ : β ≤ Real.pi) :
    xNode N α < xNode N β := by
  have hcos : Real.cos β < Real.cos α :=
    Real.cos_lt_cos_of_nonneg_of_le_pi h0 hπ hab
  unfold xNode
  nlinarith [hcos, hN]

/-- **Angle existence**: every `y ∈ [0, N]` is `xNode N θ` for a `θ ∈ [0, π]`. -/
lemma exists_angle {N y : ℝ} (hN : 0 < N) (hy0 : 0 ≤ y) (hyN : y ≤ N) :
    ∃ θ, 0 ≤ θ ∧ θ ≤ Real.pi ∧ y = xNode N θ := by
  have hdiv : 2 * y / N ≤ 2 := by rw [div_le_iff₀ hN]; linarith
  have hdiv0 : 0 ≤ 2 * y / N := by positivity
  refine ⟨Real.arccos (1 - 2 * y / N), Real.arccos_nonneg _, Real.arccos_le_pi _, ?_⟩
  unfold xNode
  rw [Real.cos_arccos (by linarith) (by linarith)]
  field_simp
  ring

/-- `sin(π/2d) ≥ 3/(2d)` for `d ≥ 4` (cubic Taylor, as inside `min_gap_sharp`). -/
lemma sin_half_grid_ge {d : ℕ} (hd : 4 ≤ d) :
    3 / (2 * (d : ℝ)) ≤ Real.sin (Real.pi / (2 * d)) := by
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
  linarith

/-- `λ_i² d² ≥ 8` for interior `i`, `d ≥ 4` (sinc antitone at `π/4`; exact). -/
lemma lam_d_sq_ge {d i : ℕ} (hd : 4 ≤ d) (hi0 : 0 < i) (hid : i < d) :
    8 ≤ Real.sin (i * Real.pi / d) ^ 2 * (d : ℝ) ^ 2 := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hπ := Real.pi_pos
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi0
  have hi2 : (i : ℝ) ≤ (d : ℝ) - 1 := by
    have h : (i : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show i + 1 ≤ d from hid)
    linarith
  have hmin : Real.sin (Real.pi / d) ≤ Real.sin (i * Real.pi / d) := by
    apply sin_ge_min_real (by positivity) ?_ ?_ ?_
    · rw [div_le_div_iff₀ hd0 (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    · exact (div_le_div_iff_of_pos_right hd0).mpr (by nlinarith)
    · rw [show Real.pi - Real.pi / d = ((d : ℝ) - 1) * Real.pi / d from by field_simp]
      exact (div_le_div_iff_of_pos_right hd0).mpr (by nlinarith)
  have hsinc := sinc_mul (s := Real.pi / 4) (t := Real.pi / d) (by positivity)
    (div_le_div_of_nonneg_left hπ.le (by norm_num) hd4) (by linarith)
  rw [Real.sin_pi_div_four] at hsinc
  have h2 : 2 * Real.sqrt 2 ≤ Real.sin (Real.pi / d) * d := by
    have h4 := mul_le_mul_of_nonneg_left hsinc
      (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ) / Real.pi)
    calc 2 * Real.sqrt 2
        = 4 * (d : ℝ) / Real.pi * (Real.pi / d * (Real.sqrt 2 / 2)) := by field_simp; ring
      _ ≤ 4 * (d : ℝ) / Real.pi * (Real.pi / 4 * Real.sin (Real.pi / d)) := h4
      _ = Real.sin (Real.pi / d) * d := by field_simp
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsin0 : 0 ≤ Real.sin (Real.pi / d) := by nlinarith [Real.sqrt_nonneg 2, h2, hd0]
  have hsq : Real.sin (Real.pi / d) ^ 2 ≤ Real.sin (i * Real.pi / d) ^ 2 := by
    nlinarith [mul_le_mul hmin hmin hsin0 (le_trans hsin0 hmin)]
  nlinarith [h2, hsq2, hsq, Real.sqrt_nonneg 2, sq_nonneg ((d : ℝ)), hsin0]

/-- Rational form: `λ_i·d ≥ 2.828` for interior `i`, `d ≥ 4`. -/
lemma lam_d_ge {d i : ℕ} (hd : 4 ≤ d) (hi0 : 0 < i) (hid : i < d) :
    2.828 ≤ Real.sin (i * Real.pi / d) * d := by
  have h8 := lam_d_sq_ge hd hi0 hid
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hpos : 0 < Real.sin (i * Real.pi / d) * d := mul_pos (lam_pos hi0 hid) hd0
  nlinarith [h8, hpos]

/-- **Localization**: a point of `[0,π]` whose `xNode`-value is within `2` of
an interior target is within `π/d` of the target angle (the trig gaps exceed
`6561/512 > 2` in the sharp regime). -/
lemma angle_localized {d i : ℕ} {N θ' : ℝ} (hd : 4 ≤ d) (hi0 : 0 < i) (hid : i < d)
    (hNreg : 729 / 128 * (d : ℝ) ^ 2 ≤ N)
    (hθ0 : 0 ≤ θ') (hθπ : θ' ≤ Real.pi)
    (hc : |xNode N θ' - xNode N (i * Real.pi / d)| ≤ 2) :
    |θ' - i * Real.pi / d| ≤ Real.pi / d := by
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by nlinarith [sq_nonneg ((d : ℝ) - 4)]) hNreg
  have hπ := Real.pi_pos
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi0
  have hi2 : (i : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show i + 1 ≤ d from hid)
  have hgap : (6561 / 512 : ℝ) ≤ N * Real.sin (Real.pi / (2 * d)) ^ 2 := min_gap_sharp hd hNreg
  have hs0 : 0 < Real.sin (Real.pi / (2 * d)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hhalf : Real.pi / (d : ℝ) = 2 * (Real.pi / (2 * d)) := by field_simp
  -- the two neighbor-gap facts, via `xNode_sub` and endpoint minimization
  have hmid_ub : ∀ m : ℝ, Real.pi / (2 * d) ≤ m → m ≤ Real.pi - Real.pi / (2 * d) →
      Real.sin (Real.pi / (2 * d)) ≤ Real.sin m := fun m h1 h2 => by
    apply sin_ge_min_real (by positivity) ?_ h1 h2
    rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 2 * d) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  by_contra hcon
  rcases lt_abs.mp (not_le.mp hcon) with h | h
  · -- θ' beyond the right neighbor
    have hθub : (i : ℝ) * Real.pi / d + Real.pi / d ≤ θ' := by linarith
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
    have hchain : (6561 / 512 : ℝ) ≤ xNode N θ' - xNode N ((i : ℝ) * Real.pi / d) := by
      calc (6561 / 512 : ℝ) ≤ N * Real.sin (Real.pi / (2 * d)) ^ 2 := hgap
        _ = N * Real.sin (Real.pi / (2 * d)) * Real.sin (Real.pi / (2 * d)) := by ring
        _ ≤ N * Real.sin ((i : ℝ) * Real.pi / d + Real.pi / (2 * d))
              * Real.sin (Real.pi / (2 * d)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin1 hN0.le) hs0.le
        _ = xNode N ((i : ℝ) * Real.pi / d + Real.pi / d)
              - xNode N ((i : ℝ) * Real.pi / d) := hgapval.symm
        _ ≤ xNode N θ' - xNode N ((i : ℝ) * Real.pi / d) := by linarith
    have := le_trans (le_abs_self _) hc
    linarith
  · -- θ' beyond the left neighbor
    have hθlb : θ' ≤ (i : ℝ) * Real.pi / d - Real.pi / d := by linarith
    have hangle0 : (0 : ℝ) ≤ (i : ℝ) * Real.pi / d - Real.pi / d := by
      have : Real.pi / d ≤ (i : ℝ) * Real.pi / d :=
        (div_le_div_iff_of_pos_right hd0).mpr (by nlinarith)
      linarith
    have hangleπ : (i : ℝ) * Real.pi / d ≤ Real.pi := by
      have : (i : ℝ) * Real.pi / d ≤ ((d : ℝ)) * Real.pi / d :=
        (div_le_div_iff_of_pos_right hd0).mpr (by nlinarith)
      rw [show (d : ℝ) * Real.pi / d = Real.pi from by field_simp] at this  -- may need mul_comm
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
    have hchain : (6561 / 512 : ℝ) ≤ xNode N ((i : ℝ) * Real.pi / d) - xNode N θ' := by
      calc (6561 / 512 : ℝ) ≤ N * Real.sin (Real.pi / (2 * d)) ^ 2 := hgap
        _ = N * Real.sin (Real.pi / (2 * d)) * Real.sin (Real.pi / (2 * d)) := by ring
        _ ≤ N * Real.sin ((i : ℝ) * Real.pi / d - Real.pi / (2 * d))
              * Real.sin (Real.pi / (2 * d)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin1 hN0.le) hs0.le
        _ = xNode N ((i : ℝ) * Real.pi / d)
              - xNode N ((i : ℝ) * Real.pi / d - Real.pi / d) := hgapval.symm
        _ ≤ xNode N ((i : ℝ) * Real.pi / d) - xNode N θ' := by linarith
    have := neg_abs_le (xNode N θ' - xNode N ((i : ℝ) * Real.pi / d))
    linarith [hc]

set_option maxHeartbeats 1000000 in
-- The bootstrap chain accumulates a large context of nonlinear facts; the
-- final `psi_refine`/`psi_upper` steps need extra heartbeats.
/-- **The Step-4 displacement windows** (`eq:psi`), derived.  For `d ≥ 4`,
`N ≥ (729/128)d²`, interior `i`, and any `y ∈ [0, N]` within `2` of the
Chebyshev target `x(θ_i)`: the angle `ψ` with `y = x(θ_i + ψ)` exists, is
localized to `|ψ| ≤ π/d`, and satisfies
`1.91·c ≤ N λ_i |ψ| ≤ 2.104·c` (and `≤ 2.049·c` when `c ≤ 1`),
where `c = |y - x(θ_i)|`, `λ_i = sin(iπ/d)`. -/
theorem displacement_window {d i : ℕ} {N y : ℝ}
    (hd : 4 ≤ d) (hi0 : 0 < i) (hid : i < d)
    (hNreg : 729 / 128 * (d : ℝ) ^ 2 ≤ N)
    (hy0 : 0 ≤ y) (hyN : y ≤ N)
    (hc2 : |y - xNode N (i * Real.pi / d)| ≤ 2) :
    ∃ ψ : ℝ, y = xNode N (i * Real.pi / d + ψ) ∧ |ψ| ≤ Real.pi / d ∧
      N * Real.sin (i * Real.pi / d) * |ψ| ≤ 2.104 * |y - xNode N (i * Real.pi / d)| ∧
      1.91 * |y - xNode N (i * Real.pi / d)| ≤ N * Real.sin (i * Real.pi / d) * |ψ| ∧
      (|y - xNode N (i * Real.pi / d)| ≤ 1 →
        N * Real.sin (i * Real.pi / d) * |ψ| ≤ 2.049 * |y - xNode N (i * Real.pi / d)|) := by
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
  have hNlam2 : 729 / 16 ≤ N * lam ^ 2 := by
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
    apply angle_localized hd hi0 hid hNreg hθ'0 hθ'π
    rw [← hyθ, ← hθidef, ← hcdef]
    exact hc2
  have harg : θi + (θ' - θi) = θ' := by ring
  rcases eq_or_ne θ' θi with heq | hne
  · -- degenerate: `y` is the exact target, `ψ = 0`
    have hψ0 : θ' - θi = 0 := by rw [heq, sub_self]
    have hczero : c = 0 := by rw [hcdef, hyθ, heq, sub_self, abs_zero]
    have hc0 : 0 ≤ c := by rw [hcdef]; positivity
    refine ⟨θ' - θi, by rw [harg]; exact hyθ, hloc, ?_, ?_, fun _ => ?_⟩
    · rw [hψ0, abs_zero, mul_zero]
      linarith
    · rw [hψ0, abs_zero, mul_zero, hczero]
      norm_num
    · rw [hψ0, abs_zero, mul_zero]
      linarith
  · -- main case
    set ψ : ℝ := θ' - θi with hψdef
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
    have hψd : |ψ| * (d : ℝ) ≤ 0.7356 := by
      have h1 := mul_le_mul_of_nonneg_right hψ_ub hd0.le
      have hdd : (d : ℝ) * (d : ℝ) ≤ 128 / 729 * N := by nlinarith [hNreg]
      have h2 : 4 * Real.pi * (d : ℝ) * (d : ℝ) ≤ 4 * Real.pi * (128 / 729 * N) := by
        nlinarith [hdd, hπ]
      have hplt := Real.pi_lt_d4
      nlinarith [h1, h2, hN0, abs_nonneg ψ,
        mul_le_mul_of_nonneg_right hplt.le hN0.le]
    have hψlam : |ψ| ≤ 0.2602 * lam := by
      nlinarith [hψd, mul_le_mul_of_nonneg_left hlamd (by norm_num : (0 : ℝ) ≤ 0.2602),
        hd0, abs_nonneg ψ, hlam_pos]
    have hd216 : (16 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith [hd4]
    have hψsq1 : ψ ^ 2 ≤ 0.0339 := by
      have hsq := mul_le_mul hψd hψd (by positivity) (by norm_num)
      nlinarith [hsq, sq_abs ψ, mul_nonneg (sq_nonneg ψ) (sub_nonneg.mpr hd216)]
    have hψ2lam : |ψ| / 2 ≤ lam := by linarith [hψlam, hlam_pos]
    -- a-priori round 2 (through the geometric `c`-lower bound)
    have hψ2L : |ψ| / 2 ≤ |Real.sin θi| := by
      rw [← hlamdef, abs_of_pos hlam_pos]
      exact hψ2lam
    have hcl := perturb_lower_c (N := N) (θ := θi) (ψ := ψ) hN0.le hψpos hψπ hψ2L
    rw [harg, ← hyθ, ← hcdef, ← hlamdef, abs_of_pos hlam_pos] at hcl
    have hfac1 : 0.8699 * lam ≤ lam - |ψ| / 2 := by linarith [hψlam]
    have hfac2 : (0.99858 : ℝ) ≤ 1 - ψ ^ 2 / 24 := by linarith [hψsq1]
    have hchain : 0.43427 * (N * lam * |ψ|) ≤ c := by
      have hstep : N * (0.8699 * lam) * (|ψ| / 2 * 0.99858)
          ≤ N * (lam - |ψ| / 2) * (|ψ| / 2 * (1 - ψ ^ 2 / 24)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hfac1 hN0.le)
          (mul_le_mul_of_nonneg_left hfac2 (by positivity))
          (by positivity)
          (mul_nonneg hN0.le (by nlinarith [hfac1, hlam_pos]))
      calc 0.43427 * (N * lam * |ψ|)
          ≤ N * (0.8699 * lam) * (|ψ| / 2 * 0.99858) := by
            nlinarith [mul_nonneg (mul_nonneg hN0.le hlam_pos.le) (abs_nonneg ψ)]
        _ ≤ N * (lam - |ψ| / 2) * (|ψ| / 2 * (1 - ψ ^ 2 / 24)) := hstep
        _ ≤ c := hcl
    have hx_ap2 : N * lam * |ψ| ≤ 2.303 * c := by
      nlinarith [hchain, mul_nonneg (mul_nonneg hN0.le hlam_pos.le) (abs_nonneg ψ)]
    have hNlam : 64.42 ≤ N * lam := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hNreg) hlam_pos.le,
        mul_nonneg (sub_nonneg.mpr hlamd) hd0.le, hd4, hd0, hlam_pos]
    have hψ005 : ψ ^ 2 ≤ 24 / 1000 := by
      have h1 : 64.42 * |ψ| ≤ 4.606 := by
        nlinarith [hx_ap2, hc2, mul_nonneg (sub_nonneg.mpr hNlam) (abs_nonneg ψ)]
      nlinarith [mul_le_mul h1 h1 (by positivity) (by norm_num), sq_abs ψ]
    -- the quadratic bootstrap
    have hmaster := master_ineq hN0 hlam_pos hcpos hψ2lam hψ005 hcl
    have hx0 : 0 ≤ N * lam * |ψ| / c :=
      div_nonneg (mul_nonneg (mul_nonneg hN0.le hlam_pos.le) (abs_nonneg ψ)) hcpos.le
    have hA0 : (0 : ℝ) ≤ c / (2 * N * lam ^ 2) :=
      div_nonneg hcpos.le (by positivity)
    have hA_le2 : c / (2 * N * lam ^ 2) ≤ 16 / 729 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hNlam2, hc2]
    have hxap : N * lam * |ψ| / c ≤ 2.303 := by
      rw [div_le_iff₀ hcpos]
      linarith [hx_ap2]
    have hx22 : N * lam * |ψ| / c ≤ 2.2 :=
      le_trans (psi_refine hx0 hA0 hA_le2 hxap hmaster (by norm_num)) (by norm_num)
    have hx2104 : N * lam * |ψ| / c ≤ 2.104 :=
      psi_upper hN0 hlam_pos hcpos hψ2lam hψ005 hcl hNlam2 hc2 hx22
    have hupper : N * lam * |ψ| ≤ 2.104 * c := by
      have := (div_le_iff₀ hcpos).mp hx2104
      linarith
    -- the lower window
    have hψB : |ψ| ≤ 2.104 * c / (N * lam) := by
      rw [le_div_iff₀ (mul_pos hN0 hlam_pos)]
      linarith only [hupper]
    have hdisp := perturb_lower_disp N θi ψ (2.104 * c / (N * lam)) hN0.le hψB
    rw [harg, ← hyθ, ← hcdef, ← hlamdef, abs_of_pos hlam_pos] at hdisp
    have hlower := psi_lower hN0 hlam_pos hcpos hdisp le_rfl hNlam2 hc2
    have hlow : 1.91 * c ≤ N * lam * |ψ| := by
      have := (div_le_iff₀ (mul_pos hN0 hlam_pos)).mp hlower
      linarith only [this]
    -- the `c ≤ 1` refinement (two more bootstrap rounds)
    have hc1refine : c ≤ 1 → N * lam * |ψ| ≤ 2.049 * c := by
      intro hc1
      have hA_le1 : c / (2 * N * lam ^ 2) ≤ 8 / 729 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hNlam2, hc1]
      have r1 : N * lam * |ψ| / c ≤ 2.0494 :=
        le_trans (psi_refine hx0 hA0 hA_le1 hx2104 hmaster (by norm_num)) (by norm_num)
      have r2 : N * lam * |ψ| / c ≤ 2.049 :=
        le_trans (psi_refine hx0 hA0 hA_le1 r1 hmaster (by norm_num)) (by norm_num)
      have := (div_le_iff₀ hcpos).mp r2
      linarith
    exact ⟨ψ, by rw [harg]; exact hyθ, hloc, hupper, hlow, hc1refine⟩

end ApproxDegOr
