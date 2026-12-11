import ApproxDegOr.Rounding.SharpMirrorRounded

set_option linter.style.header false
-- `show` is used below to beta-reduce applications of the reflected node
-- function `fun j => N - t (d - j)`; the linter flags this usage style.
set_option linter.style.show false

/-!
# The instantiated sharp inward bound (`sharp_inward`)

The final instantiation of `prop:sharpthreshold`: the abstract interpolant of
`sharp_mirror_rounded` is `Exchange.lean`'s `DP` (whose defining property is
exactly `hDval`), and Step 0's reflection `z ↦ N - z` covers the second
orientation.  For any node system within `1` of the Chebyshev targets with
exact endpoints (`d ≥ 4`, `N ≥ (729/128)d²`), at every interior `k`:

* `t_k ≤ N ξ_k` ⟹ `σ_k D_P(t_k - 1) ≤ 1 - 0.55 κ_k/N²`,
* `N ξ_k ≤ t_k` ⟹ `σ_k D_P(t_k + 1) ≤ 1 - 0.55 κ_k/N²`,

(`sharp_inward`), and in particular the `conj:inward` form
`σ_k D_P(t_k ∓ 1) ≤ 1` (`sharp_inward_le_one`) consumed by
`rounding_certifies`.  The reflection identity `DP_reflect`
(`D_P(N - z) = (-1)^d D_{P'}(z)`, `t'_j = N - t_{d-j}`) is proved by
comparing two degree-`≤ d` polynomials at the `d+1` reflected nodes.
-/

namespace ApproxDegOr

open Real Finset Polynomial

/-- Node adjacency, with the quantitative gap, from closeness to the targets. -/
lemma close_step {d : ℕ} {N : ℝ} {t : ℕ → ℝ} (hd : 4 ≤ d)
    (hNreg : 729 / 128 * (d : ℝ) ^ 2 ≤ N)
    (hclose : ∀ j ∈ Finset.range (d + 1), |t j - N * Real.sin (j * Real.pi / (2 * d)) ^ 2| ≤ 1) :
    ∀ i, i < d → t i + (6561 / 512 - 2) ≤ t (i + 1) := by
  intro i hi
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by nlinarith [sq_nonneg ((d : ℝ) - 4)]) hNreg
  have hmingap := min_gap_sharp hd hNreg
  have hgap := grid_gap_ge (d := d) (by omega : 0 < d) (by omega : i < i + 1)
    (by omega : i + 1 ≤ d)
  have h1 := abs_le.mp (hclose i (Finset.mem_range.mpr (by omega)))
  have h2 := abs_le.mp (hclose (i + 1) (Finset.mem_range.mpr (by omega)))
  nlinarith [mul_le_mul_of_nonneg_left hgap hN0.le, hmingap, h1.2, h2.1]

/-- **Step 0, the reflection identity**: `D_P(N - z) = (-1)^d D_{P'}(z)` for
the reflected node system `t'_j = N - t_{d-j}` — two degree-`≤ d` polynomials
agreeing at the `d+1` reflected nodes. -/
lemma DP_reflect {d : ℕ} {N : ℝ} {t : ℕ → ℝ}
    (hadj : ∀ i, i < d → t i < t (i + 1)) (z : ℝ) :
    (DP d t).eval (N - z) = (-1 : ℝ) ^ d * (DP d (fun j => N - t (d - j))).eval z := by
  have hadj' : ∀ i, i < d → (fun j => N - t (d - j)) i < (fun j => N - t (d - j)) (i + 1) := by
    intro i hi
    show N - t (d - i) < N - t (d - (i + 1))
    have h := hadj (d - i - 1) (by omega)
    rw [show d - i - 1 + 1 = d - i from by omega] at h
    rw [show d - (i + 1) = d - i - 1 from by omega]
    linarith
  have hinj := injOn_of_adj hadj
  have hinj' := injOn_of_adj hadj'
  set E : ℝ[X] := (DP d t).comp (C N - X) - C ((-1 : ℝ) ^ d) * DP d (fun j => N - t (d - j))
    with hEdef
  have hE1 : ((DP d t).comp (C N - X)).natDegree ≤ d := by
    refine le_trans natDegree_comp_le ?_
    have hlin : (C N - X : ℝ[X]).natDegree ≤ 1 := by
      refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
      · simp
      · simp
    calc (DP d t).natDegree * (C N - X : ℝ[X]).natDegree
        ≤ d * 1 := Nat.mul_le_mul (DP_natDegree_le hinj) hlin
      _ = d := mul_one d
  have hE2 : (C ((-1 : ℝ) ^ d) * DP d (fun j => N - t (d - j))).natDegree ≤ d :=
    le_trans (natDegree_C_mul_le _ _) (DP_natDegree_le hinj')
  have hEdeg : E.natDegree ≤ d := le_trans (natDegree_sub_le _ _) (max_le hE1 hE2)
  have hz : ∀ x ∈ (range (d + 1)).image (fun j => N - t (d - j)), E.eval x = 0 := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hjd : j ≤ d := by have := Finset.mem_range.mp hj; omega
    simp only [hEdef, eval_sub, eval_mul, eval_C, eval_comp, eval_X]
    rw [show N - (N - t (d - j)) = t (d - j) from by ring,
      DP_eval_node hinj (by omega : d - j ≤ d)]
    have hT' : (DP d (fun j => N - t (d - j))).eval (N - t (d - j)) = (-1 : ℝ) ^ (d + j) := by
      have h := DP_eval_node hinj' (show j ≤ d from hjd)
      simpa using h
    rw [hT']
    have e1 : (-1 : ℝ) ^ (d + (d - j)) = (-1 : ℝ) ^ j := by
      rw [show d + (d - j) = j + 2 * (d - j) from by omega, pow_add, pow_mul]
      norm_num
    have e2 : (-1 : ℝ) ^ d * (-1 : ℝ) ^ (d + j) = (-1 : ℝ) ^ j := by
      rw [← pow_add, show d + (d + j) = j + 2 * d from by omega, pow_add, pow_mul]
      norm_num
    rw [e1, e2, sub_self]
  have hcard : ((range (d + 1)).image (fun j => N - t (d - j))).card = d + 1 := by
    rw [Finset.card_image_of_injOn hinj', card_range]
  have hE0 : E = 0 := eq_zero_of_forall_eval_zero E _ (by rw [hcard]; omega) hz
  have hev := congrArg (Polynomial.eval z) hE0
  simp only [hEdef, eval_sub, eval_mul, eval_C, eval_comp, eval_X, eval_zero] at hev
  linarith

/-- **The instantiated sharp inward bound** (`prop:sharpthreshold`, final
form).  For nodes within `1` of the Chebyshev targets with exact endpoints,
`d ≥ 4`, `N ≥ (729/128)d²`, interior `k`: in the orientation `t_k ≤ N ξ_k`
the mirror value satisfies `σ_k D_P(t_k - 1) ≤ 1 - 0.55 κ_k/N²`, and in the
orientation `N ξ_k ≤ t_k` (via Step 0's reflection)
`σ_k D_P(t_k + 1) ≤ 1 - 0.55 κ_k/N²`. -/
theorem sharp_inward {d k : ℕ} {N : ℝ} {t : ℕ → ℝ}
    (hd : 4 ≤ d) (hk0 : 0 < k) (hkd : k < d)
    (hNreg : 729 / 128 * (d : ℝ) ^ 2 ≤ N)
    (hclose : ∀ j ∈ Finset.range (d + 1), |t j - N * Real.sin (j * Real.pi / (2 * d)) ^ 2| ≤ 1)
    (ht0 : t 0 = 0) (htd : t d = N) :
    (t k ≤ N * Real.sin (k * Real.pi / (2 * d)) ^ 2 →
      (-1 : ℝ) ^ (d + k) * (DP d t).eval (t k - 1)
        ≤ 1 - 0.55 * (2 * (d : ℝ) ^ 2 / Real.sin (k * Real.pi / d) ^ 2) / N ^ 2) ∧
    (N * Real.sin (k * Real.pi / (2 * d)) ^ 2 ≤ t k →
      (-1 : ℝ) ^ (d + k) * (DP d t).eval (t k + 1)
        ≤ 1 - 0.55 * (2 * (d : ℝ) ^ 2 / Real.sin (k * Real.pi / d) ^ 2) / N ^ 2) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by
    have h : (0 : ℕ) < d := by omega
    exact_mod_cast h
  have hdne : (d : ℝ) ≠ 0 := hd0.ne'
  have hstep := close_step hd hNreg hclose
  have hadj : ∀ i, i < d → t i < t (i + 1) := fun i hi => by linarith [hstep i hi]
  have hinj := injOn_of_adj hadj
  constructor
  · intro hdel
    exact sharp_mirror_rounded hd hk0 hkd hNreg (DP_natDegree_le hinj)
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
    have hmain := sharp_mirror_rounded (t := t') hd (by omega : 0 < d - k)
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

/-- **`conj:inward` at the sharp threshold**, in the exact form consumed by
`rounding_certifies`: `σ_k D_P(t_k - 1) ≤ 1` (resp. `σ_k D_P(t_k + 1) ≤ 1`)
in the corresponding orientation. -/
theorem sharp_inward_le_one {d k : ℕ} {N : ℝ} {t : ℕ → ℝ}
    (hd : 4 ≤ d) (hk0 : 0 < k) (hkd : k < d)
    (hNreg : 729 / 128 * (d : ℝ) ^ 2 ≤ N)
    (hclose : ∀ j ∈ Finset.range (d + 1), |t j - N * Real.sin (j * Real.pi / (2 * d)) ^ 2| ≤ 1)
    (ht0 : t 0 = 0) (htd : t d = N) :
    (t k ≤ N * Real.sin (k * Real.pi / (2 * d)) ^ 2 →
      (-1 : ℝ) ^ (d + k) * (DP d t).eval (t k - 1) ≤ 1) ∧
    (N * Real.sin (k * Real.pi / (2 * d)) ^ 2 ≤ t k →
      (-1 : ℝ) ^ (d + k) * (DP d t).eval (t k + 1) ≤ 1) := by
  obtain ⟨h1, h2⟩ := sharp_inward hd hk0 hkd hNreg hclose ht0 htd
  have hpos : 0 ≤ 0.55 * (2 * (d : ℝ) ^ 2 / Real.sin (k * Real.pi / d) ^ 2) / N ^ 2 := by
    positivity
  exact ⟨fun h => le_trans (h1 h) (by linarith),
    fun h => le_trans (h2 h) (by linarith)⟩

end ApproxDegOr
