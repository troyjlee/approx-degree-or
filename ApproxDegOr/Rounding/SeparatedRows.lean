import ApproxDegOr.Rounding.SeparatedSpacings

/-! # Uniform bounds on the four rows of the moment estimates -/

namespace ApproxDegOr.PairedMoments
open Finset Real
noncomputable section

def row {m : ℕ} (j : Fin m) : ℕ := min (min (j.val + 1) (m - j.val)) 4

theorem row_mem {m : ℕ} (j : Fin m) : 1 ≤ row j ∧ row j ≤ 4 := by
  have := j.isLt
  unfold row
  omega

theorem radius_row {m : ℕ} (j : Fin m) : radius (row j) = radii m j := by
  change radius (min (min (j.val + 1) (m - j.val)) 4) = radius (min (j.val + 1) (m - j.val))
  unfold radius
  split_ifs <;> first | rfl | omega

theorem targets_strictMono {n m : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ sNode n (m + 1) 1) :
    StrictMono (targets n m) := by
  intro i j hij
  apply chain_lt (m := m + 1) (w := sNode n (m + 1)) (fun k hk ↦ ?_)
    (i := i.val + 1) (j := j.val + 1)
    (Nat.succ_lt_succ hij) (by have := j.isLt; omega)
  linarith [first_le_step (n := n) (by omega) hk]

theorem row_parameters {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 4) :
    0 < gapBound r ∧ 1 / 2 + radius r < gapBound r ∧
    (1 / 2 + radius r) * uBound r ≤ 1 ∧ 0 ≤ slope r ∧ slope r * (1 / 2 + radius r) ≤ 1 := by
  interval_cases r <;> norm_num [gapBound, radius, uBound, slope]

private theorem abs_sum_near {m : ℕ} {s : Fin m → ℝ} (ht : StrictMono s)
    (j : Fin m) {g U : ℝ} (hg : 0 < g)
    (hgaps : ∀ i, i ≠ j → g ≤ |s j - s i|) (hu : |reciprocalSum s j| ≤ U)
    (h2 : min (j.val + 1) (m - j.val) ≤ 2) :
    ∑ i ∈ univ.erase j, |(s j - s i)⁻¹| ≤
      U + if min (j.val + 1) (m - j.val) = 1 then 0 else 2 / g := by
  let M := min (j.val + 1) (m - j.val)
  let I := univ.erase j
  let a (i : Fin m) := (s j - s i)⁻¹
  let e : Fin m := ⟨if j.val + 1 ≤ m - j.val then 0 else m - 1, by
    have := j.isLt; split_ifs <;> omega⟩
  let σ : ℝ := if j.val + 1 ≤ m - j.val then 1 else - 1
  have hσ : |σ| = 1 := by unfold σ; split_ifs <;> norm_num
  have hb (i : Fin m) (hi : i ≠ j) : |a i| ≤ 1 / g := by
    change |(s j - s i)⁻¹| ≤ 1 / g
    rw [abs_inv, ← one_div]; exact one_div_le_one_div_of_le hg (hgaps _ hi)
  have hneg (i : Fin m) (hi : i ∈ I) (he : M = 1 ∨ i ≠ e) : σ * a i ≤ 0 := by
    have hne : i.val ≠ j.val := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
    have hj := j.isLt
    have hi' := i.isLt
    have hne' : M = 1 ∨ i.val ≠ e.val := he.imp_right (fun h h' ↦ h (Fin.ext h'))
    change min (j.val + 1) (m - j.val) = 1 ∨ i.val ≠
      (if j.val + 1 ≤ m - j.val then 0 else m - 1) at hne'
    by_cases h : j.val + 1 ≤ m - j.val
    · simpa only [σ, if_pos h, one_mul, a, inv_nonpos] using
        (sub_nonpos.mpr (ht.monotone (show j ≤ i by
          change j.val ≤ i.val; simp only [if_pos h] at hne'; omega)) : s j - s i ≤ 0)
    · simp only [if_neg h] at hne'
      have hle : i ≤ j := by change i.val ≤ j.val; omega
      simp only [σ, if_neg h, neg_one_mul, neg_nonpos, a, inv_nonneg]
      exact sub_nonneg.mpr (ht.monotone hle)
  have hlin : -(∑ i ∈ I, σ * a i) ≤ U := by
    rw [← mul_sum]
    apply (neg_le_abs _).trans
    rw [abs_mul, hσ, one_mul]
    exact hu
  by_cases h1 : M = 1
  · change (∑ i ∈ I, |a i|) ≤ U + if M = 1 then 0 else 2 / g
    rw [if_pos h1, add_zero]
    rw [← sum_neg_distrib] at hlin
    apply le_trans _ hlin
    apply sum_le_sum
    intro i hi
    have h := abs_of_nonpos (hneg i hi (Or.inl h1))
    simpa only [abs_mul, hσ, one_mul] using h.le
  · change (∑ i ∈ I, |a i|) ≤ U + if M = 1 then 0 else 2 / g
    rw [if_neg h1]
    have hs (i : Fin m) (hi : i ∈ I) :
        |a i| ≤ -(σ * a i) + (if e = i then 2 / g else 0) := by
      by_cases h : e = i
      · rw [if_pos h]
        have h' := (le_abs_self (σ * a i)).trans_eq (by rw [abs_mul, hσ, one_mul])
        have hh := hb i (mem_erase.mp hi).1
        rw [div_eq_mul_inv] at hh ⊢
        linarith only [hh, h']
      · rw [if_neg h, add_zero]
        have hh := abs_of_nonpos (hneg i hi (Or.inr (Ne.symm h)))
        simpa only [abs_mul, hσ, one_mul] using hh.le
    have hsum := sum_le_sum hs
    rw [sum_add_distrib, sum_neg_distrib, sum_ite_eq] at hsum
    split_ifs at hsum <;> linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hg.le]

/-- The actual nodes satisfy every scalar geometry bound needed in their table row.
The last bound is the signed reciprocal sum with a second node omitted. -/
theorem row_geometry {n m : ℕ} (hd : 7 ≤ m + 1) (hn : 2 ≤ n) (hs : 1 ≤ sNode n (m + 1) 1)
    (j : Fin m) :
    let s := targets n m
    let r := row j
    |reciprocalSum s j| ≤ uBound r ∧
    (∀ i, i ≠ j → gapBound r ≤ |s j - s i|) ∧
    reciprocalSquares s j ≤ squaresBound r ∧
    ∀ k, k ≠ j → |∑ i ∈ (univ.erase j).erase k, (s j - s i)⁻¹| ≤ slope r := by
  let M := min (j.val + 1) (m - j.val)
  let s := targets n m
  let r := row j
  have hr := row_mem j
  have hMr : r ≤ M := min_le_left ..
  have hM : 1 ≤ M := hr.1.trans hMr
  have hMr' : (r : ℝ) ≤ M := by exact_mod_cast hMr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.1
  have ht := targets_strictMono hn hs
  have hN : (0 : ℝ) < n - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  obtain ⟨hu0, hV0⟩ := reciprocal_size hN hs ht.injective j
  have hu : |reciprocalSum s j| ≤ uBound r :=
    hu0.trans (by unfold uBound; gcongr)
  have hgr : gapBound r ≤ gapBound M := by
    by_cases h : M ≤ 4
    · exact le_of_eq (congrArg gapBound (min_eq_left h))
    · have he : r = 4 := min_eq_right (by omega)
      rw [he, gapBound, gapBound, if_neg (by decide), if_neg (by omega)]
      have hh : (4 : ℝ) ≤ M := by exact_mod_cast (show 4 ≤ M by omega)
      push_cast; linarith
  have hg (i : Fin m) (hi : i ≠ j) := hgr.trans (interior_distance hd hn hs hi)
  have hpos := (row_parameters hr.1 hr.2).1
  have hb (i : Fin m) (hi : i ≠ j) : |(s j - s i)⁻¹| ≤ 1 / gapBound r := by
    rw [abs_inv, ← one_div]; exact one_div_le_one_div_of_le hpos (hg i hi)
  have hsmall (h : r ≤ 2) : r = M := by dsimp [r, row, M] at *; omega
  have habs (h : r ≤ 2) := abs_sum_near ht j hpos hg hu (show M ≤ 2 from (hsmall h).symm.trans_le h)
  change _ ≤ uBound r ∧ _ ∧ reciprocalSquares s j ≤ squaresBound r ∧ ∀ k, _ → _ ≤ slope r
  refine ⟨hu, hg, ?_, ?_⟩
  · by_cases h : r ≤ 2
    · have hh := habs h
      change (∑ i ∈ univ.erase j, |(s j - s i)⁻¹|) ≤ uBound r +
        (if M = 1 then 0 else 2 / gapBound r) at hh
      rw [← hsmall h] at hh
      have hV : reciprocalSquares s j ≤
          (∑ i ∈ univ.erase j, |(s j - s i)⁻¹|) / gapBound r := by
        rw [sum_div]; apply sum_le_sum
        intro i hi
        have hi' := hb i (mem_erase.mp hi).1
        rw [← sq_abs, pow_two, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hi') (abs_nonneg _)
      apply hV.trans
      rcases (show r = 1 ∨ r = 2 by have : 1 ≤ r := hr.1; omega) with h1 | h2
      · simp only [h1, if_true, add_zero] at hh ⊢
        exact div_le_div_of_nonneg_right hh (by norm_num [gapBound] : (0 : ℝ) ≤ gapBound 1)
      · simp only [h2, show (2 : ℕ) ≠ 1 by decide, if_false] at hh ⊢
        simpa [squaresBound, add_comm] using div_le_div_of_nonneg_right hh
          (by norm_num [gapBound] : (0 : ℝ) ≤ gapBound 2)
    · rw [squaresBound, if_neg (by omega), if_neg (by omega)]
      exact hV0.trans (by gcongr)
  · intro k hk
    let I := univ.erase j
    let a (i : Fin m) := (s j - s i)⁻¹
    have hki : k ∈ I := mem_erase.mpr ⟨hk, mem_univ _⟩
    change |∑ i ∈ I.erase k, a i| ≤ slope r
    by_cases h1 : r = 1
    · have hi := habs (by omega)
      change (∑ i ∈ I, |a i|) ≤ uBound r + (if M = 1 then 0 else _) at hi
      rw [if_pos (by have := hsmall (by omega); omega), add_zero] at hi
      rw [slope, if_pos h1]
      exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum_of_subset_of_nonneg (erase_subset ..)
        (fun i _ _ ↦ abs_nonneg (a i))).trans hi)
    · rw [slope, if_neg h1]
      have he : (∑ i ∈ I.erase k, a i) = reciprocalSum s j - a k := by
        have he := add_sum_erase I a hki
        change (∑ i ∈ I.erase k, a i) = (∑ i ∈ I, a i) - a k
        linarith
      rw [he]
      exact (abs_sub _ _).trans (add_le_add hu (hb k hk))

end
end ApproxDegOr.PairedMoments
