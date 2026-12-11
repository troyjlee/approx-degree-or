import ApproxDegOr.Rounding.SeparatedSums
import ApproxDegOr.Rounding.LowDegreeTables

/-! # Certifying roundings under first-gap separation

The signed contributions on the two faces are controlled by the one-sided
weight sums. Brouwer's theorem then gives a common zero of the actual moment
map, and its split roots give the required integer certificate.
-/

namespace ApproxDegOr
namespace PairedMoments
open Finset Real
noncomputable section

private def orientation (m : ℕ) (flip : Bool) : Equiv.Perm (Fin m) :=
  if flip then Fin.revPerm else Equiv.refl _

private def direction (flip : Bool) : ℝ := if flip then - 1 else 1

private theorem oriented_faces {n m : ℕ} (hd : 7 ≤ m + 1) (hn : 2 ≤ n) (hs : 1 ≤ sNode n (m + 1) 1)
    (c : Fin m → ℝ) (hc : ∀ i, |c i - targets n m i| ≤ radii m i) (flip : Bool)
    (k : Fin m) (hhalf : 2 * (k.val + 1) ≤ m + 1) :
    let σ := direction flip
    let k' := orientation m flip k
    let b := σ * (c k' - targets n m k')
    let F := σ * moments (targets n m) (signs m) c k'
    (b = -radius (row k) → F < 0) ∧ (b = radius (row k) → 0 < F) := by
  let τ := orientation m flip
  let σ := direction flip
  let s := targets n m
  let b := σ * (c (τ k) - s (τ k))
  let F (i : Fin m) := σ * contribution n m c (τ k) (τ i)
  have hσ : σ = 1 ∨ σ = -1 := by cases flip <;> simp [σ, direction]
  have habs : |σ| = 1 := by rcases hσ with he | he <;> rw [he] <;> norm_num
  have hsq : σ * σ = 1 := by rcases hσ with he | he <;> rw [he] <;> norm_num
  have hrow (i : Fin m) : row (τ i) = row i := by
    cases flip <;> first | rfl | exact row_rev i
  have hcharge (i : Fin m) : charge (τ k) (τ i) = charge k i := by
    cases flip <;> first | rfl | exact charge_rev k i
  have hsum : (∑ i, F i) = σ * moments s (signs m) c (τ k) := by
    unfold F
    rw [← mul_sum, Equiv.sum_comp τ (contribution n m c (τ k))]
    rfl
  have hmag (i : Fin m) (hi : i ≠ k) : |F i| ≤ charge k i := by
    have h := (cross_contribution hd hn hs c (τ.injective.ne hi) (hc _)).1
    have hw := weight_le_unit hn hs (τ k) (τ i)
    change |σ * _| ≤ _
    rw [abs_mul, habs, one_mul, ← hcharge i]
    apply h.trans
    unfold charge
    rw [mul_comm (crossBound _)]
    apply mul_le_mul_of_nonneg_right hw
    unfold crossBound; split_ifs <;> norm_num
  have horder {i j : Fin m} (hij : i < j) : 0 < σ * (s (τ j) - s (τ i)) := by
    have ht := targets_strictMono hn hs
    cases flip
    · change 0 < 1 * (s j - s i)
      rw [one_mul]; exact sub_pos.mpr (ht hij)
    · change 0 < (-1) * (s j.rev - s i.rev)
      rw [neg_one_mul, neg_sub]; exact sub_pos.mpr (ht (Fin.rev_lt_rev.mpr hij))
  have hsign (i : Fin m) (hi : i ≠ k) : 0 ≤ (σ * (s (τ i) - s (τ k))) * F i := by
    have h := (cross_contribution hd hn hs c (τ.injective.ne hi) (hc _)).2
    change 0 ≤ (s (τ i) - s (τ k)) * contribution n m c (τ k) (τ i) at h
    change 0 ≤ (σ * (s (τ i) - s (τ k))) * (σ * contribution n m c (τ k) (τ i))
    calc
      0 ≤ _ := h
      _ = _ := by linear_combination - ((s (τ i) - s (τ k)) * contribution n m c (τ k) (τ i)) * hsq
  obtain ⟨hlo, hhi⟩ := sum_charges hd k hhalf F hmag (fun i hi ↦ by
    by_contra! hp
    have hneg : σ * (s (τ i) - s (τ k)) < 0 := by linarith only [horder hi]
    exact (not_lt_of_ge (hsign i hi.ne)) (mul_neg_of_neg_of_pos hneg hp))
    (fun i hi ↦ by
      by_contra! hp
      exact (not_lt_of_ge (hsign i hi.ne')) (mul_neg_of_pos_of_neg (horder hi) hp))
  have hdiag : |F k - b| < radius (row k) - diagonalBound (row k) := by
    have h := diagonal_contribution hd hn hs c (τ k) (hc _)
    rw [← radius_row, hrow] at h
    change |σ * _ - σ * _| < _
    rwa [← mul_sub, abs_mul, habs, one_mul]
  have hedge (hk : k.val = 0) : F k ≤ b := by
    have h := endpoint_diagonal hd hn hs c (τ k) (hc _) hσ (fun i hi ↦ by
      obtain ⟨j, rfl⟩ := τ.surjective i
      have hkj : k < j := by
        have he : k.val ≠ j.val := fun e ↦ hi (congrArg τ (Fin.ext e).symm)
        change k.val < j.val; omega
      linarith only [horder hkj])
    change σ * _ ≤ σ * _
    linarith only [h]
  obtain ⟨hlower, hupper⟩ := budget_margins k hhalf
  change (b = -radius (row k) → σ * moments s (signs m) c (τ k) < 0) ∧
    (b = radius (row k) → 0 < σ * moments s (signs m) c (τ k))
  rw [← hsum]
  obtain ⟨hdiagL, hdiagH⟩ := abs_lt.mp hdiag
  constructor
  · intro hb
    by_cases h0 : k.val = 0
    · rw [if_pos h0] at hupper; linarith only [hedge h0, hb, hhi, hupper]
    · rw [if_neg h0] at hupper; linarith only [hb, hhi, hupper, hdiagH]
  · intro hb; linarith only [hb, hlo, hlower, hdiagL]

/-- The face-sign lemma for all the separated Chebyshev grids of degree at least seven. -/
theorem separated_faceSigns {n m : ℕ} (hd : 7 ≤ m + 1) (hn : 2 ≤ n) (hs : 1 ≤ sNode n (m + 1) 1) :
    FaceSigns n m := by
  intro c hc k
  let s := targets n m
  have hb (i : Fin m) : |c i - s i| ≤ radii m i := by
    have hl := hc.1 i
    have hh := hc.2 i
    change s i - radii m i ≤ c i at hl
    change c i ≤ s i + radii m i at hh
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  change (c k = s k - radii m k → moments s (signs m) c k < 0) ∧
    (c k = s k + radii m k → 0 < moments s (signs m) c k)
  rw [← radius_row k]
  by_cases h : 2 * (k.val + 1) ≤ m + 1
  · have H := oriented_faces hd hn hs c hb false k h
    change (1 * (c k - s k) = -radius (row k) → 1 * moments s (signs m) c k < 0) ∧
      (1 * (c k - s k) = radius (row k) → 0 < 1 * moments s (signs m) c k) at H
    simp only [one_mul] at H
    exact ⟨fun hc ↦ H.1 (by linarith), fun hc ↦ H.2 (by linarith)⟩
  · have hh : 2 * (k.rev.val + 1) ≤ m + 1 := by
      change 2 * (m - (k.val + 1) + 1) ≤ m + 1; have := k.isLt; omega
    have H := oriented_faces hd hn hs c hb true k.rev hh
    change ((-1) * (c k.rev.rev - s k.rev.rev) = -radius (row k.rev) →
      (-1) * moments s (signs m) c k.rev.rev < 0) ∧
      ((-1) * (c k.rev.rev - s k.rev.rev) = radius (row k.rev) →
      0 < (-1) * moments s (signs m) c k.rev.rev) at H
    rw [Fin.rev_rev, row_rev] at H
    exact ⟨fun hc ↦ by linarith only [H.2 (by linarith only [hc])],
      fun hc ↦ by linarith only [H.1 (by linarith only [hc])]⟩

end
end PairedMoments

/-- **`thm:separated` of [Lee]**. First-gap
separation guarantees a strictly increasing certifying floor/ceiling rounding within `47/50`
of the Chebyshev extrema, in every degree. The certificate determines the unique minimax
polynomial. Degrees three to six use the explicit tables of `LowDegreeTables`, degrees seven
and above the uniform estimates. -/
theorem separated_rounding {n d : ℕ} (hd : 1 ≤ d) (hn : d < n)
    (hs : 1 ≤ sNode n d 1) : SeparatedOptimalRounding n d := by
  apply separated_rounding_of_faceSigns hd hn hs
  intro h3
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp only [Nat.succ_sub_one]
  by_cases h7 : 7 ≤ m + 1
  · exact PairedMoments.separated_faceSigns h7 (by omega) hs
  · exact PairedMoments.lowDegree_faceSigns (by omega) (by omega) (by omega) hs

end ApproxDegOr
