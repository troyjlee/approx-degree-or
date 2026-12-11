import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! # Counting the near-tie denominators under Roth's irrationality bound

A pair of hits gives an approximation with denominator equal to their
difference. Applying the irrationality bound to the difference gives a
uniform lower bound on the distance between their `ε`-th powers.
-/

namespace ApproxDegOr.Nearest

open Real Finset Set
noncomputable section

/-- The irrationality bound supplied by Roth for an algebraic irrational.
In this power form (q|qα-p|^γ≥c_γ), for each (0<γ<1). -/
def RothBound (α : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ c : ℝ, 0 < c ∧
    ∀ q : ℕ, 0 < q → ∀ p : ℤ, c ≤ (q : ℝ) * |(q : ℝ) * α - p| ^ γ

/-- An approximation with the indicated (possibly unreduced) denominator. -/
def Hit (α K : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ ∃ p : ℤ, |(n : ℝ) * α - p| ≤ K / n

noncomputable def hitsUpTo (α K : ℝ) (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X + 1)).filter (Hit α K)

private lemma gap {α K γ c : ℝ} (Kp : 0 < K) (g0 : 0 < γ) (g1 : γ < 1) (cp : 0 < c)
    (roth : ∀ q : ℕ, 0 < q → ∀ p : ℤ, c ≤ (q : ℝ) * |(q : ℝ) * α - p| ^ γ)
    {m n : ℕ} (hm : Hit α K m) (hn : Hit α K n) (hmn : m < n) :
    min (1 / 2) (c / (4 * K) ^ γ) * (n : ℝ) ^ γ ≤ (n : ℝ) - m := by
  obtain ⟨mp, p, pm⟩ := hm
  obtain ⟨np, q, qn⟩ := hn
  have mr : (0 : ℝ) < m := by exact_mod_cast mp
  have nr : (0 : ℝ) < n := by exact_mod_cast np
  have diff : (m : ℝ) < n := by exact_mod_cast hmn
  by_cases hn2 : (n : ℝ) ≤ 2 * m
  · have hN : K / n ≤ K / m := div_le_div_of_nonneg_left Kp.le mr diff.le
    have err : |((n : ℝ) - m) * α - ((q - p : ℤ) : ℝ)| ≤ 4 * K / n := by
      calc _ = |((n : ℝ) * α - q) - ((m : ℝ) * α - p)| := by push_cast; ring_nf
           _ ≤ |(n : ℝ) * α - q| + |(m : ℝ) * α - p| := abs_sub _ _
           _ ≤ 2 * (K / m) := by linarith only [qn, pm, hN]
           _ ≤ _ := by
             rw [le_div_iff₀ nr]
             calc _ ≤ 2 * (K / m) * (2 * m) := mul_le_mul_of_nonneg_left hn2 (by positivity)
                  _ = _ := by field_simp; ring
    have hp := roth (n - m) (by omega) (q - p)
    rw [Nat.cast_sub hmn.le] at hp
    have est := hp.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) err g0.le)
      (sub_nonneg.mpr diff.le))
    rw [div_rpow (by positivity) nr.le] at est
    have est' := (le_div_iff₀ (rpow_pos_of_pos nr γ)).mp
      (show c ≤ (((n : ℝ) - m) * (4 * K) ^ γ) / (n : ℝ) ^ γ by rwa [←mul_div_assoc] at est)
    have u : c / (4 * K) ^ γ * (n : ℝ) ^ γ ≤ (n : ℝ) - m := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans u
  · have pow : (n : ℝ) ^ γ ≤ n := by
      simpa using rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ n by exact_mod_cast np) g1.le
    calc _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ γ := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
         _ ≤ _ := by linarith

private lemma power_spacing {α K : ℝ} (Kb : 0 < K) (R : RothBound α) {s : ℝ}
    (sp : 0 < s) (s1 : s < 1) : ∃ b : ℝ, 0 < b ∧ ∀ {m n : ℕ}, Hit α K m → Hit α K n → m < n →
      b ≤ (n : ℝ) ^ s - (m : ℝ) ^ s := by
  let g := 1 - s
  have g0 : 0 < g := by dsimp [g]; linarith
  have g1 : g < 1 := by dsimp [g]; linarith
  obtain ⟨c, cp, roth⟩ := R g g0 g1
  let C := min (1 / 2) (c / (4 * K) ^ g)
  have Cp : 0 < C := lt_min (by norm_num) (by positivity)
  refine ⟨s * C, mul_pos sp Cp, ?_⟩
  intro m n hm hn hmn
  have mr : (0 : ℝ) < m := by exact_mod_cast hm.1
  have nr : (0 : ℝ) < n := by exact_mod_cast hn.1
  have mn : (m : ℝ) < n := by exact_mod_cast hmn
  have hg := gap Kb g0 g1 cp roth hm hn hmn
  change C * (n : ℝ) ^ g ≤ (n : ℝ) - m at hg
  have hd := (concaveOn_rpow sp.le s1.le).le_slope_of_hasDerivAt
    (show (m : ℝ) ∈ Ici (0 : ℝ) from mr.le) nr.le mn (hasDerivAt_rpow_const (Or.inl nr.ne'))
  rw [slope_def_field] at hd
  have der := (le_div_iff₀ (sub_pos.mpr mn)).mp hd
  have pw : (n : ℝ) ^ (s - 1) = ((n : ℝ) ^ g)⁻¹ := by
    rw [show s - 1 = -g by dsimp [g]; ring, rpow_neg nr.le]
  rw [pw] at der
  have step : C ≤ ((n : ℝ) - m) / (n : ℝ) ^ g := (le_div_iff₀ (by positivity)).mpr hg
  calc s * C ≤ s * (((n : ℝ) - m) / (n : ℝ) ^ g) := mul_le_mul_of_nonneg_left step sp.le
       _ = _ := by ring
       _ ≤ _ := der

/-- Every (K/q^2) approximation is counted, including repeated fractions.
Roth's bound is an explicit hypothesis of this theorem. -/
theorem count_hits {α K : ℝ} (Kp : 0 < K) (R : RothBound α) {ε : ℝ} (ep : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℕ, 1 ≤ X → ((hitsUpTo α K X).card : ℝ) ≤ B * (X : ℝ) ^ ε := by
  classical
  let s := min ε (1 / 2)
  have sp : 0 < s := lt_min ep (by norm_num)
  obtain ⟨b, bp, space⟩ := power_spacing Kp R sp (show s < 1 by dsimp [s]; exact (min_le_right _ _).trans_lt (by norm_num))
  let idx (q : ℕ) := ⌊(q : ℝ) ^ s / b⌋₊
  have monot {m n : ℕ} (hm : Hit α K m) (hn : Hit α K n) (mn : m < n) : idx m < idx n := by
    have gap := space hm hn mn
    have nonneg (q : ℕ) : 0 ≤ (q : ℝ) ^ s / b := by positivity
    have lo := Nat.floor_le (nonneg m)
    have hi := Nat.lt_floor_add_one ((n : ℝ) ^ s / b)
    change (idx m : ℝ) ≤ _ at lo
    change _ < (idx n : ℝ) + 1 at hi
    have step : (m : ℝ) ^ s / b + 1 ≤ (n : ℝ) ^ s / b := by
      calc _ = ((m : ℝ) ^ s + b) / b := by field_simp
           _ ≤ _ := div_le_div_of_nonneg_right (by linarith) bp.le
    have h : (idx m : ℝ) < idx n := by linarith
    exact_mod_cast h
  refine ⟨1 / b + 1, by positivity, ?_⟩
  intro X xp
  let T := hitsUpTo α K X
  have hi : Set.InjOn idx (T : Set ℕ) := by
    intro m hm n hn he
    rcases lt_trichotomy m n with h|h|h
    · exact False.elim ((monot (mem_filter.mp hm).2 (mem_filter.mp hn).2 h).ne he)
    · exact h
    · exact False.elim ((monot (mem_filter.mp hn).2 (mem_filter.mp hm).2 h).ne he.symm)
  have sub : T.image idx ⊆ range (idx X + 1) := by
    rintro _ h
    obtain ⟨q, hq, rfl⟩ := mem_image.mp h
    have le : q ≤ X := by have := mem_range.mp (mem_filter.mp hq).1; omega
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
      (rpow_le_rpow (by positivity) (by exact_mod_cast le) sp.le) bp.le)))
  have cnt := Finset.card_le_card sub
  rw [card_image_of_injOn hi, card_range] at cnt
  have cnt' : (T.card : ℝ) ≤ (idx X : ℝ) + 1 := by exact_mod_cast cnt
  have fl : (idx X : ℝ) ≤ (X : ℝ) ^ s / b := Nat.floor_le (by positivity)
  have xr : (1 : ℝ) ≤ X := by exact_mod_cast xp
  have pow := rpow_le_rpow_of_exponent_le xr (min_le_left ε (1 / 2))
  have pos : 1 ≤ (X : ℝ) ^ ε := one_le_rpow xr ep.le
  change (X : ℝ) ^ s ≤ _ at pow
  change (T.card : ℝ) ≤ _
  calc _ ≤ (X : ℝ) ^ ε / b + 1 := by linarith only [cnt', fl, div_le_div_of_nonneg_right pow bp.le]
       _ ≤ (X : ℝ) ^ ε / b + (X : ℝ) ^ ε := by linarith only [pos]
       _ = _ := by ring

end
end ApproxDegOr.Nearest
