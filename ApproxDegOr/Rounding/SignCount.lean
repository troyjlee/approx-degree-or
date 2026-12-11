import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

/-!
# Sign of a split real polynomial from its roots above a point

The mathematical core of the pairing criterion (`thm:pairing` of
[Lee], `⇐` direction).  For a real polynomial that splits, the
sign of `p(z)` at a non-root `z` is `sgn(leadingCoeff) · (-1)^{#roots > z}`.
The pairing structure then makes that count have a fixed parity at every grid
point, forcing `|D_P| ≤ 1`.

This file isolates the reusable, geometry-free facts:
* `sign_eval` — the sign-counting lemma;
* `prod_X_sub_C_dvd` and `roots_eq_of_isRoot` — a Finset of `natDegree`-many
  distinct roots is *all* the roots, so the polynomial splits;
* `sign_eval_of_finset` — the two combined.
-/

namespace ApproxDegOr

open Polynomial Finset

/-- A `Finset` of roots gives a sub-multiset of `p.roots`. -/
lemma val_le_roots {p : ℝ[X]} (hp : p ≠ 0) {s : Finset ℝ}
    (hs : ∀ a ∈ s, p.IsRoot a) : s.val ≤ p.roots := by
  classical
  rw [Multiset.le_iff_count]
  intro a
  by_cases ha : a ∈ s
  · rw [Multiset.count_eq_one_of_mem s.nodup (Finset.mem_val.mpr ha), Polynomial.count_roots]
    exact (Polynomial.rootMultiplicity_pos hp).mpr (hs a ha)
  · rw [Multiset.count_eq_zero_of_notMem (fun h => ha (Finset.mem_val.mp h))]
    exact Nat.zero_le _

/-- **The sign-counting lemma.**  For a nonzero split real polynomial with
positive leading coefficient, at a non-root `z` the sign of `p(z)` is
`(-1)^{#roots > z}`. -/
theorem sign_eval {p : ℝ[X]} (hp : p ≠ 0) (hsp : p.Splits) {z : ℝ}
    (hz : ¬ p.IsRoot z) (hlc : 0 < p.leadingCoeff) :
    0 < (-1 : ℝ) ^ (p.roots.countP (fun r => z < r)) * p.eval z := by
  classical
  set F := p.roots.filter (fun r => z < r) with hF
  set G := p.roots.filter (fun r => ¬ z < r) with hG
  have hm : p.roots.countP (fun r => z < r) = Multiset.card F := by
    rw [hF, Multiset.countP_eq_card_filter]
  -- z is not among the roots
  have hznot : z ∉ p.roots := fun h => hz (Polynomial.isRoot_of_mem_roots h)
  -- the product over the roots splits into a factor from F and one from G
  have hprod : (Multiset.map (fun r => z - r) p.roots).prod
      = (Multiset.map (fun r => z - r) F).prod * (Multiset.map (fun r => z - r) G).prod := by
    conv_lhs => rw [show p.roots = F + G from (Multiset.filter_add_not _ _).symm]
    rw [Multiset.map_add, Multiset.prod_add]
  -- the G-factor is positive (roots below z)
  have hGpos : 0 < (Multiset.map (fun r => z - r) G).prod := by
    refine Multiset.prod_pos fun x hx => ?_
    obtain ⟨r, hr, hxr⟩ := Multiset.mem_map.mp hx
    have hrG := (Multiset.mem_filter.mp hr)
    have hrne : z ≠ r := fun h => hznot (h ▸ hrG.1)
    have : r < z := lt_of_le_of_ne (not_lt.mp hrG.2) (Ne.symm hrne)
    rw [← hxr]; linarith
  -- the F-factor is (-1)^m times a positive quantity (roots above z)
  have hFsign : (Multiset.map (fun r => z - r) F).prod
      = (-1 : ℝ) ^ Multiset.card F * (Multiset.map (fun r => r - z) F).prod := by
    rw [show (fun r => z - r) = (fun w : ℝ => -w) ∘ (fun r => r - z) from by
        funext r; simp only [Function.comp_apply]; ring,
      ← Multiset.map_map, Multiset.prod_map_neg, Multiset.card_map]
  have hFpos : 0 < (Multiset.map (fun r => r - z) F).prod := by
    refine Multiset.prod_pos fun x hx => ?_
    obtain ⟨r, hr, hxr⟩ := Multiset.mem_map.mp hx
    have := (Multiset.mem_filter.mp hr).2
    rw [← hxr]; linarith
  rw [hm, hsp.eval_eq_prod_roots z, hprod, hFsign]
  have hsq : (-1 : ℝ) ^ Multiset.card F * (-1 : ℝ) ^ Multiset.card F = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨Multiset.card F, by ring⟩
  have hrw : (-1 : ℝ) ^ Multiset.card F *
        (p.leadingCoeff * ((-1 : ℝ) ^ Multiset.card F * (Multiset.map (fun r => r - z) F).prod
          * (Multiset.map (fun r => z - r) G).prod))
      = ((-1 : ℝ) ^ Multiset.card F * (-1 : ℝ) ^ Multiset.card F) *
        (p.leadingCoeff * ((Multiset.map (fun r => r - z) F).prod
          * (Multiset.map (fun r => z - r) G).prod)) := by ring
  rw [hrw, hsq, one_mul]
  exact mul_pos hlc (mul_pos hFpos hGpos)

/-- For a `Finset` of roots of `p ≠ 0`, the product of the linear factors
divides `p`. -/
theorem prod_X_sub_C_dvd {p : ℝ[X]} (hp : p ≠ 0) {s : Finset ℝ}
    (hs : ∀ a ∈ s, p.IsRoot a) : (∏ a ∈ s, (X - C a)) ∣ p := by
  classical
  have hle : s.val ≤ p.roots := val_le_roots hp hs
  calc (∏ a ∈ s, (X - C a)) = (Multiset.map (fun a => X - C a) s.val).prod :=
        Finset.prod_eq_multiset_prod _ _
    _ ∣ (Multiset.map (fun a => X - C a) p.roots).prod :=
        Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hle)
    _ ∣ p := prod_multiset_X_sub_C_dvd p

/-- A `Finset` of `natDegree`-many distinct roots is *all* the roots: `p`
splits and `p.roots = s.val`. -/
theorem roots_eq_of_isRoot {p : ℝ[X]} (hp : p ≠ 0) {s : Finset ℝ}
    (hcard : s.card = p.natDegree) (hs : ∀ a ∈ s, p.IsRoot a) :
    p.Splits ∧ p.roots = s.val := by
  have hle : s.val ≤ p.roots := val_le_roots hp hs
  have hcards : Multiset.card s.val = s.card := rfl
  have hcard' : Multiset.card p.roots ≤ Multiset.card s.val := by
    rw [hcards, hcard]; exact Polynomial.card_roots' p
  have heq : p.roots = s.val :=
    (Multiset.eq_of_le_of_card_le hle hcard').symm
  refine ⟨?_, heq⟩
  rw [Polynomial.splits_iff_card_roots, heq, hcards, hcard]

/-- Sign of `p(z)` when its roots are exactly a given `Finset` `s`. -/
theorem sign_eval_of_finset {p : ℝ[X]} (hp : p ≠ 0) {s : Finset ℝ}
    (hcard : s.card = p.natDegree) (hs : ∀ a ∈ s, p.IsRoot a)
    (hlc : 0 < p.leadingCoeff) {z : ℝ} (hz : ¬ p.IsRoot z) :
    0 < (-1 : ℝ) ^ (s.filter (fun r => z < r)).card * p.eval z := by
  obtain ⟨hsp, hroots⟩ := roots_eq_of_isRoot hp hcard hs
  have h := sign_eval hp hsp hz hlc
  rwa [hroots, show s.val.countP (fun r => z < r) = (s.filter (fun r => z < r)).card from by
    rw [Multiset.countP_eq_card_filter]; rfl] at h

end ApproxDegOr
