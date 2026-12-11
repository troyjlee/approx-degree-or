import ApproxDegOr.Rounding.NearestInfinite
import ApproxDegOr.Rounding.NearestTies

/-! # Lower growth of the unavoidable failure count

Disjoint one-sided approximants give distinct failing grid sizes. Inverting
the sublinear double-logarithmic height bound gives the quantitative lower
bound in the paper. Here the count uses the grid length parameter `N = n-1`.
-/

namespace ApproxDegOr.Nearest
open Finset Real Filter
noncomputable section

/-- Count all grids up to and including `X` on which every nearest support fails. -/
def unavoidableUpTo (d X : ℕ) : ℕ := by
  classical
  exact ((range (X + 1)).filter (fun N => Unavoidable N d)).card

private lemma count_sequence {P : ℕ → Prop} [DecidablePred P] {n : ℕ → ℕ}
    (strict : StrictMono n) (fail : ∀ᶠ i in atTop, P (n i))
    (bound : ∀ s : ℝ, 0 < s → ∃ C : ℝ, ∀ i, 1 < n i → log (log (n i)) ≤ C + s * i) :
    Tendsto (fun X : ℕ => (((range (X + 1)).filter P).card : ℝ) / log (log X)) atTop atTop := by
  obtain ⟨M, hm⟩ := eventually_atTop.mp fail
  apply tendsto_atTop.mpr
  intro B
  let b := max 1 B
  have bp : 0 < b := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨C, hC⟩ := bound (1 / (2 * b)) (by positivity)
  let K := ⌈max 0 (2 * (b * C + M))⌉₊ + M + 2
  have loglog : Tendsto (fun X : ℕ => log (log X)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (n K), eventually_gt_atTop 1,
    loglog.eventually_gt_atTop 0] with X big x1 pos
  have ex : ∃ i, X < n i := ⟨X + 1, (Nat.lt_succ_self X).trans_le strict.le_apply⟩
  let m := Nat.find ex
  have xm : X < n m := Nat.find_spec ex
  have km : K < m := strict.lt_iff_lt.mp (big.trans_lt xm)
  have small (j : ℕ) (hj : j < m) : n j ≤ X := le_of_not_gt (Nat.find_min ex hj)
  have sub : (Finset.Ico M m).image n ⊆ (range (X + 1)).filter P := by
    rintro _ ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    obtain ⟨lo, hi⟩ := mem_Ico.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (small _ hi)), hm _ lo⟩
  have cnt := Finset.card_le_card sub
  rw [card_image_of_injective _ strict.injective, Nat.card_Ico] at cnt
  have Mm : M ≤ m := by dsimp [K] at km; omega
  have cntR : (m : ℝ) - M ≤ (((range (X + 1)).filter P).card : ℝ) := by
    exact_mod_cast (show (m : ℤ) - (M : ℤ) ≤ (((range (X + 1)).filter P).card : ℤ) by omega)
  have bnd := hC m (by omega)
  have xx : (1 : ℝ) < X := by exact_mod_cast x1
  have mon := log_le_log (log_pos xx) (log_le_log (by linarith : (0 : ℝ) < X)
    (by exact_mod_cast xm.le : (X : ℝ) ≤ n m))
  have upper := mul_le_mul_of_nonneg_left (mon.trans bnd) bp.le
  rw [mul_add, ←mul_assoc, show b * (1 / (2 * b)) = 1 / 2 by field_simp] at upper
  have ceil := (le_max_right 0 (2 * (b * C + M))).trans (Nat.le_ceil _)
  have minm : (⌈max 0 (2 * (b * C + M))⌉₊ : ℝ) ≤ m := by
    exact_mod_cast (show ⌈max 0 (2 * (b * C + M))⌉₊ ≤ m by dsimp [K] at km; omega)
  apply (le_max_right 1 B).trans
  apply (le_div_iff₀ pos).mpr
  linarith only [upper, ceil, minm, cntR]

private lemma first_grid_fails {d N : ℕ} (hd : 7 ≤ d) {t : ℕ → ℤ} (ht : NearestSupport N d t)
    (h : 1 < levelSign d 1 * (DP d (fun i => (t i : ℝ))).eval ((t 1 : ℝ) + 1)) : GridFails N d t := by
  have adj (i : ℕ) (hi : i < d) : (t i : ℝ) < t (i + 1) := by exact_mod_cast ht.2.2.1 i hi
  have lo := ht.2.2.1 0 (by omega)
  rw [ht.1] at lo
  change 0 < t 1 at lo
  have ub := chain_lt adj (show 1 < d by omega) (le_refl d)
  rw [ht.2.1] at ub
  have le : t 1 < N := by exact_mod_cast ub
  refine ⟨t 1 + 1, by omega, by omega, ?_⟩
  have abs := h.trans_le (le_abs_self _)
  simpa [levelSign, abs_mul, abs_pow] using abs

/-- The witnesses give actual failures on the integer grid, and a nearest
support exists at each of the arbitrarily large sizes obtained. -/
theorem arbitrarily_large_unavoidable {d : ℕ} (hd : 7 ≤ d) (L : ℕ) :
    ∃ N : ℕ, L ≤ N ∧ Unavoidable N d := by
  obtain ⟨N, bound, large, fails⟩ := infinitely_many_failures hd L
  exact ⟨N, bound, ⟨_, canonical_support (by omega) large⟩,
    fun t ht => first_grid_fails hd ht (fails t ht)⟩

/-- For every degree at least seven, the number of unavoidable failures
through `X`, divided by `log (log X)`, tends to infinity under Roth's
bound for the first normalized extremum. -/
theorem unavoidable_count_div_loglog {d : ℕ} (hd : 7 ≤ d) (R : RothBound (extremum d 1)) :
    Tendsto (fun X : ℕ => (unavoidableUpTo d X : ℝ) / log (log X)) atTop atTop := by
  classical
  have irr : Irrational (extremum d 1) := by simpa [extremum] using first_extremum_irrational (d := d) (by omega)
  obtain ⟨n, strict, good, upper⟩ := one_sided_sequence irr R
  apply count_sequence (P := fun N => Unavoidable N d) strict _ upper
  have ev := strict.tendsto_atTop.eventually (first_neighbor_fails hd)
  filter_upwards [ev, strict.tendsto_atTop.eventually_gt_atTop (d ^ 2)] with i h hi
  obtain ⟨_, p, odd, lo, up⟩ := good i
  exact ⟨⟨_, canonical_support (by omega) hi⟩, fun t ht => first_grid_fails hd ht (h p odd lo up t ht)⟩

end
end ApproxDegOr.Nearest
