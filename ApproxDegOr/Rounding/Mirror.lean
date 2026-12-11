import ApproxDegOr.Rounding.Exchange
import Mathlib.LinearAlgebra.Lagrange

set_option linter.style.header false
set_option maxHeartbeats 1000000

/-!
# The mirror principle (Step 2 of `thm:inwardexp` of [Lee])

`thm:inwardexp` (the explicit one-sided mirror bound, `conj:inward` for
`n > 3.9 d²`) is proved by a long trigonometric estimate.  Its *algebraic*
heart is Step 2: the observation that when the tested point `w` sits just
inside the node `t_k` (on the side away from the ideal point `s_k`), the
alternation of the interpolation data is exactly synchronized with the sign
pattern of the Lagrange cardinal polynomials, so **the inward cross terms are
automatically nonpositive** and only the outward penalty sum needs bounding.

This file isolates that reduction, `eq:onesided`.  Write `σ_i = (-1)^{d+i}`,
let `D_P` be the oscillating interpolant (`D_P(t_i) = σ_i`) and `T` any
comparison polynomial of degree `≤ d` (in the paper, the rescaled Chebyshev
polynomial), and set the *deficiencies* `η_i := 1 - σ_i T(t_i) ≥ 0`
(`η_0 = η_d = 0`, the endpoints being exact).  With `E := D_P - T` and `L_i`
the Lagrange basis at the nodes, for `w ∈ (t_{k-1}, t_k)`,

  `σ_k (D_P(w) - σ_k) ≤ -(1 - σ_k T(w)) + η_k L_k(w) + Σ_{k<i<d} η_i |L_i(w)|`.

The two geometric inputs — that `L_k(w) > 0` and that each inward cardinal
value has the mirrored sign, `σ_k σ_i L_i(w) ≤ 0` for `i < k` — are taken as
hypotheses here; establishing them (a product-sign count) and bounding the
right-hand side (Steps 3–6, the analytic content that produces the threshold)
are the remaining, harder work.
-/

namespace ApproxDegOr

open Polynomial Finset

/-- **The mirror principle** (`eq:onesided`).  The inward side of a one-step
move is free: with `E = D - T`, deficiencies `η_i = 1 - σ_i T(t_i) ≥ 0`
(endpoints exact) and the sign structure of the cardinal polynomials at
`w ∈ (t_{k-1}, t_k)`, the deviation `σ_k(D(w) - σ_k)` is controlled by the
Chebyshev deficiency at `w` and the *outward* penalty sum alone. -/
theorem mirror_onesided {d : ℕ} {t : ℕ → ℝ} (hinj : Set.InjOn t ↑(range (d + 1)))
    {D T : ℝ[X]} (hDdeg : D.natDegree ≤ d) (hTdeg : T.natDegree ≤ d)
    (hDval : ∀ i, i ≤ d → D.eval (t i) = (-1 : ℝ) ^ (d + i))
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d) {w : ℝ}
    (hη : ∀ i, i ≤ d → 0 ≤ 1 - (-1 : ℝ) ^ (d + i) * T.eval (t i))
    (hηd : (1 : ℝ) - (-1 : ℝ) ^ (d + d) * T.eval (t d) = 0)
    (hLk : 0 < (Lagrange.basis (range (d + 1)) t k).eval w)
    (hLin : ∀ i, i < k →
      (-1 : ℝ) ^ (d + k) * ((-1 : ℝ) ^ (d + i) * (Lagrange.basis (range (d + 1)) t i).eval w) ≤ 0) :
    (-1 : ℝ) ^ (d + k) * D.eval w - 1
      ≤ -(1 - (-1 : ℝ) ^ (d + k) * T.eval w)
        + (1 - (-1 : ℝ) ^ (d + k) * T.eval (t k)) * (Lagrange.basis (range (d + 1)) t k).eval w
        + ∑ i ∈ Ico (k + 1) d,
            (1 - (-1 : ℝ) ^ (d + i) * T.eval (t i)) *
              |(Lagrange.basis (range (d + 1)) t i).eval w| := by
  classical
  set L : ℕ → ℝ := fun i => (Lagrange.basis (range (d + 1)) t i).eval w with hL
  have hσsq : ∀ i : ℕ, ((-1 : ℝ) ^ (d + i)) * ((-1 : ℝ) ^ (d + i)) = 1 := fun i => by
    rw [← pow_add]; exact Even.neg_one_pow ⟨d + i, by ring⟩
  -- `E := D - T` interpolates `E(t_i) = σ_i η_i`
  set E : ℝ[X] := D - T with hE
  have hEdeg : E.degree < (range (d + 1)).card := by
    rw [card_range]
    have hnat : E.natDegree ≤ d := le_trans (natDegree_sub_le _ _) (max_le hDdeg hTdeg)
    calc E.degree ≤ (E.natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
      _ ≤ (d : WithBot ℕ) := by exact_mod_cast hnat
      _ < ((d : ℕ) + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self d
  have hEnode : ∀ i, i ≤ d →
      E.eval (t i) = (-1 : ℝ) ^ (d + i) * (1 - (-1 : ℝ) ^ (d + i) * T.eval (t i)) := by
    intro i hi
    have h := hσsq i
    simp only [hE, eval_sub, hDval i hi]
    rw [mul_sub, mul_one, ← mul_assoc, h, one_mul]
  have hEw : E.eval w = ∑ i ∈ range (d + 1), E.eval (t i) * L i := by
    conv_lhs => rw [Lagrange.eq_interpolate hinj hEdeg, Lagrange.interpolate_apply]
    simp only [Polynomial.eval_finsetSum, eval_mul, eval_C, hL]
  -- terms of `σ_k E(w) = ∑ G i`
  set G : ℕ → ℝ := fun i => (-1 : ℝ) ^ (d + k) * (E.eval (t i) * L i) with hG
  have hSval : (-1 : ℝ) ^ (d + k) * E.eval w = ∑ i ∈ range (d + 1), G i := by
    rw [hEw, Finset.mul_sum]
  -- inward terms nonpositive
  have hGnonpos : ∀ i, i < k → G i ≤ 0 := by
    intro i hik
    have hid : i ≤ d := by omega
    have hval : G i = (1 - (-1 : ℝ) ^ (d + i) * T.eval (t i))
        * ((-1 : ℝ) ^ (d + k) * ((-1 : ℝ) ^ (d + i) * L i)) := by
      simp only [hG]; rw [hEnode i hid]; ring
    rw [hval]
    exact mul_nonpos_of_nonneg_of_nonpos (hη i hid) (hLin i hik)
  -- the `k`-term is `η_k L_k`
  have hGk : G k = (1 - (-1 : ℝ) ^ (d + k) * T.eval (t k)) * L k := by
    simp only [hG]; rw [hEnode k (by omega)]
    linear_combination ((1 - (-1 : ℝ) ^ (d + k) * T.eval (t k)) * L k) * hσsq k
  -- outward terms bounded by `η_i |L_i|`
  have hGtop : ∀ i ∈ Ico (k + 1) d,
      G i ≤ (1 - (-1 : ℝ) ^ (d + i) * T.eval (t i)) * |L i| := by
    intro i hi
    obtain ⟨hik, hid'⟩ := Finset.mem_Ico.mp hi
    have hid : i ≤ d := by omega
    have hval : G i = (1 - (-1 : ℝ) ^ (d + i) * T.eval (t i))
        * ((-1 : ℝ) ^ (d + k) * ((-1 : ℝ) ^ (d + i) * L i)) := by
      simp only [hG]; rw [hEnode i hid]; ring
    have habs : |(-1 : ℝ) ^ (d + k) * ((-1 : ℝ) ^ (d + i) * L i)| = |L i| := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow, one_mul, one_mul]
    rw [hval]
    calc (1 - (-1 : ℝ) ^ (d + i) * T.eval (t i)) * ((-1 : ℝ) ^ (d + k) * ((-1 : ℝ) ^ (d + i) * L i))
        ≤ (1 - (-1 : ℝ) ^ (d + i) * T.eval (t i)) *
            |(-1 : ℝ) ^ (d + k) * ((-1 : ℝ) ^ (d + i) * L i)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hη i hid)
      _ = (1 - (-1 : ℝ) ^ (d + i) * T.eval (t i)) * |L i| := by rw [habs]
  -- the `d`-term vanishes (`η_d = 0`)
  have hGd : G d = 0 := by
    simp only [hG]; rw [hEnode d (le_refl d), show (1 - (-1 : ℝ) ^ (d + d) * T.eval (t d)) = 0 from hηd]
    ring
  -- decompose the sum: `range (d+1) = range k ∪ {k} ∪ Ico (k+1) (d+1)`
  have hd1 : ∑ i ∈ range (d + 1), G i = (∑ i ∈ range k, G i) + ∑ i ∈ Ico k (d + 1), G i := by
    simp only [Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive G (Nat.zero_le k) (by omega)).symm
  have hd2 : ∑ i ∈ Ico k (d + 1), G i = G k + ∑ i ∈ Ico (k + 1) (d + 1), G i := by
    rw [← Finset.sum_Ico_consecutive G (show k ≤ k + 1 by omega) (show k + 1 ≤ d + 1 by omega)]
    congr 1
    rw [Finset.sum_Ico_succ_top (le_refl k), Finset.Ico_self, Finset.sum_empty, zero_add]
  have hd3 : ∑ i ∈ Ico (k + 1) (d + 1), G i = (∑ i ∈ Ico (k + 1) d, G i) + G d :=
    Finset.sum_Ico_succ_top (show k + 1 ≤ d by omega) G
  -- bound each block
  have hb1 : ∑ i ∈ range k, G i ≤ 0 :=
    Finset.sum_nonpos fun i hi => hGnonpos i (Finset.mem_range.mp hi)
  have hb3 : ∑ i ∈ Ico (k + 1) d, G i
      ≤ ∑ i ∈ Ico (k + 1) d, (1 - (-1 : ℝ) ^ (d + i) * T.eval (t i)) * |L i| :=
    Finset.sum_le_sum hGtop
  -- assemble: `σ_k E(w) ≤ η_k L_k + Σ η_i |L_i|`
  have hSbound : (-1 : ℝ) ^ (d + k) * E.eval w
      ≤ (1 - (-1 : ℝ) ^ (d + k) * T.eval (t k)) * L k
        + ∑ i ∈ Ico (k + 1) d, (1 - (-1 : ℝ) ^ (d + i) * T.eval (t i)) * |L i| := by
    rw [hSval, hd1, hd2, hd3, hGd, hGk]
    linarith [hb1, hb3]
  -- convert `σ_k E(w)` back to `σ_k D(w) - 1`
  have hkey : (-1 : ℝ) ^ (d + k) * D.eval w - 1
      = (-1 : ℝ) ^ (d + k) * E.eval w - (1 - (-1 : ℝ) ^ (d + k) * T.eval w) := by
    simp only [hE, eval_sub]; ring
  rw [hkey]
  linarith [hSbound]

/-! ### The Lagrange sign structure

The two geometric hypotheses of `mirror_onesided` are a product-sign count.
Writing `L_i(w) = ∏_{j ≠ i} (w - t_j)/(t_i - t_j)`, a factor is negative iff
exactly one of `t_i - t_j` (negative for `j > i`) and `w - t_j` (negative for
`j ≥ k`, as `t_{k-1} < w < t_k`) is negative.  At the centre `i = k` every
factor is positive; for `i < k` the negatives are exactly `i < j < k`, an odd
count relative to `σ_k σ_i`, so the inward cross value is nonpositive. -/

/-- `L_i` as an explicit product `∏_{j ≠ i} (w - t_j)/(t_i - t_j)`. -/
lemma basis_eval {d : ℕ} (t : ℕ → ℝ) (i : ℕ) (w : ℝ) :
    (Lagrange.basis (range (d + 1)) t i).eval w
      = ∏ j ∈ (range (d + 1)).erase i, (t i - t j)⁻¹ * (w - t j) := by
  rw [Lagrange.basis, eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Lagrange.basisDivisor]
  simp only [eval_mul, eval_C, eval_sub, eval_X]

/-- **Centre sign**: `L_k(w) > 0` for `w ∈ (t_{k-1}, t_k)`. -/
lemma basis_pos_center {d : ℕ} {t : ℕ → ℝ} (hadj : ∀ i, i < d → t i < t (i + 1))
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d) {w : ℝ} (hwlo : t (k - 1) < w) (hwhi : w < t k) :
    0 < (Lagrange.basis (range (d + 1)) t k).eval w := by
  rw [basis_eval]
  refine Finset.prod_pos fun j hj => ?_
  obtain ⟨hjk, hjr⟩ := Finset.mem_erase.mp hj
  have hjd : j ≤ d := by have := Finset.mem_range.mp hjr; omega
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have h1 : 0 < t k - t j := sub_pos.mpr (chain_lt hadj hlt (by omega))
    have h2 : 0 < w - t j := by
      have : t j ≤ t (k - 1) := chain_le hadj (by omega) (by omega)
      linarith
    exact mul_pos (inv_pos.mpr h1) h2
  · have hkj : t k < t j := chain_lt hadj hgt hjd
    have h1 : t k - t j < 0 := by linarith
    have h2 : w - t j < 0 := by linarith
    exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr h1) h2

/-- **Inward sign**: for `i < k`, `σ_k σ_i L_i(w) ≤ 0`. -/
lemma basis_sign_inward {d : ℕ} {t : ℕ → ℝ} (hadj : ∀ i, i < d → t i < t (i + 1))
    {k i : ℕ} (hk0 : 0 < k) (hkd : k < d) (hik : i < k) {w : ℝ}
    (hwlo : t (k - 1) < w) (hwhi : w < t k) :
    (-1 : ℝ) ^ (d + k) * ((-1 : ℝ) ^ (d + i) * (Lagrange.basis (range (d + 1)) t i).eval w) ≤ 0 := by
  set f : ℕ → ℝ := fun j => (t i - t j)⁻¹ * (w - t j) with hf
  have hid : i ≤ d := by omega
  set Pos : Finset ℕ := range i ∪ Ico k (d + 1) with hPos
  set Neg : Finset ℕ := Ico (i + 1) k with hNeg
  have hunion : (range (d + 1)).erase i = Pos ∪ Neg := by
    rw [hPos, hNeg]; ext j
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint Pos Neg := by
    rw [hPos, hNeg]
    simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hbelow : ∀ j, j < k → j ≤ d → t j < w := by
    intro j hj _; have : t j ≤ t (k - 1) := chain_le hadj (by omega) (by omega); linarith
  have habove : ∀ j, k ≤ j → j ≤ d → w < t j := by
    intro j hj hjd; have : t k ≤ t j := chain_le hadj hj hjd; linarith
  have hfpos : ∀ j ∈ Pos, 0 < f j := by
    intro j hj
    rw [hPos, Finset.mem_union] at hj
    simp only [hf]
    rcases hj with hj | hj
    · have hji : j < i := Finset.mem_range.mp hj
      have h1 : 0 < t i - t j := sub_pos.mpr (chain_lt hadj hji hid)
      have h2 : 0 < w - t j := by have := hbelow j (by omega) (by omega); linarith
      exact mul_pos (inv_pos.mpr h1) h2
    · obtain ⟨hjk, hjd⟩ := Finset.mem_Ico.mp hj
      have hjd' : j ≤ d := by omega
      have h1 : t i - t j < 0 := sub_neg.mpr (chain_lt hadj (by omega : i < j) hjd')
      have h2 : w - t j < 0 := by have := habove j hjk hjd'; linarith
      exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr h1) h2
  have hfneg : ∀ j ∈ Neg, f j < 0 := by
    intro j hj
    rw [hNeg, Finset.mem_Ico] at hj
    simp only [hf]
    obtain ⟨hij, hjk⟩ := hj
    have hjd' : j ≤ d := by omega
    have h1 : t i - t j < 0 := sub_neg.mpr (chain_lt hadj (by omega : i < j) hjd')
    have h2 : 0 < w - t j := by have := hbelow j (by omega) hjd'; linarith
    exact mul_neg_of_neg_of_pos (inv_lt_zero.mpr h1) h2
  have hLval : (Lagrange.basis (range (d + 1)) t i).eval w
      = (∏ j ∈ Pos, f j) * ∏ j ∈ Neg, f j := by
    rw [basis_eval, hunion, Finset.prod_union hdisj]
  have hPospos : 0 < ∏ j ∈ Pos, f j := Finset.prod_pos hfpos
  have hNegprod : ∏ j ∈ Neg, (-(f j)) = (-1 : ℝ) ^ Neg.card * ∏ j ∈ Neg, f j := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by ring
  have hNegpos : 0 < ∏ j ∈ Neg, (-(f j)) := Finset.prod_pos fun j hj => neg_pos.mpr (hfneg j hj)
  have hNcard : Neg.card = k - (i + 1) := by rw [hNeg, Nat.card_Ico]
  have hpos : 0 < (-1 : ℝ) ^ (k - (i + 1)) * (Lagrange.basis (range (d + 1)) t i).eval w := by
    rw [hLval,
      show (-1 : ℝ) ^ (k - (i + 1)) * ((∏ j ∈ Pos, f j) * ∏ j ∈ Neg, f j)
        = (∏ j ∈ Pos, f j) * ((-1 : ℝ) ^ (k - (i + 1)) * ∏ j ∈ Neg, f j) from by ring,
      ← hNcard, ← hNegprod]
    exact mul_pos hPospos hNegpos
  have hexp : (-1 : ℝ) ^ (d + k) * (-1) ^ (d + i) = -(-1 : ℝ) ^ (k - (i + 1)) := by
    rw [← pow_add, show d + k + (d + i) = 2 * (d + i) + (k - (i + 1)) + 1 from by omega]
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one]; ring
  rw [← mul_assoc, hexp, neg_mul]
  linarith [hpos]

/-- **The mirror principle, sign structure discharged** (`eq:onesided`).  Same
as `mirror_onesided`, but with the Lagrange sign hypotheses proved from the
geometry (`w` strictly between `t_{k-1}` and `t_k`, nodes strictly increasing). -/
theorem mirror_onesided_geom {d : ℕ} {t : ℕ → ℝ} (hadj : ∀ i, i < d → t i < t (i + 1))
    {D T : ℝ[X]} (hDdeg : D.natDegree ≤ d) (hTdeg : T.natDegree ≤ d)
    (hDval : ∀ i, i ≤ d → D.eval (t i) = (-1 : ℝ) ^ (d + i))
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d) {w : ℝ} (hwlo : t (k - 1) < w) (hwhi : w < t k)
    (hη : ∀ i, i ≤ d → 0 ≤ 1 - (-1 : ℝ) ^ (d + i) * T.eval (t i))
    (hηd : (1 : ℝ) - (-1 : ℝ) ^ (d + d) * T.eval (t d) = 0) :
    (-1 : ℝ) ^ (d + k) * D.eval w - 1
      ≤ -(1 - (-1 : ℝ) ^ (d + k) * T.eval w)
        + (1 - (-1 : ℝ) ^ (d + k) * T.eval (t k)) * (Lagrange.basis (range (d + 1)) t k).eval w
        + ∑ i ∈ Ico (k + 1) d,
            (1 - (-1 : ℝ) ^ (d + i) * T.eval (t i)) *
              |(Lagrange.basis (range (d + 1)) t i).eval w| :=
  mirror_onesided (injOn_of_adj hadj) hDdeg hTdeg hDval hk0 hkd hη hηd
    (basis_pos_center hadj hk0 hkd hwlo hwhi)
    (fun i hik => basis_sign_inward hadj hk0 hkd hik hwlo hwhi)

end ApproxDegOr
