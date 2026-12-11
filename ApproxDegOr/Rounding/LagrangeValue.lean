import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Exponential

set_option linter.style.header false

/-!
# The Lagrange-value exp bound (Step 6 of `thm:inwardexp`)

The cardinal (Lagrange basis) values `L_k(w) = ∏_{j≠k}(w-t_j)/(t_k-t_j)` are the
`certificate-side` inputs of the assembly (`sharp_headline`).  Their governing
estimate is the elementary exp bound

  `|L_k(w)| ≤ exp( |w-t_k| · ∑_{j≠k} 1/|t_k-t_j| )`,

from `(w-t_j)/(t_k-t_j) = 1 + (w-t_k)/(t_k-t_j)` and `|1+x| ≤ e^{|x|}`.  Feeding
the Step-3 sum `T_k = ∑_{j≠k} 1/|ξ_j-ξ_k|` (with `t_j ≈ N ξ_j`) into this yields
`L_k ≤ 1.190` and the interior `|L_i|` bound.
-/

namespace ApproxDegOr

open Polynomial Finset

/-- `|1 + x| ≤ exp |x|` (the per-factor bound). -/
lemma abs_one_add_le_exp_abs (x : ℝ) : |1 + x| ≤ Real.exp |x| := by
  rcases le_or_gt 0 (1 + x) with h | h
  · rw [abs_of_nonneg h]
    calc 1 + x = x + 1 := by ring
      _ ≤ Real.exp x := Real.add_one_le_exp x
      _ ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
  · rw [abs_of_neg h, abs_of_neg (by linarith : x < 0)]
    calc -(1 + x) ≤ -x + 1 := by linarith
      _ ≤ Real.exp (-x) := Real.add_one_le_exp (-x)

/-- **The Lagrange-value exp bound.**  For distinct nodes `t` on `s ∋ k`,
`|L_k(w)| ≤ exp( ∑_{j∈s\{k}} |w-t_k| / |t_k-t_j| )`. -/
lemma abs_eval_basis_le_exp {ι : Type*} [DecidableEq ι] {s : Finset ι} {t : ι → ℝ} {k : ι} (w : ℝ)
    (hne : ∀ j ∈ s.erase k, t k ≠ t j) :
    |(Lagrange.basis s t k).eval w|
      ≤ Real.exp (∑ j ∈ s.erase k, |w - t k| / |t k - t j|) := by
  have heval : (Lagrange.basis s t k).eval w = ∏ j ∈ s.erase k, (w - t j) / (t k - t j) := by
    rw [show Lagrange.basis s t k = ∏ j ∈ s.erase k, Lagrange.basisDivisor (t k) (t j) from rfl,
        eval_prod]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
    ring
  rw [heval, abs_prod, Real.exp_sum]
  refine Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j hj => ?_)
  have hne' : t k - t j ≠ 0 := sub_ne_zero.mpr (hne j hj)
  rw [show (w - t j) / (t k - t j) = 1 + (w - t k) / (t k - t j) from by field_simp; ring]
  calc |1 + (w - t k) / (t k - t j)|
      ≤ Real.exp |(w - t k) / (t k - t j)| := abs_one_add_le_exp_abs _
    _ = Real.exp (|w - t k| / |t k - t j|) := by rw [abs_div]

/-- **Unit-displacement regime** (the certificate's `|w - t_k| ≤ 1`).  Then
`|L_k(w)| ≤ exp( ∑_{j≠k} 1/|t_k-t_j| )` — the exponent is now the pure node-spacing
sum, ready to be bounded by the Step-3 sum `T_k` via `t_j ≈ N ξ_j`. -/
lemma abs_eval_basis_le_exp_unit {ι : Type*} [DecidableEq ι] {s : Finset ι} {t : ι → ℝ} {k : ι}
    (w : ℝ) (hne : ∀ j ∈ s.erase k, t k ≠ t j) (hw : |w - t k| ≤ 1) :
    |(Lagrange.basis s t k).eval w| ≤ Real.exp (∑ j ∈ s.erase k, 1 / |t k - t j|) := by
  refine le_trans (abs_eval_basis_le_exp w hne) (Real.exp_le_exp.mpr ?_)
  refine Finset.sum_le_sum (fun j hj => ?_)
  have hpos : (0:ℝ) < |t k - t j| := abs_pos.mpr (sub_ne_zero.mpr (hne j hj))
  rw [div_le_div_iff_of_pos_right hpos]
  exact hw

/-- **Numeric closer.**  `exp x ≤ 1.190` for `x ≤ 0.1734` (covers the sharp
exponent `960/5537 ≈ 0.17338`).  Order-4 Taylor upper bound (`Real.exp_bound'`). -/
lemma exp_le_119 {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1734 / 10000) : Real.exp x ≤ 119 / 100 := by
  have hb := Real.exp_bound' hx0 (by linarith) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hb
  norm_num at hb
  nlinarith [hb, pow_le_pow_left₀ hx0 hx 2, pow_le_pow_left₀ hx0 hx 3,
    pow_le_pow_left₀ hx0 hx 4, hx0, hx]

/-- **Numeric closer for the interior bound.**  `exp x ≤ 71981/32805
(= 2.60·5537/6561)` for `0 ≤ x ≤ 0.78572`, covering the sharp interior
exponent `(3 + 2/ρ)·(5/6)/c₀ = 9514560/12109419 ≈ 0.785716`.  Order-6 Taylor
upper bound (`Real.exp_bound'`); the margin is ≈ 2·10⁻⁴. -/
lemma exp_le_260 {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 78572 / 100000) :
    Real.exp x ≤ 71981 / 32805 := by
  have hb := Real.exp_bound' hx0 (by linarith) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hb
  norm_num at hb
  nlinarith [hb, pow_le_pow_left₀ hx0 hx 2, pow_le_pow_left₀ hx0 hx 3,
    pow_le_pow_left₀ hx0 hx 4, pow_le_pow_left₀ hx0 hx 5,
    pow_le_pow_left₀ hx0 hx 6, hx0, hx]

/-- **Rounded-node gap lower bound.**  If `t_k, t_j` are within `1` of the real
targets `N ξ_k, N ξ_j` (rounding + unit displacement), and the trig gap is at
least the sharp-regime minimum `N|ξ_k - ξ_j| ≥ 6561/512`, then the integer-node
gap loses at most the factor `ρ = 1 - 1024/6561 = 5537/6561`:
`|t_k - t_j| ≥ ρ · N|ξ_k - ξ_j|`. -/
lemma node_gap_ge {N tk tj xk xj : ℝ} (hN : 0 ≤ N)
    (hk : |tk - N * xk| ≤ 1) (hj : |tj - N * xj| ≤ 1)
    (hgap : 6561 / 512 ≤ N * |xk - xj|) :
    5537 / 6561 * (N * |xk - xj|) ≤ |tk - tj| := by
  have htri : N * |xk - xj| ≤ |tk - tj| + (|tk - N * xk| + |tj - N * xj|) := by
    have habs : |N * xk - N * xj| = N * |xk - xj| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hN]
    rw [← habs]
    calc |N * xk - N * xj|
        = |(N * xk - tk) + ((tk - tj) + (tj - N * xj))| := by congr 1; ring
      _ ≤ |N * xk - tk| + |(tk - tj) + (tj - N * xj)| := abs_add_le _ _
      _ ≤ |N * xk - tk| + (|tk - tj| + |tj - N * xj|) := by
          have := abs_add_le (tk - tj) (tj - N * xj)
          linarith
      _ = |tk - tj| + (|tk - N * xk| + |tj - N * xj|) := by
          rw [abs_sub_comm (N * xk) tk]; ring
  have h2 : 2 ≤ 1024 / 6561 * (N * |xk - xj|) := by
    have := mul_le_mul_of_nonneg_left hgap (by norm_num : (0:ℝ) ≤ 1024 / 6561)
    linarith [this]
  linarith [hk, hj, htri, h2]

/-- **The sharp-regime cardinal bound `L_k(w) ≤ 1.190`** (part (iv) of
`prop:sharpthreshold`).  Hypotheses: nodes `t` within `1` of the trig targets
`N ξ_j`; trig gaps from `k` at least the sharp minimum `6561/512` (in units of
`N`); the sharpened two-sided Step-3 sum `T_k = ∑_{j≠k} 1/|ξ_k-ξ_j| ≤ (5/6)d²`
(`Tk_sharp_all`); the sharp threshold `N ≥ (729/128)d²`; and the certificate's
unit displacement `|w - t_k| ≤ 1`.  Then the exponent is at most
`(5/6)·(6561/5537)·(128/729) = 960/5537 ≤ 0.1734` and `exp_le_119` closes. -/
theorem abs_basis_le_sharp {ι : Type*} [DecidableEq ι] {s : Finset ι} {t ξ : ι → ℝ} {k : ι}
    {N d : ℝ} (w : ℝ) (hN : 0 < N) (hNreg : 729 / 128 * d ^ 2 ≤ N)
    (hclose : ∀ j ∈ s, |t j - N * ξ j| ≤ 1) (hk : k ∈ s)
    (hgap : ∀ j ∈ s.erase k, 6561 / 512 ≤ N * |ξ k - ξ j|)
    (hsum : ∑ j ∈ s.erase k, 1 / |ξ k - ξ j| ≤ 5 / 6 * d ^ 2)
    (hw : |w - t k| ≤ 1) :
    |(Lagrange.basis s t k).eval w| ≤ 119 / 100 := by
  have hgapN : ∀ j ∈ s.erase k, 5537 / 6561 * (N * |ξ k - ξ j|) ≤ |t k - t j| := fun j hj =>
    node_gap_ge hN.le (hclose k hk) (hclose j (Finset.mem_of_mem_erase hj)) (hgap j hj)
  have hpos : ∀ j ∈ s.erase k, (0:ℝ) < |t k - t j| := fun j hj =>
    lt_of_lt_of_le (by nlinarith [hgap j hj]) (hgapN j hj)
  have hne : ∀ j ∈ s.erase k, t k ≠ t j := fun j hj h =>
    (abs_pos.mp (hpos j hj)) (sub_eq_zero_of_eq h)
  refine le_trans (abs_eval_basis_le_exp_unit w hne hw) ?_
  have hterm : ∀ j ∈ s.erase k, 1 / |t k - t j| ≤ 6561 / 5537 / N * (1 / |ξ k - ξ j|) := by
    intro j hj
    have hx : (0:ℝ) < N * |ξ k - ξ j| := lt_of_lt_of_le (by norm_num) (hgap j hj)
    have hξ : (0:ℝ) < |ξ k - ξ j| := by
      rcases (abs_nonneg (ξ k - ξ j)).lt_or_eq with h | h
      · exact h
      · exfalso; rw [← h, mul_zero] at hx; exact lt_irrefl 0 hx
    calc 1 / |t k - t j|
        ≤ 1 / (5537 / 6561 * (N * |ξ k - ξ j|)) :=
          one_div_le_one_div_of_le (by positivity) (hgapN j hj)
      _ = 6561 / 5537 / N * (1 / |ξ k - ξ j|) := by
          field_simp
  have hsumt : ∑ j ∈ s.erase k, 1 / |t k - t j|
      ≤ 6561 / 5537 / N * ∑ j ∈ s.erase k, 1 / |ξ k - ξ j| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hx0 : (0:ℝ) ≤ ∑ j ∈ s.erase k, 1 / |t k - t j| :=
    Finset.sum_nonneg fun j hj => by positivity
  have hxfin : ∑ j ∈ s.erase k, 1 / |t k - t j| ≤ 1734 / 10000 := by
    refine le_trans hsumt (le_trans
      (mul_le_mul_of_nonneg_left hsum (by positivity)) ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ hN]
    nlinarith [hNreg, sq_nonneg d]
  exact exp_le_119 hx0 hxfin

end ApproxDegOr
