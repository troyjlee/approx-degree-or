import ApproxDegOr.Rounding.NeighborTest

/-! # The score, its barycentric formula, and the update after a single exchange -/

namespace ApproxDegOr.Forced
open Polynomial Finset
noncomputable section

abbrev signAt (d k : ℕ) : ℝ := (-1 : ℝ) ^ (d + k)
abbrev nodes (d : ℕ) := range (d + 1)

def residual (d k : ℕ) (t : ℕ → ℝ) (x : ℝ) (f : ℝ[X]) : ℝ :=
  (f.eval x - signAt d k) / (Qpoly d k t).eval x

def score (d k : ℕ) (t : ℕ → ℝ) (x : ℝ) : ℝ := residual d k t x (DP d t)

def deficit (d : ℕ) (t : ℕ → ℝ) (f : ℝ[X]) (j : ℕ) : ℝ :=
  Lagrange.nodalWeight (nodes d) t j * (signAt d j - f.eval (t j))

def baryScore (d k : ℕ) (t : ℕ → ℝ) (x : ℝ) : ℝ :=
  2 * (x - t k) * ∑ j ∈ (nodes d).filter (fun j => Odd (j + k)), Nearest.weight d t j / (x - t j)

variable {d k : ℕ} {t : ℕ → ℝ} {x : ℝ} {f : ℝ[X]}

lemma degree_grid {p : ℝ[X]} (hp : p.natDegree ≤ d) : p.degree < (nodes d).card := by
  rw [card_range]; apply degree_le_natDegree.trans_lt
  exact_mod_cast (show p.natDegree < d + 1 by omega)

lemma nodal_factor (hk : k ≤ d) :
    (Lagrange.nodal (nodes d) t).eval x = (x - t k) * (Qpoly d k t).eval x := by
  rw [Lagrange.eval_nodal, ← mul_prod_erase (nodes d) (fun i => x - t i)
    (mem_range.mpr (by omega : k < d + 1))]
  simp [Qpoly, nodes, eval_prod]

lemma q_ne (hx : ∀ j ∈ nodes d, j ≠ k → x ≠ t j) : (Qpoly d k t).eval x ≠ 0 := by
  simp only [Qpoly, eval_prod, eval_sub, eval_X, eval_C]
  exact prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (hx j (mem_erase.mp hj).2 (mem_erase.mp hj).1)

lemma score_decomposition (hadj : ∀ i < d, t i < t (i + 1)) (hk : k ≤ d)
    (hx : ∀ j ∈ nodes d, x ≠ t j) (hf : f.natDegree ≤ d) :
    score d k t x = residual d k t x f +
      (x - t k)*∑ j ∈ nodes d, deficit d t f j / (x - t j) := by
  have hi := injOn_of_adj hadj
  have hpol : DP d t - f =
      Lagrange.interpolate (nodes d) t (fun j => signAt d j - f.eval (t j)) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ hi (degree_grid ((natDegree_sub_le ..).trans
      (max_le (DP_natDegree_le hi) hf)))
    intro i him; rw [eval_sub, DP_eval_node hi (by simpa [nodes] using him)]
  have he := congrArg (fun p : ℝ[X] => p.eval x) hpol
  change (DP d t - f).eval x = _ at he
  rw [eval_sub, Lagrange.eval_interpolate_not_at_node _ hx, nodal_factor hk] at he
  have eqsum : (∑ j ∈ nodes d, Lagrange.nodalWeight (nodes d) t j * (x - t j)⁻¹ *
      (signAt d j - f.eval (t j))) = ∑ j ∈ nodes d, deficit d t f j / (x - t j) := by
    apply sum_congr rfl; intro j _; simp only [deficit, div_eq_mul_inv]; ring
  rw [eqsum] at he
  have hq := q_ne (k := k) (fun j hj _ => hx j hj)
  unfold score residual
  field_simp [hq]; linarith only [he]

lemma deficit_eq (hadj : ∀ i < d, t i < t (i + 1)) {j : ℕ} (hj : j ≤ d) :
    deficit d t f j = Nearest.weight d t j * (1 - signAt d j * f.eval (t j)) := by
  rw [deficit, Nearest.signed_weight hadj hj]
  rcases neg_one_pow_eq_or ℝ (d + j) with q|q <;> simp [signAt, q]
  ring

lemma weight_pos (hadj : ∀ i < d, t i < t (i + 1)) {j : ℕ} (hj : j ≤ d) :
    0 < Nearest.weight d t j :=
  abs_pos.mpr (Lagrange.nodalWeight_ne_zero (injOn_of_adj hadj) (mem_range.mpr (by omega)))

theorem score_eq_bary (hadj : ∀ i < d, t i < t (i + 1)) (hk : k ≤ d)
    (hx : ∀ j ∈ nodes d, x ≠ t j) : score d k t x = baryScore d k t x := by
  have h := score_decomposition (f := C (signAt d k)) hadj hk hx (by simp)
  simp only [residual, eval_C, sub_self, zero_div, zero_add] at h
  rw [h, baryScore, sum_filter, mul_assoc, mul_left_comm (2 : ℝ)]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [deficit_eq hadj (by simpa [nodes] using hj), eval_C]
  rcases Nat.even_or_odd (j + k) with ev|od
  · rw [if_neg (Nat.not_odd_iff_even.mpr ev)]
    have eq : signAt d k = signAt d j := sub_eq_zero.mp (osc_num_eq_zero (d := d) ev)
    rw [eq]; rcases neg_one_pow_eq_or ℝ (d + j) with q|q <;> simp [signAt, q]
  · rw [if_pos od]
    have eq : signAt d k = -signAt d j := by
      have H := osc_num_eq_of_odd (d := d) od; rw [pow_succ] at H; dsimp [signAt]; linarith
    rw [eq]; rcases neg_one_pow_eq_or ℝ (d + j) with q|q <;> simp [signAt, q] <;> ring

theorem exchange_poly (hadj : ∀ i < d, t i < t (i + 1)) (hk : k ≤ d)
    (hadj' : ∀ i < d, Function.update t k x i < Function.update t k x (i + 1))
    (hx : ∀ j ∈ nodes d, j ≠ k → x ≠ t j) :
    DP d (Function.update t k x) = DP d t - C (score d k t x) * Qpoly d k t := by
  symm
  apply Lagrange.eq_interpolate_of_eval_eq _ (injOn_of_adj hadj')
    (degree_grid ((natDegree_sub_le ..).trans (max_le (DP_natDegree_le (injOn_of_adj hadj))
      ((natDegree_C_mul_le ..).trans (Qpoly_natDegree_le hk)))))
  intro j hj
  have hjd : j ≤ d := by simpa [nodes] using hj
  by_cases h : j = k
  · subst j; simp only [Function.update_self, eval_sub, eval_mul, eval_C, score, residual]
    rw [div_mul_cancel₀ _ (q_ne hx)]; ring
  · simp only [Function.update_of_ne h, eval_sub, eval_mul, eval_C, Qpoly_eval_node h hjd,
      mul_zero, sub_zero, DP_eval_node (injOn_of_adj hadj) hjd]

/-- Updating the other scores needs a constant number of field operations per index. -/
theorem score_update (hadj : ∀ i < d, t i < t (i + 1)) {p : ℕ} (hp : p ≤ d) (hk : k ≤ d)
    (hkp : k ≠ p) {v : ℝ} (hadj' : ∀ i < d, Function.update t p v i < Function.update t p v (i + 1))
    (hv : ∀ j ∈ nodes d, j ≠ p → v ≠ t j) (hx : ∀ j ∈ nodes d, x ≠ t j) (hxv : x ≠ v) :
    score d k (Function.update t p v) x =
      ((x - t p) * score d k t x - (x - t k) * score d p t v) / (x - v) := by
  let t' := Function.update t p v
  have hx' (j : ℕ) (hj : j ∈ nodes d) : x ≠ t' j := by
    by_cases e : j = p
    · subst j; simpa [t'] using hxv
    · simpa [t', Function.update_of_ne e] using hx j hj
  have hq := q_ne (k := k) (fun j hj _ => hx j hj)
  have hq' := q_ne (k := k) (fun j hj _ => hx' j hj)
  have hp' : (Qpoly d p t').eval x = (Qpoly d p t).eval x := by
    simp only [Qpoly, eval_prod, eval_sub, eval_X, eval_C]
    apply prod_congr rfl; intro i hi; simp [t', Function.update_of_ne (mem_erase.mp hi).1]
  have cross : (x - t k) * (Qpoly d k t).eval x = (x - t p) * (Qpoly d p t).eval x :=
    (nodal_factor hk).symm.trans (nodal_factor hp)
  have cross' : (x - t k) * (Qpoly d k t').eval x = (x - v) * (Qpoly d p t).eval x := by
    have e := (nodal_factor (t := t') (x := x) hk).symm.trans (nodal_factor hp)
    rwa [hp', show t' p = v by simp [t'], show t' k = t k by simp [t', hkp]] at e
  have htk := sub_ne_zero.mpr (hx k (mem_range.mpr (by omega)))
  have htp := sub_ne_zero.mpr (hx p (mem_range.mpr (by omega)))
  have hxv' := sub_ne_zero.mpr hxv
  have hratio : (Qpoly d k t').eval x * (x - t p) = (Qpoly d k t).eval x * (x - v) := by
    apply mul_left_cancel₀ htk
    linear_combination (x - t p) * cross' - (x - v) * cross
  change residual d k t' x (DP d (Function.update t p v)) = _
  rw [exchange_poly hadj hp hadj' hv]
  unfold residual
  change _ = ((x - t p) * (((DP d t).eval x - signAt d k) / (Qpoly d k t).eval x) -
    (x - t k) * score d p t v) / (x - v)
  simp only [eval_sub, eval_mul, eval_C]
  field_simp [hq, hq', hxv']
  linear_combination - ((DP d t).eval x - signAt d k) * hratio +
    score d p t v * (Qpoly d k t).eval x * cross'

end
end ApproxDegOr.Forced
