import ApproxDegOr.Rounding.NearestTieWeights
import ApproxDegOr.Rounding.TieDirectionPolynomial
import ApproxDegOr.Rounding.CyclotomicNodes
import ApproxDegOr.Rounding.QuadraticReturns

/-! # Nondegeneracy of the quarter-node quadratic in every degree -/

namespace ApproxDegOr.Nearest
open Finset Real Polynomial Filter Topology
noncomputable section

lemma tie_direction_nonzero {d k : ℕ} (hd : 6 ≤ d) (eq : 3 * k = d) :
    let x := extremum d
    (∑ j : Fin (d + 1), tieWeight x d k j * (x (tiePower d * j) - x j) ^ 2) ≠ 0 := by
  let x := extremum d
  let y := cosNode d
  let v (j : ℕ) := x (tiePower d * j) - x j
  let scale := -(d : ℝ) ^ 2 * (-1 : ℝ) ^ d / 2
  let S := range (d + 1)
  let l (j : ℕ) := cardinalSlope S x k j 0 1
  have sc : scale ≠ 0 := by dsimp [scale]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by exact_mod_cast (show d ≠ 0 by omega)))) (pow_ne_zero _ (by norm_num))) (by norm_num)
  have kp : 0 < k := by omega
  have kd : k < d := by omega
  have xy (j : ℕ) : 1 - 2 * x j = y j := by dsimp [x, y, extremum, cosNode]; ring
  have yk : y k = 1 / 2 := by rw [←xy, show x k = 1 / 4 from quarter_node kp eq]; norm_num
  have vk : v k = 0 := by
    have cg := conjugate_cos (d := d) (by omega) k
    change y (tiePower d * k) = (-1 : ℝ) ^ k * (if Even d then y k else 2 * (y k) ^ 2 - 1) at cg
    rw [yk] at cg
    have same : y (tiePower d * k) = y k := by
      rw [yk]; by_cases he : Even d
      · have ke : Even k := by obtain ⟨m, hm⟩ := he; exact ⟨k / 2, by omega⟩
        simpa [he, ke.neg_one_pow] using cg
      · have ko : Odd k := by obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp he; exact ⟨k / 2, by omega⟩
        rw [if_neg he, ko.neg_one_pow] at cg; linarith only [cg]
    dsimp only [v]; linarith only [same, xy (tiePower d * k), xy k]
  obtain ⟨V, deg, plus, minus, nonzero, values⟩ := tie_direction_polynomial hd eq
  let W := V.comp (1 - C 2 * X)
  have weval (j : ℕ) : W.eval (x j) = V.eval (y j) := by simp only [W, eval_comp, eval_sub, eval_one, eval_mul, eval_C, eval_X, xy]
  have wk : W.eval (x k) = 0 := by
    have val := values k kp kd
    change (1 - (y k) ^ 2) * V.eval (y k) = 4 * (-1 : ℝ) ^ k * (v k) ^ 2 at val
    rw [vk, yk] at val; rw [weval, yk]; linarith only [val]
  have wd : W.derivative.eval (x k) = -2 * V.derivative.eval (1 / 2) := by
    simp only [W, derivative_comp, derivative_sub, derivative_one, derivative_mul, derivative_C, zero_mul,
      derivative_X, mul_one, zero_add, zero_sub, eval_mul, eval_comp, eval_sub, eval_one, eval_C, eval_X,
      eval_neg, xy, yk]
  have wdeg : W.degree < S.card := by
    apply lt_of_le_of_lt degree_le_natDegree
    have aff : (1 - C 2 * X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
    have b := (natDegree_comp_le (p := V) (q := 1 - C 2 * X)).trans (Nat.mul_le_mul deg aff)
    rw [card_range]; exact_mod_cast (show W.natDegree < d + 1 by dsimp only [W]; rw [Nat.mul_one] at b; omega)
  have diff := differentiated_interpolation (injOn_of_adj (extremum_adj (by omega : 0 < d)))
    (mem_range.mpr (by omega : k < d + 1)) W wdeg
  change W.derivative.eval (x k) = ∑ j ∈ S.erase k, (W.eval (x j) - W.eval (x k)) * l j at diff
  rw [wk] at diff; simp only [sub_zero] at diff
  let term (j : ℕ) := tieWeight x d k j * (v j) ^ 2
  have coefficient (j : ℕ) (hj : j ∈ S.erase k) : term j = scale * (W.eval (x j) * l j) := by
    obtain ⟨ne, mem⟩ := mem_erase.mp hj
    have jd : j ≤ d := by have := mem_range.mp mem; omega
    rw [weval]
    by_cases z : j = 0
    · subst j; simp [term, tieWeight, y, cosNode, plus]
    by_cases z' : j = d
    · subst j
      have atd : y d = -1 := by dsimp [y, cosNode]; rw [show (d : ℝ) * π / d = π by field_simp, cos_pi]
      simp [term, tieWeight, atd, minus]
    have lo : 0 < j := by omega
    have high : j < d := by omega
    let a := (taylor (x j) (Tch 2 d)).coeff 2
    have cur := curvature lo high
    change 2 * x j * (1 - x j) * a = -(d : ℝ) ^ 2 * levelSign d j at cur
    rw [levelSign, pow_add] at cur
    have den : 1 - (y j) ^ 2 = 4 * x j * (1 - x j) := by rw [←xy]; ring
    obtain ⟨u, w⟩ := extremum_interior lo high
    have pos : 0 < 1 - (y j) ^ 2 := by rw [den]; exact mul_pos (mul_pos (by norm_num) u) (sub_pos.mpr w)
    have val := values j lo high
    change (1 - (y j) ^ 2) * V.eval (y j) = 4 * (-1 : ℝ) ^ j * (v j) ^ 2 at val
    have coef : a * (v j) ^ 2 = scale * V.eval (y j) := by
      apply mul_left_cancel₀ pos.ne'
      have id : (1 - (y j) ^ 2) * a = -2 * (d : ℝ) ^ 2 * ((-1 : ℝ) ^ d * (-1 : ℝ) ^ j) := by rw [den]; linear_combination 2 * cur
      dsimp only [scale]; linear_combination (v j) ^ 2 * id + ((d : ℝ) ^ 2 * (-1 : ℝ) ^ d / 2) * val
    dsimp only [term]; rw [tieWeight_interior lo high ne]
    change a * l j * (v j) ^ 2 = scale * (V.eval (y j) * l j)
    linear_combination l j * coef
  change (∑ j : Fin (d + 1), term j.val) ≠ 0
  rw [Fin.sum_univ_eq_sum_range term (d + 1), ←sum_erase_add (s := S) (f := term)
    (mem_range.mpr (show k < d + 1 by omega))]
  have tk : term k = 0 := by simp [term, vk]
  rw [tk, add_zero, sum_congr rfl coefficient, ←mul_sum, ←diff, wd]
  exact mul_ne_zero sc (mul_ne_zero (by norm_num) nonzero)

/-- Upward certificates on the double-tie progression have density zero.
This part needs only simultaneous approximation and finite counting. -/
theorem quarter_certificates_density_zero {d k : ℕ} (hd : 6 ≤ d) (eq : 3 * k = d) :
    Tendsto (fun X : ℕ => (countThrough (fun N => N % 4 = 2 ∧ ¬GridFails N d (upward N d)) X : ℝ) /
      ((X : ℝ) + 1)) atTop (𝓝 0) := by
  let x := extremum d
  let c := tieWeight x d k
  obtain ⟨K, σ, a, ha, hσ⟩ := cyclotomic_nodes (by omega : 0 < d) (tiePower_coprime (by omega : 2 ≤ d))
  let b := tieWeight a d k
  have hb (j : ℕ) : K.val (b j) = (c j : ℂ) := by
    rw [show K.val (b j) = tieWeight (fun i => K.val (a i)) d k j from tieWeight_map K.val.toRingHom a d k j]
    have h : (fun i => K.val (a i)) = (fun i => (x i : ℂ)) := funext ha
    rw [h]; exact (tieWeight_map Complex.ofRealHom x d k j).symm
  have dir : (∑ j : Fin (d + 1), b j * (σ (a j) - a j) ^ 2) ≠ 0 := by
    intro zero
    have E := congrArg K.val zero
    simp only [map_sum, map_mul, map_pow, map_sub, map_zero, hb, show ∀ j, K.val (σ (a j)) = (x (tiePower d * j) : ℂ) from hσ,
      show ∀ j, K.val (a j) = (x j : ℂ) from ha] at E
    apply tie_direction_nonzero hd eq
    exact_mod_cast E
  apply quadratic_density_zero (fun j : Fin (d + 1) => x j) (fun j => c j) (tieConstant d k)
  · exact conjugate_returns K.val.toRingHom σ _ _ (fun j => a j) (fun j => b j)
      (fun j => ha j) (fun j => hb j) dir
  · exact fun η hη => quarter_certificate_quadratic (by omega) eq hη

end
end ApproxDegOr.Nearest
