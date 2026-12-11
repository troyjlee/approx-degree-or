import ApproxDegOr.Rounding.CardinalMoments
import ApproxDegOr.Rounding.CardinalIntegrals

/-! # Cardinal products near an interior node -/

namespace ApproxDegOr.PairedMoments
open Finset Polynomial Real Set
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Distance-coordinate product for the cardinal at its own node. -/
theorem basis_diagonal (s : ι → ℝ) (hs : Function.Injective s) (j : ι) (t : ℝ) :
    (Lagrange.basis Finset.univ s j).eval (s j + t) =
      ∏ i ∈ Finset.univ.erase j, (1 + t * (s j - s i)⁻¹) := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C,
    eval_sub, eval_X]
  apply prod_congr rfl
  intro i hi
  have hn := sub_ne_zero.mpr (hs.ne (mem_erase.mp hi).1.symm)
  field_simp [hn]; ring

/-- The signed derivative ratio determines the linear term of a different cardinal.
The product has positive factors throughout a window narrower than every gap. -/
theorem basis_cross (s : ι → ℝ) (hs : Function.Injective s) {j k : ι} (hjk : j ≠ k) (t : ℝ) :
    let Q := Lagrange.nodal Finset.univ s
    (Lagrange.basis Finset.univ s k).eval (s j + t) =
      Q.derivative.eval (s j) / Q.derivative.eval (s k) * (t / (s j - s k)) *
      ∏ i ∈ (Finset.univ.erase j).erase k, (1 + t * (s j - s i)⁻¹) := by
  dsimp only
  simp only [Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ _), Lagrange.eval_nodal,
    Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub, eval_X,
    prod_mul_distrib, prod_inv_distrib]
  let T := (Finset.univ.erase j).erase k
  have hkj : k ∈ (Finset.univ.erase j : Finset ι) := mem_erase.mpr ⟨hjk.symm, mem_univ k⟩
  have hjk' : j ∈ (Finset.univ.erase k : Finset ι) := mem_erase.mpr ⟨hjk, mem_univ j⟩
  have hp : (∏ i ∈ (Finset.univ.erase k), (s j + t - s i)) =
      t * ∏ i ∈ T, (s j + t - s i) := by
    rw [← mul_prod_erase _ _ hjk', Finset.erase_right_comm]
    simp [T]
  have hd : (∏ i ∈ (Finset.univ.erase j), (s j - s i)) =
      (s j - s k) * ∏ i ∈ T, (s j - s i) := (mul_prod_erase _ _ hkj).symm
  have hshift : (∏ i ∈ T, (s j - s i)) * (∏ i ∈ T, (1 + t * (s j - s i)⁻¹)) =
      ∏ i ∈ T, (s j + t - s i) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have hji := (mem_erase.mp (mem_erase.mp hi).2).1
    field_simp [sub_ne_zero.mpr (hs.ne hji.symm)]; ring
  rw [hp, hd]
  have hgap := sub_ne_zero.mpr (hs.ne hjk)
  calc
    _ = (∏ i ∈ Finset.univ.erase k, (s k - s i))⁻¹ * t *
        ((∏ i ∈ T, (s j - s i)) * (∏ i ∈ T, (1 + t * (s j - s i)⁻¹))) := by rw [hshift]; ring
    _ = _ := by field_simp [hgap]; ring

private lemma exp_secant {U R x : ℝ} (hU : 0 ≤ U) (hR : 0 < R) (hx : 0 ≤ x) (hxR : x ≤ R)
    (hUR : R * U ≤ 1) :
    exp (U * x) ≤ 1 + ((expUpper (R * U) - 1) / R) * x := by
  have ht : 0 ≤ x / R := div_nonneg hx hR.le
  have ht' : x / R ≤ 1 := (div_le_one hR).mpr hxR
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (R * U))
    (sub_nonneg.mpr ht') ht (by ring : (1 - x / R) + x / R = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
  rw [show x / R * (R * U) = U * x by field_simp] at h
  have h' := mul_le_mul_of_nonneg_left (exp_le_expUpper (mul_nonneg hR.le hU) hUR) ht
  calc
    _ ≤ 1 - x / R + x / R * expUpper (R * U) := by linarith only [h, h']
    _ = _ := by ring

/-- Pointwise bound used for the diagonal integral on both faces. -/
theorem diagonal_enclosure (s : ι → ℝ) (hs : Function.Injective s) (j : ι) {U S g R t : ℝ}
    (hU : |reciprocalSum s j| ≤ U) (hS : reciprocalSquares s j ≤ S)
    (hg : 0 < g) (hR : 0 < R) (hRg : R < g) (hUR : R * U ≤ 1)
    (hgap : ∀ i, i ≠ j → g ≤ |s j - s i|) (ht : |t| ≤ R) :
    |(Lagrange.basis Finset.univ s j).eval (s j + t) - 1| ≤
      ((expUpper (R * U) - 1) / R) * |t| + S * t ^ 2 / (2 * (1 - R / g)) := by
  let I := Finset.univ.erase j
  let u (i : ι) := (s j - s i)⁻¹
  have hRg' : R / g < 1 := (div_lt_one hg).mpr hRg
  have hcoef (i : ι) (hi : i ∈ I) : |t * u i| ≤ R / g := by
    have hgi := hgap i (mem_erase.mp hi).1
    change |t * (s j - s i)⁻¹| ≤ R / g
    rw [← div_eq_mul_inv, abs_div]
    exact div_le_div₀ hR.le ht hg hgi
  have h := product_enclosure I (fun i ↦ t * u i) hRg' hcoef
  have hlin : (∑ i ∈ I, t * u i) = t * reciprocalSum s j := (mul_sum ..).symm
  have hquad : (∑ i ∈ I, (t * u i) ^ 2) = t ^ 2 * reciprocalSquares s j := by
    simp only [mul_pow, ← mul_sum]; rfl
  rw [hlin, hquad] at h
  rw [basis_diagonal s hs j]
  change |(∏ i ∈ I, (1 + t * u i)) - 1| ≤ _
  have hM := (abs_mul t (reciprocalSum s j)).le.trans (mul_le_mul_of_nonneg_left hU (abs_nonneg t))
  have hS0 : 0 ≤ reciprocalSquares s j := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hden : 0 < 2 * (1 - R / g) := by linarith
  have hpen : 0 ≤ S * t ^ 2 / (2 * (1 - R / g)) :=
    div_nonneg (mul_nonneg (hS0.trans hS) (sq_nonneg _)) hden.le
  have hU0 := (abs_nonneg _).trans hU
  have hC : U ≤ (expUpper (R * U) - 1) / R := by
    rw [le_div_iff₀ hR]
    linarith [add_one_le_exp (R * U), exp_le_expUpper (mul_nonneg hR.le hU0) hUR,
      mul_comm R U]
  have hlo := (add_one_le_exp _).trans h.1
  have hhi := (h.2.trans (exp_le_exp.mpr ((le_abs_self _).trans hM))).trans
    (show exp (|t| * U) ≤ 1 + ((expUpper (R * U) - 1) / R) * |t| by
      rw [mul_comm (|t|) U]; exact exp_secant hU0 hR (abs_nonneg _) ht hUR)
  have he := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS (sq_nonneg t)) hden.le
  rw [abs_le] at hM ⊢
  rw [mul_comm (t ^ 2) S] at he
  constructor <;> linarith only [hM.1, hlo, hhi, he, hpen,
    mul_le_mul_of_nonneg_right hC (abs_nonneg t)]

end
end ApproxDegOr.PairedMoments
