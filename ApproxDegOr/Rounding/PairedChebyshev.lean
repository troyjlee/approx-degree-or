import ApproxDegOr.Rounding.PairedLevels
import ApproxDegOr.Univariate.Chebyshev

/-!
# Signed moments of the unperturbed Chebyshev extrema

For a Chebyshev basis polynomial, the alternating sum telescopes by the
trigonometric addition formulas. Linearity gives the identity for all
polynomials of degree less than the number of intervals.
-/

namespace ApproxDegOr.PairedMoments

open Finset Polynomial Real
noncomputable section

private lemma delta_cos (φ : ℝ) (k : ℕ) :
    (1 + cos φ) * delta (fun j ↦ cos (j * φ)) (fun j ↦ cos (j * φ)) k =
      -sin φ * sin (k * φ) := by
  induction k with
  | zero => simp [delta]
  | succ k ih =>
    rw [delta, mul_sub, ih]
    push_cast
    rw [show ((k : ℝ) + 1) * φ = k * φ + φ by ring, cos_add, sin_add]
    linear_combination cos (k * φ) * (sin_sq_add_cos_sq φ)

private lemma delta_finset_sum {ι : Type*} (I : Finset ι) (v : ι → ℕ → ℝ) (k : ℕ) :
    delta (fun j ↦ ∑ i ∈ I, v i j) (fun j ↦ ∑ i ∈ I, v i j) k =
      ∑ i ∈ I, delta (v i) (v i) k := by
  induction k with
  | zero => simp [delta]
  | succ k ih => simp only [delta, ih, sum_sub_distrib]

private lemma delta_mul (a : ℝ) (v : ℕ → ℝ) (k : ℕ) :
    delta (fun j ↦ a * v j) (fun j ↦ a * v j) k = a * delta v v k := by
  induction k with
  | zero => simp [delta]
  | succ k ih => simp only [delta, ih, mul_sub]

/-- The two original Chebyshev levels have identical signed sums through degree `d-1`. -/
theorem ideal_delta {d n : ℕ} (hd : 0 < d) (p : ℝ[X]) (hp : p.natDegree < d) :
    delta (p.eval ∘ sNode n d) (p.eval ∘ sNode n d) d = 0 := by
  let a : ℝ := ((n : ℝ) - 1) / 2
  let P := p.comp (C a * (1 - X))
  have hdeg : P.natDegree < d := by
    have hlin : (C a * (1 - X) : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_C_mul_le ..).trans ((natDegree_sub_le ..).trans (by simp))
    exact lt_of_le_of_lt (natDegree_comp_le.trans
      ((Nat.mul_le_mul_left _ hlin).trans_eq (Nat.mul_one _))) hp
  have hm : P ∈ degreeLT ℝ d := mem_degreeLT.mpr
    (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hdeg))
  rw [← Sequence.span_degreeLT (Chebyshev.chebyshevTsequence ℝ) (by simp),
    show Set.Iio d = range d by simp, Submodule.mem_span_image_finset_iff_exists_fun'] at hm
  obtain ⟨a', ha'⟩ := hm
  let v (i j : ℕ) := cos (j * (i * π / d))
  have he : p.eval ∘ sNode n d = fun j ↦ ∑ i ∈ range d, a' i * v i j := by
    funext j
    calc
      _ = P.eval (cos (j * π / d)) := by simp [P, sNode, a]
      _ = _ := by
        rw [← ha', eval_finsetSum]
        apply sum_congr rfl
        intro i _
        simp only [eval_smul, smul_eq_mul, Chebyshev.chebyshevTsequence, Chebyshev.T_real_cos, v]
        push_cast
        ring_nf
  rw [he, delta_finset_sum]
  apply sum_eq_zero
  intro i hi
  rw [delta_mul]
  apply mul_eq_zero_of_right
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hiR : (i : ℝ) < d := by exact_mod_cast mem_range.mp hi
  let φ := (i : ℝ) * π / d
  have hφ0 : 0 ≤ φ := by dsimp [φ]; positivity
  have hφπ : φ < π := (div_lt_iff₀ hdR).mpr (by nlinarith [Real.pi_pos])
  have hcos : -1 < cos φ := by
    rw [← cos_pi]
    exact strictAntiOn_cos ⟨hφ0, hφπ.le⟩ ⟨pi_pos.le, le_rfl⟩ hφπ
  have h := delta_cos φ d
  rw [show (d : ℝ) * φ = i * π by dsimp [φ]; field_simp, sin_nat_mul_pi, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by linarith)

/-- Signed power sums of the two perturbed levels agree when the changes
at the interior pairs have signed sum zero. -/
theorem power_sums_of_change {n m : ℕ} (l r : ℕ → ℝ)
    (h0 : r 0 = sNode n (m + 1) 0) (hend : l (m + 1) = sNode n (m + 1) (m + 1))
    (h : ∀ k, 0 < k → k < m + 1 →
      ∑ i : Fin m, (-1 : ℝ) ^ (m + i.val) * (l (i.val + 1) ^ k + r (i.val + 1) ^ k -
        2 * sNode n (m + 1) (i.val + 1) ^ k) = 0) :
    ∀ k, 0 < k → k < m + 1 →
      (∑ i, levelRoots l r (m + 1) true i ^ k) = ∑ i, levelRoots l r (m + 1) false i ^ k := by
  intro k hk hkd
  let s := sNode n (m + 1)
  have hbase := ideal_delta (n := n) (d := m + 1) (by omega) (X ^ k) (by simpa using hkd)
  simp only [eval_pow, eval_X, Function.comp_def] at hbase
  rw [delta_formula] at hbase
  apply sub_eq_zero.mp
  rw [sum_levelRoots l r (m + 1) (fun x ↦ x ^ k), delta_formula]
  simp only [Function.comp_apply, h0, hend]
  have he := h k hk hkd
  simp_rw [mul_sub] at he
  rw [sum_sub_distrib, sub_eq_zero] at he
  simp_rw [← two_mul] at hbase
  rw [he]
  exact hbase

end
end ApproxDegOr.PairedMoments
