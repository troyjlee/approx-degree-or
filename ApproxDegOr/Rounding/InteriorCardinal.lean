import ApproxDegOr.Rounding.CardinalBound
import ApproxDegOr.Rounding.Wconstancy

set_option linter.style.header false

/-!
# The interior cardinal bound `|L_i(w)| ≤ 2.60/(N|ξ_i-ξ_k|)`
(`prop:sharpthreshold` (iv), certificate side)

Assembly of the interior Lagrange-value estimate from its pieces:

* per-factor bounds: `|w-t_j| ≤ N|ξ_k-ξ_j|+3 ≤ N|ξ_k-ξ_j|·e^{3/(N|ξ_k-ξ_j|)}`
  and `1/|t_i-t_j| ≤ e^{(2/ρ)/(N|ξ_i-ξ_j|)}/(N|ξ_i-ξ_j|)` with
  `ρ = 5537/6561` (both via `1+x ≤ e^x`);
* the head factor `|w-t_k|/|t_i-t_k| ≤ 1/(ρ N|ξ_i-ξ_k|)` (`node_gap_ge`);
* the collapsed ratio `∏_{j≠i,k} |ξ_k-ξ_j|/|ξ_i-ξ_j| = M_ik = 1`
  (`M_prod_eq`, Wconstancy.lean);
* exponent sums bounded by the sharpened `T ≤ (5/6)d²` (`abs_spacing_sum_le`),
  giving total exponent `≤ (3+2/ρ)(5/6)(128/729) = 9514560/12109419 ≤ 0.78572`;
* the numeric closer `exp_le_260`, whence
  `(1/ρ)·e^{...} ≤ (6561/5537)·(71981/32805) = 13/5` exactly.
-/

namespace ApproxDegOr

open Real Finset Polynomial

/-- Rounded-node gap **upper** bound: `|t_k - t_j| ≤ N|ξ_k - ξ_j| + 2`. -/
lemma node_gap_le {N tk tj xk xj : ℝ} (hN : 0 ≤ N)
    (hk : |tk - N * xk| ≤ 1) (hj : |tj - N * xj| ≤ 1) :
    |tk - tj| ≤ N * |xk - xj| + 2 := by
  have habs : |N * xk - N * xj| = N * |xk - xj| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hN]
  calc |tk - tj| = |(tk - N * xk) + ((N * xk - N * xj) + (N * xj - tj))| := by congr 1; ring
    _ ≤ |tk - N * xk| + |(N * xk - N * xj) + (N * xj - tj)| := abs_add_le _ _
    _ ≤ |tk - N * xk| + (|N * xk - N * xj| + |N * xj - tj|) := by
        have := abs_add_le (N * xk - N * xj) (N * xj - tj)
        linarith
    _ = |N * xk - N * xj| + (|tk - N * xk| + |tj - N * xj|) := by
        rw [abs_sub_comm (N * xj) tj]; ring
    _ ≤ N * |xk - xj| + 2 := by rw [habs]; linarith [hk, hj]

/-- Rounded-node gap **lower** bound, raw form: `|t_k - t_j| ≥ N|ξ_k - ξ_j| - 2`. -/
lemma node_gap_ge' {N tk tj xk xj : ℝ} (hN : 0 ≤ N)
    (hk : |tk - N * xk| ≤ 1) (hj : |tj - N * xj| ≤ 1) :
    N * |xk - xj| - 2 ≤ |tk - tj| := by
  have habs : |N * xk - N * xj| = N * |xk - xj| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hN]
  have htri : N * |xk - xj| ≤ |tk - tj| + (|tk - N * xk| + |tj - N * xj|) := by
    rw [← habs]
    calc |N * xk - N * xj|
        = |(N * xk - tk) + ((tk - tj) + (tj - N * xj))| := by congr 1; ring
      _ ≤ |N * xk - tk| + |(tk - tj) + (tj - N * xj)| := abs_add_le _ _
      _ ≤ |N * xk - tk| + (|tk - tj| + |tj - N * xj|) := by
          have := abs_add_le (tk - tj) (tj - N * xj)
          linarith
      _ = |tk - tj| + (|tk - N * xk| + |tj - N * xj|) := by
          rw [abs_sub_comm (N * xk) tk]; ring
  linarith [hk, hj]

/-- Positivity extraction: `N·x ≥ 6561/512` and `N > 0` force `x > 0`. -/
lemma pos_of_gap {N x : ℝ} (hN : 0 < N) (hgap : 6561 / 512 ≤ N * x) : 0 < x := by
  rcases lt_or_ge 0 x with h | h
  · exact h
  · exfalso
    have h2 : N * x ≤ N * 0 := mul_le_mul_of_nonneg_left h hN.le
    rw [mul_zero] at h2
    linarith

/-- **Abstract interior-cardinal assembly.**  For distinct nodes `t` within `1`
of the targets `N ξ_j`, sharp gaps and sums at both `i` and `k`, the collapsed
ratio `M_ik = 1` (hypothesis `hM`), and `|w - t_k| ≤ 1`:
`|L_i(w)| ≤ (13/5)/(N|ξ_i-ξ_k|)`. -/
theorem abs_basis_interior_le {ι : Type*} [DecidableEq ι] {s : Finset ι} {t ξ : ι → ℝ}
    {i k : ι} {N d : ℝ} (w : ℝ) (hN : 0 < N) (hNreg : 729 / 128 * d ^ 2 ≤ N)
    (hi : i ∈ s) (hk : k ∈ s) (hik : i ≠ k)
    (hclose : ∀ j ∈ s, |t j - N * ξ j| ≤ 1)
    (hgapi : ∀ j ∈ s.erase i, 6561 / 512 ≤ N * |ξ i - ξ j|)
    (hgapk : ∀ j ∈ s.erase k, 6561 / 512 ≤ N * |ξ k - ξ j|)
    (hsumi : ∑ j ∈ s.erase i, 1 / |ξ i - ξ j| ≤ 5 / 6 * d ^ 2)
    (hsumk : ∑ j ∈ s.erase k, 1 / |ξ k - ξ j| ≤ 5 / 6 * d ^ 2)
    (hM : ∏ j ∈ (s.erase i).erase k, |ξ k - ξ j| = ∏ j ∈ (s.erase i).erase k, |ξ i - ξ j|)
    (hw : |w - t k| ≤ 1) :
    |(Lagrange.basis s t i).eval w| ≤ 13 / 5 / (N * |ξ i - ξ k|) := by
  have hksi : k ∈ s.erase i := Finset.mem_erase.mpr ⟨fun h => hik h.symm, hk⟩
  have hgik : 6561 / 512 ≤ N * |ξ i - ξ k| := hgapi k hksi
  have hξik : 0 < |ξ i - ξ k| := pos_of_gap hN hgik
  -- the evaluation as a product of factors
  have heval : (Lagrange.basis s t i).eval w = ∏ j ∈ s.erase i, (w - t j) / (t i - t j) := by
    rw [show Lagrange.basis s t i = ∏ j ∈ s.erase i, Lagrange.basisDivisor (t i) (t j) from rfl,
        eval_prod]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
    ring
  rw [heval, abs_prod, ← Finset.mul_prod_erase _ _ hksi]
  -- head factor: `|w-t_k|/|t_i-t_k| ≤ 1/(ρ N |ξ_i-ξ_k|)`
  have hden_pos : 0 < 5537 / 6561 * (N * |ξ i - ξ k|) :=
    mul_pos (by norm_num) (mul_pos hN hξik)
  have hden : 5537 / 6561 * (N * |ξ i - ξ k|) ≤ |t i - t k| :=
    node_gap_ge hN.le (hclose i hi) (hclose k hk) hgik
  have hhead : |(w - t k) / (t i - t k)| ≤ 1 / (5537 / 6561 * (N * |ξ i - ξ k|)) := by
    rw [abs_div, div_le_div_iff₀ (lt_of_lt_of_le hden_pos hden) hden_pos]
    calc |w - t k| * (5537 / 6561 * (N * |ξ i - ξ k|))
        ≤ 1 * |t i - t k| := mul_le_mul hw hden hden_pos.le (by norm_num)
      _ = 1 * |t i - t k| := rfl
  -- per-factor tail bound
  have htail : ∀ j ∈ (s.erase i).erase k,
      |(w - t j) / (t i - t j)| ≤ |ξ k - ξ j| / |ξ i - ξ j|
        * Real.exp (3 / (N * |ξ k - ξ j|) + 13122 / 5537 / (N * |ξ i - ξ j|)) := by
    intro j hj
    have hjsi : j ∈ s.erase i := Finset.mem_of_mem_erase hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    have hjmem : j ∈ s := Finset.mem_of_mem_erase hjsi
    have hgk : 6561 / 512 ≤ N * |ξ k - ξ j| := hgapk j (Finset.mem_erase.mpr ⟨hjk, hjmem⟩)
    have hgi : 6561 / 512 ≤ N * |ξ i - ξ j| := hgapi j hjsi
    have hξkj : 0 < |ξ k - ξ j| := pos_of_gap hN hgk
    have hξij : 0 < |ξ i - ξ j| := pos_of_gap hN hgi
    have hNgk : 0 < N * |ξ k - ξ j| := mul_pos hN hξkj
    have hNgi : 0 < N * |ξ i - ξ j| := mul_pos hN hξij
    -- numerator: `|w-t_j| ≤ N g_k + 3 ≤ N g_k e^{3/(N g_k)}`
    have hwj : |w - t j| ≤ N * |ξ k - ξ j| + 3 := by
      have h1 : |t k - t j| ≤ N * |ξ k - ξ j| + 2 :=
        node_gap_le hN.le (hclose k hk) (hclose j hjmem)
      calc |w - t j| = |(w - t k) + (t k - t j)| := by congr 1; ring
        _ ≤ |w - t k| + |t k - t j| := abs_add_le _ _
        _ ≤ N * |ξ k - ξ j| + 3 := by linarith [hw, h1]
    have hnum : |w - t j| ≤ N * |ξ k - ξ j| * Real.exp (3 / (N * |ξ k - ξ j|)) := by
      have hone : 1 + 3 / (N * |ξ k - ξ j|) ≤ Real.exp (3 / (N * |ξ k - ξ j|)) := by
        linarith [Real.add_one_le_exp (3 / (N * |ξ k - ξ j|))]
      calc |w - t j| ≤ N * |ξ k - ξ j| + 3 := hwj
        _ = (1 + 3 / (N * |ξ k - ξ j|)) * (N * |ξ k - ξ j|) := by field_simp
        _ ≤ Real.exp (3 / (N * |ξ k - ξ j|)) * (N * |ξ k - ξ j|) :=
            mul_le_mul_of_nonneg_right hone hNgk.le
        _ = N * |ξ k - ξ j| * Real.exp (3 / (N * |ξ k - ξ j|)) := by ring
    -- denominator: `1/|t_i-t_j| ≤ e^{(2/ρ)/(N g_i)}/(N g_i)`
    have hNgi2 : 0 < N * |ξ i - ξ j| - 2 := by nlinarith [hgi]
    have htij : N * |ξ i - ξ j| - 2 ≤ |t i - t j| :=
      node_gap_ge' hN.le (hclose i hi) (hclose j hjmem)
    have htij_pos : 0 < |t i - t j| := lt_of_lt_of_le hNgi2 htij
    have hinv : 1 / |t i - t j|
        ≤ Real.exp (13122 / 5537 / (N * |ξ i - ξ j|)) / (N * |ξ i - ξ j|) := by
      have hcmp : 2 / (N * |ξ i - ξ j| - 2) ≤ 13122 / 5537 / (N * |ξ i - ξ j|) := by
        rw [div_le_div_iff₀ hNgi2 hNgi]
        nlinarith [hgi]
      have hone : 1 + 2 / (N * |ξ i - ξ j| - 2)
          ≤ Real.exp (13122 / 5537 / (N * |ξ i - ξ j|)) := by
        linarith [Real.add_one_le_exp (13122 / 5537 / (N * |ξ i - ξ j|))]
      rw [div_le_div_iff₀ htij_pos hNgi]
      calc 1 * (N * |ξ i - ξ j|)
          = (1 + 2 / (N * |ξ i - ξ j| - 2)) * (N * |ξ i - ξ j| - 2) := by
            field_simp
            ring
        _ ≤ Real.exp (13122 / 5537 / (N * |ξ i - ξ j|)) * (N * |ξ i - ξ j| - 2) :=
            mul_le_mul_of_nonneg_right hone hNgi2.le
        _ ≤ Real.exp (13122 / 5537 / (N * |ξ i - ξ j|)) * |t i - t j| :=
            mul_le_mul_of_nonneg_left htij (Real.exp_nonneg _)
    -- combine
    rw [abs_div]
    calc |w - t j| / |t i - t j| = |w - t j| * (1 / |t i - t j|) := by ring
      _ ≤ (N * |ξ k - ξ j| * Real.exp (3 / (N * |ξ k - ξ j|)))
            * (Real.exp (13122 / 5537 / (N * |ξ i - ξ j|)) / (N * |ξ i - ξ j|)) :=
          mul_le_mul hnum hinv (by positivity) (by positivity)
      _ = |ξ k - ξ j| / |ξ i - ξ j|
            * Real.exp (3 / (N * |ξ k - ξ j|) + 13122 / 5537 / (N * |ξ i - ξ j|)) := by
          rw [Real.exp_add]
          field_simp
  -- tail product ≤ exp of the exponent sum (ratio collapses to 1 via `hM`)
  have hprod_ne : ∏ j ∈ (s.erase i).erase k, |ξ i - ξ j| ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact (pos_of_gap hN (hgapi j (Finset.mem_of_mem_erase hj))).ne'
  have htailprod : ∏ j ∈ (s.erase i).erase k, |(w - t j) / (t i - t j)|
      ≤ Real.exp (∑ j ∈ (s.erase i).erase k,
          (3 / (N * |ξ k - ξ j|) + 13122 / 5537 / (N * |ξ i - ξ j|))) := by
    calc ∏ j ∈ (s.erase i).erase k, |(w - t j) / (t i - t j)|
        ≤ ∏ j ∈ (s.erase i).erase k, (|ξ k - ξ j| / |ξ i - ξ j|
            * Real.exp (3 / (N * |ξ k - ξ j|) + 13122 / 5537 / (N * |ξ i - ξ j|))) :=
          Finset.prod_le_prod (fun j _ => abs_nonneg _) htail
      _ = (∏ j ∈ (s.erase i).erase k, |ξ k - ξ j| / |ξ i - ξ j|)
            * ∏ j ∈ (s.erase i).erase k,
              Real.exp (3 / (N * |ξ k - ξ j|) + 13122 / 5537 / (N * |ξ i - ξ j|)) :=
          Finset.prod_mul_distrib
      _ = 1 * Real.exp (∑ j ∈ (s.erase i).erase k,
            (3 / (N * |ξ k - ξ j|) + 13122 / 5537 / (N * |ξ i - ξ j|))) := by
          rw [← Real.exp_sum, Finset.prod_div_distrib, hM, div_self hprod_ne]
      _ = Real.exp (∑ j ∈ (s.erase i).erase k,
            (3 / (N * |ξ k - ξ j|) + 13122 / 5537 / (N * |ξ i - ξ j|))) := one_mul _
  -- exponent sum bounds
  have hterm_nonneg : ∀ j ∈ (s.erase i).erase k,
      0 ≤ 3 / (N * |ξ k - ξ j|) + 13122 / 5537 / (N * |ξ i - ξ j|) := by
    intro j hj
    have h1 : (0:ℝ) ≤ N * |ξ k - ξ j| := mul_nonneg hN.le (abs_nonneg _)
    have h2 : (0:ℝ) ≤ N * |ξ i - ξ j| := mul_nonneg hN.le (abs_nonneg _)
    have := div_nonneg (by norm_num : (0:ℝ) ≤ 3) h1
    have := div_nonneg (by norm_num : (0:ℝ) ≤ 13122 / 5537) h2
    linarith
  have hsub_k : (s.erase i).erase k ⊆ s.erase k := by
    intro x hx
    simp only [Finset.mem_erase] at hx ⊢
    exact ⟨hx.1, hx.2.2⟩
  have hsum1 : ∑ j ∈ (s.erase i).erase k, 3 / (N * |ξ k - ξ j|)
      ≤ 3 / N * (5 / 6 * d ^ 2) := by
    have he : ∑ j ∈ (s.erase i).erase k, 3 / (N * |ξ k - ξ j|)
        = 3 / N * ∑ j ∈ (s.erase i).erase k, 1 / |ξ k - ξ j| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [div_mul_div_comm, mul_one]
    rw [he]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hsumk) (by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_k fun j _ _ => by positivity
  have hsum2 : ∑ j ∈ (s.erase i).erase k, 13122 / 5537 / (N * |ξ i - ξ j|)
      ≤ 13122 / 5537 / N * (5 / 6 * d ^ 2) := by
    have he : ∑ j ∈ (s.erase i).erase k, 13122 / 5537 / (N * |ξ i - ξ j|)
        = 13122 / 5537 / N * ∑ j ∈ (s.erase i).erase k, 1 / |ξ i - ξ j| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [div_mul_div_comm, mul_one]
    rw [he]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hsumi) (by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun j _ _ => by positivity
  have hexp0 : 0 ≤ ∑ j ∈ (s.erase i).erase k,
      (3 / (N * |ξ k - ξ j|) + 13122 / 5537 / (N * |ξ i - ξ j|)) :=
    Finset.sum_nonneg hterm_nonneg
  have hexp : ∑ j ∈ (s.erase i).erase k,
      (3 / (N * |ξ k - ξ j|) + 13122 / 5537 / (N * |ξ i - ξ j|)) ≤ 78572 / 100000 := by
    rw [Finset.sum_add_distrib]
    have hcomb : 3 / N * (5 / 6 * d ^ 2) + 13122 / 5537 / N * (5 / 6 * d ^ 2)
        ≤ 78572 / 100000 := by
      rw [show 3 / N * (5 / 6 * d ^ 2) + 13122 / 5537 / N * (5 / 6 * d ^ 2)
          = 148665 / 33222 * d ^ 2 / N from by field_simp; ring,
        div_le_iff₀ hN]
      nlinarith [hNreg, sq_nonneg d]
    linarith [hsum1, hsum2]
  -- final assembly: `(1/ρ)·e^{0.78572} ≤ (6561/5537)·(71981/32805) = 13/5`
  have hheadR : (0:ℝ) ≤ 1 / (5537 / 6561 * (N * |ξ i - ξ k|)) := by positivity
  calc |(w - t k) / (t i - t k)| * ∏ j ∈ (s.erase i).erase k, |(w - t j) / (t i - t j)|
      ≤ 1 / (5537 / 6561 * (N * |ξ i - ξ k|))
          * Real.exp (∑ j ∈ (s.erase i).erase k,
            (3 / (N * |ξ k - ξ j|) + 13122 / 5537 / (N * |ξ i - ξ j|))) :=
        mul_le_mul hhead htailprod (Finset.prod_nonneg fun j _ => abs_nonneg _) hheadR
    _ ≤ 1 / (5537 / 6561 * (N * |ξ i - ξ k|)) * (71981 / 32805) :=
        mul_le_mul_of_nonneg_left (exp_le_260 hexp0 hexp) hheadR
    _ = 13 / 5 / (N * |ξ i - ξ k|) := by
        rw [show (13:ℝ) / 5 / (N * |ξ i - ξ k|)
            = 1 / (5537 / 6561 * (N * |ξ i - ξ k|)) * (71981 / 32805) from by
          field_simp
          ring]

/-- **The concrete interior cardinal bound** on the Chebyshev grid
(`prop:sharpthreshold` (iv), certificate side): `d ≥ 4`, interior `i ≠ k`,
`N ≥ (729/128)d²`, nodes within `1` of the targets `N ξ_j`, `|w - t_k| ≤ 1`
⟹ `|L_i(w)| ≤ (13/5)/(N|ξ_i-ξ_k|)`. -/
theorem interior_cardinal_bound_sharp {d i k : ℕ} {N w : ℝ} {t : ℕ → ℝ}
    (hd : 4 ≤ d) (hi0 : 0 < i) (hid : i < d) (hk0 : 0 < k) (hkd : k < d) (hik : i ≠ k)
    (hN : 729 / 128 * (d : ℝ) ^ 2 ≤ N)
    (hclose : ∀ j ∈ Finset.range (d + 1), |t j - N * Real.sin (j * Real.pi / (2 * d)) ^ 2| ≤ 1)
    (hw : |w - t k| ≤ 1) :
    |(Lagrange.basis (Finset.range (d + 1)) t i).eval w|
      ≤ 13 / 5 / (N * |Real.sin (i * Real.pi / (2 * d)) ^ 2
          - Real.sin (k * Real.pi / (2 * d)) ^ 2|) := by
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by nlinarith [sq_nonneg ((d : ℝ) - 4)]) hN
  have hgap : ∀ m : ℕ, 0 < m → m < d → ∀ j ∈ (Finset.range (d + 1)).erase m,
      6561 / 512 ≤ N * |Real.sin (m * Real.pi / (2 * d)) ^ 2
        - Real.sin (j * Real.pi / (2 * d)) ^ 2| := by
    intro m hm0 hmd j hj
    have hj' : j ≤ d ∧ j ≠ m := by
      simp only [Finset.mem_erase, Finset.mem_range] at hj
      omega
    calc (6561 / 512 : ℝ) ≤ N * Real.sin (Real.pi / (2 * d)) ^ 2 := min_gap_sharp hd hN
      _ ≤ N * |Real.sin (m * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2| :=
          mul_le_mul_of_nonneg_left
            (grid_gap_abs (by omega) hj'.1 (by omega) hj'.2) hN0.le
  refine abs_basis_interior_le (ξ := fun j : ℕ => Real.sin (j * Real.pi / (2 * d)) ^ 2)
    (d := (d : ℝ)) w hN0 hN (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega))
    hik hclose (hgap i hi0 hid) (hgap k hk0 hkd) (abs_spacing_sum_le hd hi0 hid)
    (abs_spacing_sum_le hd hk0 hkd) ?_ hw
  have hswap : ((Finset.range (d + 1)).erase i).erase k
      = ((Finset.range (d + 1)).erase k).erase i := by
    ext x; simp only [Finset.mem_erase]; tauto
  rw [hswap]
  exact M_prod_eq (by omega) hi0 hid hk0 hkd hik

end ApproxDegOr
