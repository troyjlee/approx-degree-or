import ApproxDegOr.Rounding.KWindows

set_option linter.style.header false

/-!
# Cardinal bounds at the `3.9d²` threshold (`prop:kthreshold`)

The `c`-dependent cardinal bounds of `prop:kthreshold`, at `c = N/d² ≥ 39/10`
and `d ≥ 4`.  The minimal trig gap is `351/40`, so the node-gap loss factor
is `ρ = 1 - 2/(351/40) = 271/351`, and

* `L_k(w) ≤ e^{(5/6)(351/271)(10/39)} = e^{0.27676} ≤ 1.319`
  (`abs_basis_le_39` / `cardinal_bound_39`);
* `|L_i(w)| ≤ (351/271)·e^{(3+702/271)(5/6)(10/39)}/(N|ξ_i-ξ_k|)
  ≤ 4.28/(N|ξ_i-ξ_k|)` (`abs_basis_interior_39` / `interior_cardinal_39`),
  the exponent being `1.19454 ≤ 1.1946` and `e^{1.1946} ≤ 1.8173² ≤ 3.304`
  by halving.
-/

namespace ApproxDegOr

open Real Finset Polynomial

/-- Numeric closer: `exp x ≤ 1.319` for `x ≤ 0.27676`. -/
lemma exp_le_1319 {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 27676 / 100000) :
    Real.exp x ≤ 1319 / 1000 := by
  have hb := Real.exp_bound' hx0 (by linarith) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hb
  norm_num at hb
  nlinarith [hb, pow_le_pow_left₀ hx0 hx 2, pow_le_pow_left₀ hx0 hx 3,
    pow_le_pow_left₀ hx0 hx 4, hx0, hx]

/-- Numeric closer (half-argument): `exp x ≤ 1.8173` for `x ≤ 0.5973`. -/
lemma exp_half_39 {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 5973 / 10000) :
    Real.exp x ≤ 18173 / 10000 := by
  have hb := Real.exp_bound' hx0 (by linarith) (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hb
  norm_num at hb
  nlinarith [hb, pow_le_pow_left₀ hx0 hx 2, pow_le_pow_left₀ hx0 hx 3,
    pow_le_pow_left₀ hx0 hx 4, pow_le_pow_left₀ hx0 hx 5, hx0, hx]

/-- Numeric closer for the interior bound: `exp x ≤ 3.304` for `x ≤ 1.1946`
(by halving into `exp_half_39`). -/
lemma exp_le_3304 {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 11946 / 10000) :
    Real.exp x ≤ 3304 / 1000 := by
  have hhalf := exp_half_39 (by linarith : (0 : ℝ) ≤ x / 2) (by linarith : x / 2 ≤ 5973 / 10000)
  have hsplit : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
    rw [← Real.exp_add]
    norm_num
  rw [hsplit]
  nlinarith [hhalf, (Real.exp_pos (x / 2)).le]

/-- Positivity extraction at the `3.9d²` gap. -/
lemma pos_of_gap' {N x : ℝ} (hN : 0 < N) (hgap : 351 / 40 ≤ N * x) : 0 < x := by
  rcases lt_or_ge 0 x with h | h
  · exact h
  · exfalso
    have h2 : N * x ≤ N * 0 := mul_le_mul_of_nonneg_left h hN.le
    rw [mul_zero] at h2
    linarith

/-- **Rounded-node gap lower bound at `3.9d²`**: trig gap `≥ 351/40` loses at
most the factor `ρ = 271/351`. -/
lemma node_gap_ge_39 {N tk tj xk xj : ℝ} (hN : 0 ≤ N)
    (hk : |tk - N * xk| ≤ 1) (hj : |tj - N * xj| ≤ 1)
    (hgap : 351 / 40 ≤ N * |xk - xj|) :
    271 / 351 * (N * |xk - xj|) ≤ |tk - tj| := by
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
  have h2 : 2 ≤ 80 / 351 * (N * |xk - xj|) := by
    have := mul_le_mul_of_nonneg_left hgap (by norm_num : (0 : ℝ) ≤ 80 / 351)
    linarith [this]
  linarith [hk, hj, htri, h2]

/-- **The `3.9d²` cardinal bound `L_k(w) ≤ 1.319`** (abstract). -/
theorem abs_basis_le_39 {ι : Type*} [DecidableEq ι] {s : Finset ι} {t ξ : ι → ℝ} {k : ι}
    {N d : ℝ} (w : ℝ) (hN : 0 < N) (hNreg : 39 / 10 * d ^ 2 ≤ N)
    (hclose : ∀ j ∈ s, |t j - N * ξ j| ≤ 1) (hk : k ∈ s)
    (hgap : ∀ j ∈ s.erase k, 351 / 40 ≤ N * |ξ k - ξ j|)
    (hsum : ∑ j ∈ s.erase k, 1 / |ξ k - ξ j| ≤ 5 / 6 * d ^ 2)
    (hw : |w - t k| ≤ 1) :
    |(Lagrange.basis s t k).eval w| ≤ 1319 / 1000 := by
  have hgapN : ∀ j ∈ s.erase k, 271 / 351 * (N * |ξ k - ξ j|) ≤ |t k - t j| := fun j hj =>
    node_gap_ge_39 hN.le (hclose k hk) (hclose j (Finset.mem_of_mem_erase hj)) (hgap j hj)
  have hpos : ∀ j ∈ s.erase k, (0 : ℝ) < |t k - t j| := fun j hj =>
    lt_of_lt_of_le (by nlinarith [hgap j hj]) (hgapN j hj)
  have hne : ∀ j ∈ s.erase k, t k ≠ t j := fun j hj h =>
    (abs_pos.mp (hpos j hj)) (sub_eq_zero_of_eq h)
  refine le_trans (abs_eval_basis_le_exp_unit w hne hw) ?_
  have hterm : ∀ j ∈ s.erase k, 1 / |t k - t j| ≤ 351 / 271 / N * (1 / |ξ k - ξ j|) := by
    intro j hj
    have hx : (0 : ℝ) < N * |ξ k - ξ j| := lt_of_lt_of_le (by norm_num) (hgap j hj)
    have hξ : (0 : ℝ) < |ξ k - ξ j| := by
      rcases (abs_nonneg (ξ k - ξ j)).lt_or_eq with h | h
      · exact h
      · exfalso; rw [← h, mul_zero] at hx; exact lt_irrefl 0 hx
    calc 1 / |t k - t j|
        ≤ 1 / (271 / 351 * (N * |ξ k - ξ j|)) :=
          one_div_le_one_div_of_le (by positivity) (hgapN j hj)
      _ = 351 / 271 / N * (1 / |ξ k - ξ j|) := by
          field_simp
  have hsumt : ∑ j ∈ s.erase k, 1 / |t k - t j|
      ≤ 351 / 271 / N * ∑ j ∈ s.erase k, 1 / |ξ k - ξ j| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hx0 : (0 : ℝ) ≤ ∑ j ∈ s.erase k, 1 / |t k - t j| :=
    Finset.sum_nonneg fun j hj => by positivity
  have hxfin : ∑ j ∈ s.erase k, 1 / |t k - t j| ≤ 27676 / 100000 := by
    refine le_trans hsumt (le_trans
      (mul_le_mul_of_nonneg_left hsum (by positivity)) ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ hN]
    nlinarith [hNreg, sq_nonneg d]
  exact exp_le_1319 hx0 hxfin

/-- **The concrete `3.9d²` cardinal bound** on the Chebyshev grid. -/
theorem cardinal_bound_39 {d k : ℕ} {N w : ℝ} {t : ℕ → ℝ}
    (hd : 4 ≤ d) (hk0 : 0 < k) (hkd : k < d) (hN : 39 / 10 * (d : ℝ) ^ 2 ≤ N)
    (hclose : ∀ j ∈ Finset.range (d + 1), |t j - N * Real.sin (j * Real.pi / (2 * d)) ^ 2| ≤ 1)
    (hw : |w - t k| ≤ 1) :
    |(Lagrange.basis (Finset.range (d + 1)) t k).eval w| ≤ 1319 / 1000 := by
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by nlinarith [sq_nonneg ((d : ℝ) - 4)]) hN
  have hkmem : k ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  refine abs_basis_le_39 (ξ := fun j : ℕ => Real.sin (j * Real.pi / (2 * d)) ^ 2)
    (d := (d : ℝ)) w hN0 hN hclose hkmem (fun j hj => ?_) ?_ hw
  · have hj' : j ≤ d ∧ j ≠ k := by
      simp only [Finset.mem_erase, Finset.mem_range] at hj
      omega
    calc (351 / 40 : ℝ) ≤ N * Real.sin (Real.pi / (2 * d)) ^ 2 := min_gap_39 hd hN
      _ ≤ N * |Real.sin (k * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2| :=
          mul_le_mul_of_nonneg_left
            (grid_gap_abs (by omega) hj'.1 (by omega) hj'.2) hN0.le
  · exact abs_spacing_sum_le hd hk0 hkd

/-- **The `3.9d²` interior-cardinal assembly** (abstract):
`|L_i(w)| ≤ 4.28/(N|ξ_i-ξ_k|)`. -/
theorem abs_basis_interior_39 {ι : Type*} [DecidableEq ι] {s : Finset ι} {t ξ : ι → ℝ}
    {i k : ι} {N d : ℝ} (w : ℝ) (hN : 0 < N) (hNreg : 39 / 10 * d ^ 2 ≤ N)
    (hi : i ∈ s) (hk : k ∈ s) (hik : i ≠ k)
    (hclose : ∀ j ∈ s, |t j - N * ξ j| ≤ 1)
    (hgapi : ∀ j ∈ s.erase i, 351 / 40 ≤ N * |ξ i - ξ j|)
    (hgapk : ∀ j ∈ s.erase k, 351 / 40 ≤ N * |ξ k - ξ j|)
    (hsumi : ∑ j ∈ s.erase i, 1 / |ξ i - ξ j| ≤ 5 / 6 * d ^ 2)
    (hsumk : ∑ j ∈ s.erase k, 1 / |ξ k - ξ j| ≤ 5 / 6 * d ^ 2)
    (hM : ∏ j ∈ (s.erase i).erase k, |ξ k - ξ j| = ∏ j ∈ (s.erase i).erase k, |ξ i - ξ j|)
    (hw : |w - t k| ≤ 1) :
    |(Lagrange.basis s t i).eval w| ≤ 428 / 100 / (N * |ξ i - ξ k|) := by
  have hksi : k ∈ s.erase i := Finset.mem_erase.mpr ⟨fun h => hik h.symm, hk⟩
  have hgik : 351 / 40 ≤ N * |ξ i - ξ k| := hgapi k hksi
  have hξik : 0 < |ξ i - ξ k| := pos_of_gap' hN hgik
  have heval : (Lagrange.basis s t i).eval w = ∏ j ∈ s.erase i, (w - t j) / (t i - t j) := by
    rw [show Lagrange.basis s t i = ∏ j ∈ s.erase i, Lagrange.basisDivisor (t i) (t j) from rfl,
        eval_prod]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
    ring
  rw [heval, abs_prod, ← Finset.mul_prod_erase _ _ hksi]
  have hden_pos : 0 < 271 / 351 * (N * |ξ i - ξ k|) :=
    mul_pos (by norm_num) (mul_pos hN hξik)
  have hden : 271 / 351 * (N * |ξ i - ξ k|) ≤ |t i - t k| :=
    node_gap_ge_39 hN.le (hclose i hi) (hclose k hk) hgik
  have hhead : |(w - t k) / (t i - t k)| ≤ 1 / (271 / 351 * (N * |ξ i - ξ k|)) := by
    rw [abs_div, div_le_div_iff₀ (lt_of_lt_of_le hden_pos hden) hden_pos]
    calc |w - t k| * (271 / 351 * (N * |ξ i - ξ k|))
        ≤ 1 * |t i - t k| := mul_le_mul hw hden hden_pos.le (by norm_num)
      _ = 1 * |t i - t k| := rfl
  have htail : ∀ j ∈ (s.erase i).erase k,
      |(w - t j) / (t i - t j)| ≤ |ξ k - ξ j| / |ξ i - ξ j|
        * Real.exp (3 / (N * |ξ k - ξ j|) + 702 / 271 / (N * |ξ i - ξ j|)) := by
    intro j hj
    have hjsi : j ∈ s.erase i := Finset.mem_of_mem_erase hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    have hjmem : j ∈ s := Finset.mem_of_mem_erase hjsi
    have hgk : 351 / 40 ≤ N * |ξ k - ξ j| := hgapk j (Finset.mem_erase.mpr ⟨hjk, hjmem⟩)
    have hgi : 351 / 40 ≤ N * |ξ i - ξ j| := hgapi j hjsi
    have hξkj : 0 < |ξ k - ξ j| := pos_of_gap' hN hgk
    have hξij : 0 < |ξ i - ξ j| := pos_of_gap' hN hgi
    have hNgk : 0 < N * |ξ k - ξ j| := mul_pos hN hξkj
    have hNgi : 0 < N * |ξ i - ξ j| := mul_pos hN hξij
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
    have hNgi2 : 0 < N * |ξ i - ξ j| - 2 := by nlinarith [hgi]
    have htij : N * |ξ i - ξ j| - 2 ≤ |t i - t j| :=
      node_gap_ge' hN.le (hclose i hi) (hclose j hjmem)
    have htij_pos : 0 < |t i - t j| := lt_of_lt_of_le hNgi2 htij
    have hinv : 1 / |t i - t j|
        ≤ Real.exp (702 / 271 / (N * |ξ i - ξ j|)) / (N * |ξ i - ξ j|) := by
      have hcmp : 2 / (N * |ξ i - ξ j| - 2) ≤ 702 / 271 / (N * |ξ i - ξ j|) := by
        rw [div_le_div_iff₀ hNgi2 hNgi]
        nlinarith [hgi]
      have hone : 1 + 2 / (N * |ξ i - ξ j| - 2)
          ≤ Real.exp (702 / 271 / (N * |ξ i - ξ j|)) := by
        linarith [Real.add_one_le_exp (702 / 271 / (N * |ξ i - ξ j|))]
      rw [div_le_div_iff₀ htij_pos hNgi]
      calc 1 * (N * |ξ i - ξ j|)
          = (1 + 2 / (N * |ξ i - ξ j| - 2)) * (N * |ξ i - ξ j| - 2) := by
            field_simp
            ring
        _ ≤ Real.exp (702 / 271 / (N * |ξ i - ξ j|)) * (N * |ξ i - ξ j| - 2) :=
            mul_le_mul_of_nonneg_right hone hNgi2.le
        _ ≤ Real.exp (702 / 271 / (N * |ξ i - ξ j|)) * |t i - t j| :=
            mul_le_mul_of_nonneg_left htij (Real.exp_nonneg _)
    rw [abs_div]
    calc |w - t j| / |t i - t j| = |w - t j| * (1 / |t i - t j|) := by ring
      _ ≤ (N * |ξ k - ξ j| * Real.exp (3 / (N * |ξ k - ξ j|)))
            * (Real.exp (702 / 271 / (N * |ξ i - ξ j|)) / (N * |ξ i - ξ j|)) :=
          mul_le_mul hnum hinv (by positivity) (by positivity)
      _ = |ξ k - ξ j| / |ξ i - ξ j|
            * Real.exp (3 / (N * |ξ k - ξ j|) + 702 / 271 / (N * |ξ i - ξ j|)) := by
          rw [Real.exp_add]
          field_simp
  have hprod_ne : ∏ j ∈ (s.erase i).erase k, |ξ i - ξ j| ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact (pos_of_gap' hN (hgapi j (Finset.mem_of_mem_erase hj))).ne'
  have htailprod : ∏ j ∈ (s.erase i).erase k, |(w - t j) / (t i - t j)|
      ≤ Real.exp (∑ j ∈ (s.erase i).erase k,
          (3 / (N * |ξ k - ξ j|) + 702 / 271 / (N * |ξ i - ξ j|))) := by
    calc ∏ j ∈ (s.erase i).erase k, |(w - t j) / (t i - t j)|
        ≤ ∏ j ∈ (s.erase i).erase k, (|ξ k - ξ j| / |ξ i - ξ j|
            * Real.exp (3 / (N * |ξ k - ξ j|) + 702 / 271 / (N * |ξ i - ξ j|))) :=
          Finset.prod_le_prod (fun j _ => abs_nonneg _) htail
      _ = (∏ j ∈ (s.erase i).erase k, |ξ k - ξ j| / |ξ i - ξ j|)
            * ∏ j ∈ (s.erase i).erase k,
              Real.exp (3 / (N * |ξ k - ξ j|) + 702 / 271 / (N * |ξ i - ξ j|)) :=
          Finset.prod_mul_distrib
      _ = 1 * Real.exp (∑ j ∈ (s.erase i).erase k,
            (3 / (N * |ξ k - ξ j|) + 702 / 271 / (N * |ξ i - ξ j|))) := by
          rw [← Real.exp_sum, Finset.prod_div_distrib, hM, div_self hprod_ne]
      _ = Real.exp (∑ j ∈ (s.erase i).erase k,
            (3 / (N * |ξ k - ξ j|) + 702 / 271 / (N * |ξ i - ξ j|))) := one_mul _
  have hterm_nonneg : ∀ j ∈ (s.erase i).erase k,
      0 ≤ 3 / (N * |ξ k - ξ j|) + 702 / 271 / (N * |ξ i - ξ j|) := by
    intro j hj
    have h1 : (0 : ℝ) ≤ N * |ξ k - ξ j| := mul_nonneg hN.le (abs_nonneg _)
    have h2 : (0 : ℝ) ≤ N * |ξ i - ξ j| := mul_nonneg hN.le (abs_nonneg _)
    have := div_nonneg (by norm_num : (0 : ℝ) ≤ 3) h1
    have := div_nonneg (by norm_num : (0 : ℝ) ≤ 702 / 271) h2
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
  have hsum2 : ∑ j ∈ (s.erase i).erase k, 702 / 271 / (N * |ξ i - ξ j|)
      ≤ 702 / 271 / N * (5 / 6 * d ^ 2) := by
    have he : ∑ j ∈ (s.erase i).erase k, 702 / 271 / (N * |ξ i - ξ j|)
        = 702 / 271 / N * ∑ j ∈ (s.erase i).erase k, 1 / |ξ i - ξ j| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [div_mul_div_comm, mul_one]
    rw [he]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hsumi) (by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun j _ _ => by positivity
  have hexp0 : 0 ≤ ∑ j ∈ (s.erase i).erase k,
      (3 / (N * |ξ k - ξ j|) + 702 / 271 / (N * |ξ i - ξ j|)) :=
    Finset.sum_nonneg hterm_nonneg
  have hexp : ∑ j ∈ (s.erase i).erase k,
      (3 / (N * |ξ k - ξ j|) + 702 / 271 / (N * |ξ i - ξ j|)) ≤ 11946 / 10000 := by
    rw [Finset.sum_add_distrib]
    have hcomb : 3 / N * (5 / 6 * d ^ 2) + 702 / 271 / N * (5 / 6 * d ^ 2)
        ≤ 11946 / 10000 := by
      rw [show 3 / N * (5 / 6 * d ^ 2) + 702 / 271 / N * (5 / 6 * d ^ 2)
          = 2525 / 542 * d ^ 2 / N from by field_simp; ring,
        div_le_iff₀ hN]
      nlinarith [hNreg, sq_nonneg d]
    linarith [hsum1, hsum2]
  have hheadR : (0 : ℝ) ≤ 1 / (271 / 351 * (N * |ξ i - ξ k|)) := by positivity
  calc |(w - t k) / (t i - t k)| * ∏ j ∈ (s.erase i).erase k, |(w - t j) / (t i - t j)|
      ≤ 1 / (271 / 351 * (N * |ξ i - ξ k|))
          * Real.exp (∑ j ∈ (s.erase i).erase k,
            (3 / (N * |ξ k - ξ j|) + 702 / 271 / (N * |ξ i - ξ j|))) :=
        mul_le_mul hhead htailprod (Finset.prod_nonneg fun j _ => abs_nonneg _) hheadR
    _ ≤ 1 / (271 / 351 * (N * |ξ i - ξ k|)) * (3304 / 1000) :=
        mul_le_mul_of_nonneg_left (exp_le_3304 hexp0 hexp) hheadR
    _ = 1 / (271 / 351) * (3304 / 1000) * (1 / (N * |ξ i - ξ k|)) := by
        rw [show (271 / 351 : ℝ) * (N * |ξ i - ξ k|)
            = (271 / 351) * (N * |ξ i - ξ k|) from rfl]
        field_simp
    _ ≤ 428 / 100 * (1 / (N * |ξ i - ξ k|)) := by
        have hpos : (0 : ℝ) ≤ 1 / (N * |ξ i - ξ k|) := by positivity
        have hconst : (1 : ℝ) / (271 / 351) * (3304 / 1000) ≤ 428 / 100 := by norm_num
        exact mul_le_mul_of_nonneg_right hconst hpos
    _ = 428 / 100 / (N * |ξ i - ξ k|) := by ring

/-- **The concrete `3.9d²` interior cardinal bound** on the Chebyshev grid. -/
theorem interior_cardinal_39 {d i k : ℕ} {N w : ℝ} {t : ℕ → ℝ}
    (hd : 4 ≤ d) (hi0 : 0 < i) (hid : i < d) (hk0 : 0 < k) (hkd : k < d) (hik : i ≠ k)
    (hN : 39 / 10 * (d : ℝ) ^ 2 ≤ N)
    (hclose : ∀ j ∈ Finset.range (d + 1), |t j - N * Real.sin (j * Real.pi / (2 * d)) ^ 2| ≤ 1)
    (hw : |w - t k| ≤ 1) :
    |(Lagrange.basis (Finset.range (d + 1)) t i).eval w|
      ≤ 428 / 100 / (N * |Real.sin (i * Real.pi / (2 * d)) ^ 2
          - Real.sin (k * Real.pi / (2 * d)) ^ 2|) := by
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by nlinarith [sq_nonneg ((d : ℝ) - 4)]) hN
  have hgap : ∀ m : ℕ, 0 < m → m < d → ∀ j ∈ (Finset.range (d + 1)).erase m,
      351 / 40 ≤ N * |Real.sin (m * Real.pi / (2 * d)) ^ 2
        - Real.sin (j * Real.pi / (2 * d)) ^ 2| := by
    intro m hm0 hmd j hj
    have hj' : j ≤ d ∧ j ≠ m := by
      simp only [Finset.mem_erase, Finset.mem_range] at hj
      omega
    calc (351 / 40 : ℝ) ≤ N * Real.sin (Real.pi / (2 * d)) ^ 2 := min_gap_39 hd hN
      _ ≤ N * |Real.sin (m * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2| :=
          mul_le_mul_of_nonneg_left
            (grid_gap_abs (by omega) hj'.1 (by omega) hj'.2) hN0.le
  refine abs_basis_interior_39 (ξ := fun j : ℕ => Real.sin (j * Real.pi / (2 * d)) ^ 2)
    (d := (d : ℝ)) w hN0 hN (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega))
    hik hclose (hgap i hi0 hid) (hgap k hk0 hkd) (abs_spacing_sum_le hd hi0 hid)
    (abs_spacing_sum_le hd hk0 hkd) ?_ hw
  have hswap : ((Finset.range (d + 1)).erase i).erase k
      = ((Finset.range (d + 1)).erase k).erase i := by
    ext x; simp only [Finset.mem_erase]; tauto
  rw [hswap]
  exact M_prod_eq (by omega) hi0 hid hk0 hkd hik

end ApproxDegOr
