import ApproxDegOr.Rounding.MirrorTrig

set_option linter.style.header false

/-!
# `W`-constancy and `M_ik = 1` (Step 6 of `thm:inwardexp`)

The interior cardinal bound `|L_i(w)| ≤ C/(N|ξ_i-ξ_k|)` needs the
divided-difference constancy `M_ik = ∏_{j≠i,k} |ξ_k-ξ_j|/|ξ_i-ξ_j| = 1`,
i.e. that `W_i := ∏_{j≠i} |ξ_i-ξ_j|` is the same for every interior node
(`ξ_j = sin²(jh)`, `h = π/2d`).  The paper derives this from
`ω'(cos θ_i) = (-1)^i d 2^{1-d}`; here we give an elementary telescoping
proof.  With `P m := ∏_{r=1}^m sin(rh)` and the full shifted window
`F_i := ∏_{s=i}^{d+i} sin(sh)`:

* `Wnode_sin2` : `W_i · sin(2ih) = P(i) · P(d-i) · F_i` — pure reindexing
  (`|ξ_i-ξ_j| = sin(|i-j|h)·sin((i+j)h)`, and multiplying by `sin(2ih)`
  restores the deleted `s = 2i` window factor: no `erase` on the right);
* `sinWin_rec` : `F_i · sin((d+i+1)h) = sin(ih) · F_{i+1}`, plus the two
  `P`-recursions;
* `sin((d-i)h) = cos(ih)`, `sin((d+i+1)h) = cos((i+1)h)` and the double-angle
  identity make the coefficients of `W_{i+1}` and `W_i` equal and positive,
  whence `Wnode_succ : W_{i+1} = W_i` and `Wnode_const`.
* `M_prod_eq` : the `M_ik = 1` statement in product form.
-/

namespace ApproxDegOr

open Real Finset

/-- `sin(mh) > 0` for `0 < m < 2d`. -/
lemma sin_node_pos {d m : ℕ} (hd : 0 < d) (hm0 : 0 < m) (hm2 : m < 2 * d) :
    0 < Real.sin (m * Real.pi / (2 * d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hm2' : (m : ℝ) < 2 * d := by exact_mod_cast hm2
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]

/-- `cos(mh) > 0` for `m < d`. -/
lemma cos_node_pos {d m : ℕ} (hmd : m < d) :
    0 < Real.cos (m * Real.pi / (2 * d)) := by
  have hd0 : (0 : ℝ) < d := by
    have : (0:ℕ) < d := by omega
    exact_mod_cast this
  have hm : (m : ℝ) < d := by exact_mod_cast hmd
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have h0 : (0 : ℝ) ≤ m * Real.pi / (2 * d) := by positivity
    linarith [Real.pi_pos]
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]

/-- Grid difference in product form: for `j < i ≤ d`,
`|ξ_i - ξ_j| = sin((i-j)h)·sin((i+j)h)`. -/
lemma xi_diff_abs {d j i : ℕ} (hd : 0 < d) (hji : j < i) (hid : i ≤ d) :
    |Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2|
      = Real.sin ((i - j : ℕ) * Real.pi / (2 * d))
        * Real.sin ((i + j : ℕ) * Real.pi / (2 * d)) := by
  have hcast1 : ((i - j : ℕ) : ℝ) = (i : ℝ) - (j : ℝ) := by
    push_cast [Nat.cast_sub hji.le]; ring
  have hfac : Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2
      = Real.sin ((i - j : ℕ) * Real.pi / (2 * d))
        * Real.sin ((i + j : ℕ) * Real.pi / (2 * d)) := by
    rw [sin_sq_sub_sin_sq,
        show (i : ℝ) * Real.pi / (2 * d) - (j : ℝ) * Real.pi / (2 * d)
          = ((i : ℝ) - (j : ℝ)) * Real.pi / (2 * d) from by ring,
        show (i : ℝ) * Real.pi / (2 * d) + (j : ℝ) * Real.pi / (2 * d)
          = ((i : ℝ) + (j : ℝ)) * Real.pi / (2 * d) from by ring,
        ← hcast1, show (i : ℝ) + (j : ℝ) = ((i + j : ℕ) : ℝ) from by push_cast; ring]
  rw [hfac]
  exact abs_of_nonneg (mul_nonneg
    (sin_node_pos hd (by omega) (by omega)).le
    (sin_node_pos hd (by omega) (by omega)).le)

/-- `P m := ∏_{r=1}^m sin(r π/2d)`. -/
noncomputable def sinProd (d m : ℕ) : ℝ :=
  ∏ r ∈ Finset.Icc 1 m, Real.sin (r * Real.pi / (2 * d))

/-- `F i := ∏_{s=i}^{d+i} sin(s π/2d)` — the full shifted window. -/
noncomputable def sinWin (d i : ℕ) : ℝ :=
  ∏ s ∈ Finset.Ico i (d + i + 1), Real.sin (s * Real.pi / (2 * d))

/-- `W i := ∏_{j≠i, j≤d} |ξ_i - ξ_j|`. -/
noncomputable def Wnode (d i : ℕ) : ℝ :=
  ∏ j ∈ (Finset.range (d + 1)).erase i,
    |Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2|

lemma sinProd_succ (d m : ℕ) :
    sinProd d (m + 1) = sinProd d m * Real.sin ((m + 1 : ℕ) * Real.pi / (2 * d)) := by
  rw [sinProd, sinProd, Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]

/-- Window recursion: `F_i · sin((d+i+1)h) = sin(ih) · F_{i+1}`. -/
lemma sinWin_rec (d i : ℕ) :
    sinWin d i * Real.sin ((d + i + 1 : ℕ) * Real.pi / (2 * d))
      = Real.sin ((i : ℕ) * Real.pi / (2 * d)) * sinWin d (i + 1) := by
  rw [sinWin, sinWin,
    Finset.prod_eq_prod_Ico_succ_bot (by omega : i < d + i + 1),
    show d + (i + 1) + 1 = (d + i + 1) + 1 from by omega,
    Finset.prod_Ico_succ_top (by omega : i + 1 ≤ d + i + 1)]
  ring

lemma reL1 {d i : ℕ} :
    ∏ j ∈ Finset.Ico 0 i, Real.sin ((i - j : ℕ) * Real.pi / (2 * d)) = sinProd d i := by
  rw [sinProd]
  refine Finset.prod_nbij' (fun j => i - j) (fun r => i - r) ?_ ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp only [mem_Ico, mem_Icc] at hx ⊢ <;> try omega

lemma reL2 {d i : ℕ} :
    ∏ j ∈ Finset.Ico 0 i, Real.sin ((i + j : ℕ) * Real.pi / (2 * d))
      = ∏ s ∈ Finset.Ico i (2 * i), Real.sin (s * Real.pi / (2 * d)) := by
  refine Finset.prod_nbij' (fun j => i + j) (fun s => s - i) ?_ ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp only [mem_Ico] at hx ⊢ <;> try omega

lemma reR1 {d i : ℕ} :
    ∏ j ∈ Finset.Ico (i + 1) (d + 1), Real.sin ((j - i : ℕ) * Real.pi / (2 * d))
      = sinProd d (d - i) := by
  rw [sinProd]
  refine Finset.prod_nbij' (fun j => j - i) (fun r => r + i) ?_ ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp only [mem_Ico, mem_Icc] at hx ⊢ <;> try omega

lemma reR2 {d i : ℕ} :
    ∏ j ∈ Finset.Ico (i + 1) (d + 1), Real.sin ((j + i : ℕ) * Real.pi / (2 * d))
      = ∏ s ∈ Finset.Ico (2 * i + 1) (d + i + 1), Real.sin (s * Real.pi / (2 * d)) := by
  refine Finset.prod_nbij' (fun j => j + i) (fun s => s - i) ?_ ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp only [mem_Ico] at hx ⊢ <;> try omega

/-- **The reindexing identity** `W_i · sin(2ih) = P(i) · P(d-i) · F_i`
for interior `i` (multiplying by `sin(2ih)` restores the deleted `s = 2i`
window factor, so no `erase` appears on the right). -/
lemma Wnode_sin2 {d i : ℕ} (hd : 0 < d) (hi0 : 0 < i) (hid : i < d) :
    Wnode d i * Real.sin ((2 * i : ℕ) * Real.pi / (2 * d))
      = sinProd d i * sinProd d (d - i) * sinWin d i := by
  have hset : (Finset.range (d + 1)).erase i = Finset.Ico 0 i ∪ Finset.Ico (i + 1) (d + 1) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 0 i) (Finset.Ico (i + 1) (d + 1)) := by
    rw [Finset.disjoint_left]; intro j hj hj'
    simp only [Finset.mem_Ico] at hj hj'; omega
  have hL : ∏ j ∈ Finset.Ico 0 i,
      |Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2|
      = (∏ j ∈ Finset.Ico 0 i, Real.sin ((i - j : ℕ) * Real.pi / (2 * d)))
        * (∏ j ∈ Finset.Ico 0 i, Real.sin ((i + j : ℕ) * Real.pi / (2 * d))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [Finset.mem_Ico] at hj
    exact xi_diff_abs hd hj.2 hid.le
  have hR : ∏ j ∈ Finset.Ico (i + 1) (d + 1),
      |Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2|
      = (∏ j ∈ Finset.Ico (i + 1) (d + 1), Real.sin ((j - i : ℕ) * Real.pi / (2 * d)))
        * (∏ j ∈ Finset.Ico (i + 1) (d + 1), Real.sin ((j + i : ℕ) * Real.pi / (2 * d))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [Finset.mem_Ico] at hj
    rw [abs_sub_comm]
    exact xi_diff_abs hd (by omega) (by omega)
  have hsplit : sinWin d i
      = (∏ s ∈ Finset.Ico i (2 * i), Real.sin (s * Real.pi / (2 * d)))
        * (Real.sin ((2 * i : ℕ) * Real.pi / (2 * d))
          * ∏ s ∈ Finset.Ico (2 * i + 1) (d + i + 1), Real.sin (s * Real.pi / (2 * d))) := by
    rw [sinWin,
      ← Finset.prod_Ico_consecutive _ (by omega : i ≤ 2 * i) (by omega : 2 * i ≤ d + i + 1),
      Finset.prod_eq_prod_Ico_succ_bot (by omega : 2 * i < d + i + 1)]
  rw [Wnode, hset, Finset.prod_union hdisj, hL, hR, reL1, reL2, reR1, reR2, hsplit]
  ring

/-- **The telescoping step** `W_{i+1} = W_i` for adjacent interior nodes. -/
lemma Wnode_succ {d i : ℕ} (hd : 0 < d) (hi0 : 0 < i) (hi1 : i + 1 < d) :
    Wnode d (i + 1) = Wnode d i := by
  have e1 := Wnode_sin2 hd hi0 (by omega : i < d)
  have e2 := Wnode_sin2 hd (by omega : 0 < i + 1) hi1
  have e3 := sinWin_rec d i
  have hPa := sinProd_succ d i
  have hPb : sinProd d (d - i)
      = sinProd d (d - i - 1) * Real.sin ((d - i : ℕ) * Real.pi / (2 * d)) := by
    have h1 := sinProd_succ d (d - i - 1)
    rw [show d - i - 1 + 1 = d - i from by omega] at h1
    exact h1
  rw [show d - (i + 1) = d - i - 1 from by omega] at e2
  -- angle conversions: `sin((d-i)h) = cos(ih)`, `sin((d+i+1)h) = cos((i+1)h)`,
  -- and the two double angles
  have hu : Real.sin ((d - i : ℕ) * Real.pi / (2 * d))
      = Real.cos ((i : ℕ) * Real.pi / (2 * d)) := by
    rw [show ((d - i : ℕ) : ℝ) * Real.pi / (2 * d)
        = Real.pi / 2 - (i : ℝ) * Real.pi / (2 * d) from by
      rw [Nat.cast_sub (by omega)]
      have hd0 : ((d : ℝ)) ≠ 0 := by
        have : (0:ℝ) < d := by exact_mod_cast hd
        linarith
      field_simp, Real.sin_pi_div_two_sub]
  have hv : Real.sin ((d + i + 1 : ℕ) * Real.pi / (2 * d))
      = Real.cos ((i + 1 : ℕ) * Real.pi / (2 * d)) := by
    rw [show ((d + i + 1 : ℕ) : ℝ) * Real.pi / (2 * d)
        = Real.pi / 2 + ((i + 1 : ℕ) : ℝ) * Real.pi / (2 * d) from by
      have hd0 : ((d : ℝ)) ≠ 0 := by
        have : (0:ℝ) < d := by exact_mod_cast hd
        linarith
      push_cast; field_simp; ring,
      Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  have hA : Real.sin ((2 * (i + 1) : ℕ) * Real.pi / (2 * d))
      = 2 * Real.sin ((i + 1 : ℕ) * Real.pi / (2 * d))
          * Real.cos ((i + 1 : ℕ) * Real.pi / (2 * d)) := by
    rw [show ((2 * (i + 1) : ℕ) : ℝ) * Real.pi / (2 * d)
        = 2 * (((i + 1 : ℕ) : ℝ) * Real.pi / (2 * d)) from by push_cast; ring,
      Real.sin_two_mul]
  have hB : Real.sin ((2 * i : ℕ) * Real.pi / (2 * d))
      = 2 * Real.sin ((i : ℕ) * Real.pi / (2 * d))
          * Real.cos ((i : ℕ) * Real.pi / (2 * d)) := by
    rw [show ((2 * i : ℕ) : ℝ) * Real.pi / (2 * d)
        = 2 * (((i : ℕ) : ℝ) * Real.pi / (2 * d)) from by push_cast; ring,
      Real.sin_two_mul]
  rw [hB] at e1
  rw [hA] at e2
  rw [hv] at e3
  rw [hu] at hPb
  -- the cancellation identity, with equal coefficients on both sides
  have hfac : (Wnode d (i + 1) - Wnode d i)
      * (2 * Real.sin ((i + 1 : ℕ) * Real.pi / (2 * d))
          * Real.cos ((i + 1 : ℕ) * Real.pi / (2 * d))
          * Real.sin ((i : ℕ) * Real.pi / (2 * d))
          * Real.cos ((i : ℕ) * Real.pi / (2 * d))) = 0 := by
    linear_combination
      (Real.sin ((i : ℕ) * Real.pi / (2 * d)) * Real.cos ((i : ℕ) * Real.pi / (2 * d))) * e2
      + (Real.sin ((i : ℕ) * Real.pi / (2 * d)) * Real.cos ((i : ℕ) * Real.pi / (2 * d))
          * sinProd d (d - i - 1) * sinWin d (i + 1)) * hPa
      - (Real.sin ((i + 1 : ℕ) * Real.pi / (2 * d))
          * Real.cos ((i + 1 : ℕ) * Real.pi / (2 * d))) * e1
      - (Real.sin ((i + 1 : ℕ) * Real.pi / (2 * d))
          * Real.cos ((i + 1 : ℕ) * Real.pi / (2 * d)) * sinProd d i * sinWin d i) * hPb
      - (Real.sin ((i + 1 : ℕ) * Real.pi / (2 * d)) * Real.cos ((i : ℕ) * Real.pi / (2 * d))
          * sinProd d i * sinProd d (d - i - 1)) * e3
  have hC : 0 < 2 * Real.sin ((i + 1 : ℕ) * Real.pi / (2 * d))
      * Real.cos ((i + 1 : ℕ) * Real.pi / (2 * d))
      * Real.sin ((i : ℕ) * Real.pi / (2 * d))
      * Real.cos ((i : ℕ) * Real.pi / (2 * d)) := by
    have h1 := sin_node_pos (d := d) hd (by omega : 0 < i + 1) (by omega)
    have h2 := cos_node_pos (d := d) (m := i + 1) hi1
    have h3 := sin_node_pos (d := d) hd hi0 (by omega)
    have h4 := cos_node_pos (d := d) (m := i) (by omega)
    positivity
  rcases mul_eq_zero.mp hfac with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h (ne_of_gt hC)

/-- **`W`-constancy**: `W_i = W_k` for all interior `i, k`. -/
theorem Wnode_const {d i k : ℕ} (hd : 0 < d) (hi0 : 0 < i) (hid : i < d)
    (hk0 : 0 < k) (hkd : k < d) :
    Wnode d i = Wnode d k := by
  suffices H : ∀ m, 0 < m → m < d → Wnode d m = Wnode d 1 by
    rw [H i hi0 hid, H k hk0 hkd]
  intro m
  induction m with
  | zero => omega
  | succ n ih =>
    intro _ hmd
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rfl
    · rw [Wnode_succ hd hn0 hmd]
      exact ih hn0 (by omega)

/-- **`M_ik = 1` in product form**: for interior `i ≠ k`, the deleted products
`∏_{j≠i,k} |ξ_k-ξ_j|` and `∏_{j≠i,k} |ξ_i-ξ_j|` coincide. -/
theorem M_prod_eq {d i k : ℕ} (hd : 0 < d) (hi0 : 0 < i) (hid : i < d)
    (hk0 : 0 < k) (hkd : k < d) (hik : i ≠ k) :
    ∏ j ∈ ((Finset.range (d + 1)).erase k).erase i,
        |Real.sin (k * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2|
      = ∏ j ∈ ((Finset.range (d + 1)).erase k).erase i,
        |Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2| := by
  have hmem_i : i ∈ (Finset.range (d + 1)).erase k := by
    simp only [Finset.mem_erase, Finset.mem_range]
    exact ⟨hik, by omega⟩
  have hmem_k : k ∈ (Finset.range (d + 1)).erase i := by
    simp only [Finset.mem_erase, Finset.mem_range]
    exact ⟨hik.symm, by omega⟩
  have hWk : Wnode d k
      = |Real.sin (k * Real.pi / (2 * d)) ^ 2 - Real.sin (i * Real.pi / (2 * d)) ^ 2|
        * ∏ j ∈ ((Finset.range (d + 1)).erase k).erase i,
            |Real.sin (k * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2| :=
    (Finset.mul_prod_erase _ _ hmem_i).symm
  have hWi : Wnode d i
      = |Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2|
        * ∏ j ∈ ((Finset.range (d + 1)).erase i).erase k,
            |Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2| :=
    (Finset.mul_prod_erase _ _ hmem_k).symm
  have herase : ((Finset.range (d + 1)).erase i).erase k
      = ((Finset.range (d + 1)).erase k).erase i := by
    ext x; simp only [Finset.mem_erase]; tauto
  rw [herase] at hWi
  have habs : |Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2|
      = |Real.sin (k * Real.pi / (2 * d)) ^ 2 - Real.sin (i * Real.pi / (2 * d)) ^ 2| :=
    abs_sub_comm _ _
  rw [habs] at hWi
  have hpos : 0 <
      |Real.sin (k * Real.pi / (2 * d)) ^ 2 - Real.sin (i * Real.pi / (2 * d)) ^ 2| := by
    rcases lt_or_gt_of_ne hik with h | h
    · rw [xi_diff_abs hd h hkd.le]
      exact mul_pos (sin_node_pos hd (by omega) (by omega))
        (sin_node_pos hd (by omega) (by omega))
    · rw [abs_sub_comm, xi_diff_abs hd h hid.le]
      exact mul_pos (sin_node_pos hd (by omega) (by omega))
        (sin_node_pos hd (by omega) (by omega))
  have hW := Wnode_const hd hk0 hkd hi0 hid
  rw [hWk, hWi] at hW
  exact mul_left_cancel₀ (ne_of_gt hpos) hW

end ApproxDegOr
