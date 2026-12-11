import ApproxDegOr.Rounding.FirstExtremum

/-! # Infinitely many unavoidable nearest-rounding failures at every degree at least seven -/

namespace ApproxDegOr.Nearest

open Polynomial Finset Real Filter Topology Set
noncomputable section

private def face (d : ℕ) (h : ℝ) (w : (ℕ → ℝ) × ℝ) : ℕ → ℝ := fun j =>
  if j = 1 then -(1 / 2) + h * w.2 else if j = 0 ∨ j = d then 0 else w.1 j

set_option maxHeartbeats 4000000 in
private lemma positive_near_face {d : ℕ} (hd : 7 ≤ d) :
    let σ := levelSign d 1
    let c := (taylor (extremum d 1) (Tch 2 d)).coeff 2
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ w : (ℕ → ℝ) × ℝ, (∀ j, |w.1 j| ≤ 1 / 2) → w.2 ∈ Set.Icc 0 1 →
      0 < σ * remainder (range (d + 1)) (Tch 2 d) (extremum d) 1 1 h (face d h w) + 2 * σ * c * w.2 := by
  dsimp only
  let K : Set ((ℕ → ℝ) × ℝ) := Set.Icc (fun _ => -(1 / 2)) (fun _ => 1 / 2) ×ˢ Set.Icc 0 1
  have compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let σ := levelSign d 1
  let c := (taylor (extremum d 1) (Tch 2 d)).coeff 2
  let F (q : ℝ × ((ℕ → ℝ) × ℝ)) := σ * remainder (range (d + 1)) (Tch 2 d) (extremum d) 1 1
    q.1 (face d q.1 q.2) + 2 * σ * c * q.2.2
  have face_cont : Continuous (fun q : ℝ × ((ℕ → ℝ) × ℝ) => face d q.1 q.2) := by
    apply continuous_pi; intro j; unfold face
    split_ifs <;> fun_prop
  have cont (w : (ℕ → ℝ) × ℝ) : ContinuousAt F (0, w) := by
    have cr := remainder_continuousAt (injOn_of_adj (extremum_adj (by omega : 0 < d)))
      (mem_range.mpr (by omega : 1 < d + 1)) (Tch 2 d) 1 (face d 0 w)
    have cc := cr.tendsto.comp (show Tendsto (fun q : ℝ × ((ℕ → ℝ) × ℝ) => (q.1, face d q.1 q.2))
        (𝓝 (0, w)) (𝓝 (0, face d 0 w)) from continuous_fst.continuousAt.prodMk face_cont.continuousAt)
    unfold F
    apply ContinuousAt.add
    · exact continuousAt_const.mul (show ContinuousAt (fun q : ℝ × ((ℕ → ℝ) × ℝ) =>
        remainder _ _ _ 1 1 q.1 (face d q.1 q.2)) (0, w) from cc)
    · fun_prop
  have pos (w) (hw : w ∈ K) : 0 < F (0, w) := by
    have a (j) : |w.1 j| ≤ 1 / 2 := abs_le.mpr ⟨hw.1.1 j, hw.1.2 j⟩
    have bound (j) : |face d 0 w j| ≤ 1 / 2 := by
      dsimp [face]; split_ifs <;> first | exact a j | norm_num
    have q := first_face_margin hd (face d 0 w) bound (by simp [face])
      (by simp [face, show d ≠ 1 by omega]) (by simp [face])
    have n : σ * c < 0 := by
      have curv := curvature (d := d) (by decide : 0 < 1) (by omega)
      have ix := extremum_interior (by decide : 0 < 1) (by omega : 1 < d)
      have eq : (2 * extremum d 1 * (1 - extremum d 1)) * (σ * c) = -(d : ℝ) ^ 2 := by
        linear_combination σ * curv - (d : ℝ) ^ 2 * (levelSign_sq d 1)
      have dpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      exact neg_of_mul_neg_right (eq.trans_lt (by nlinarith [sq_pos_of_pos dpos]))
        (mul_nonneg (by linarith [ix.1]) (sub_nonneg.mpr ix.2.le))
    change -2 * σ * c < _ at q
    change 0 < _ + 2 * σ * c * w.2
    have t := mul_nonneg (neg_nonneg.mpr n.le) (sub_nonneg.mpr hw.2.2)
    linarith
  have tube : {q | 0 < F q} ∈ (𝓝 (0 : ℝ)) ×ˢ (𝓝ˢ K) := by
    apply compact.mem_prod_nhdsSet_of_forall
    intro w hw; rw [←nhds_prod_eq]; exact (cont w).tendsto (Ioi_mem_nhds (pos w hw))
  obtain ⟨U, hU, V, hV, sub⟩ := Filter.mem_prod_iff.mp tube
  apply eventually_of_mem hU
  intro h hh w hw τ
  have hwK : w ∈ K := ⟨⟨fun j => (abs_le.mp (hw j)).1, fun j => (abs_le.mp (hw j)).2⟩, τ⟩
  change 0 < F (h, w)
  exact sub (show (h, w) ∈ U ×ˢ V from ⟨hh, subset_of_mem_nhdsSet hV hwK⟩)

/-- At every sufficiently large one-sided half-integer approximation,
the first right neighbor violates the certificate for every nearest support. -/
theorem first_neighbor_fails {d : ℕ} (hd : 7 ≤ d) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℤ, p % 2 = 1 →
      0 < (N : ℝ) * ((p : ℝ) / 2 - N * extremum d 1) →
      (N : ℝ) * ((p : ℝ) / 2 - N * extremum d 1) < 1 →
      ∀ t : ℕ → ℤ, NearestSupport N d t →
      1 < levelSign d 1 * (DP d (fun i => (t i : ℝ))).eval ((t 1 : ℝ) + 1) := by
  have tend : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [tend.eventually (positive_near_face hd), eventually_gt_atTop 1] with N H hn
  intro p hp hlow hupp t ht
  let h := (N : ℝ)⁻¹
  let z := extremum d 1
  let τ := (N : ℝ) * ((p : ℝ) / 2 - N * z)
  let v := errors d N t
  have Np : (1 : ℝ) < N := by exact_mod_cast hn
  have hp' : 0 < h := inv_pos.mpr (by linarith)
  have he : (p : ℝ) / 2 - N * z = h * τ := by dsimp [h, τ]; field_simp
  have hh : h < 1 := (inv_lt_one₀ (by linarith : (0 : ℝ) < N)).mpr Np
  change 0 < τ at hlow
  change τ < 1 at hupp
  have err := abs_le.mp (ht.2.2.2 1 (by omega))
  change -(1 / 2 : ℝ) ≤ (t 1 : ℝ) - N * z ∧ (t 1 : ℝ) - N * z ≤ 1 / 2 at err
  have pp : p = 2 * t 1 + 1 := by
    have h1 : (2 : ℝ) * (t 1 : ℝ) < p + 1 := by nlinarith only [err.2, he, mul_pos hp' hlow]
    have h2 : (p : ℝ) - 3 < 2 * (t 1 : ℝ) := by
      nlinarith only [err.1, he, mul_lt_mul_of_pos_left hupp hp', hh]
    have a : 2 * t 1 < p + 1 := by exact_mod_cast h1
    have b : p - 3 < 2 * t 1 := by exact_mod_cast h2
    omega
  have vd : v d = 0 := by
    have ex : extremum d d = 1 := by
      dsimp [extremum]; rw [show (d : ℝ) * π / d = π by field_simp [show (d : ℝ) ≠ 0 by exact_mod_cast (show d ≠ 0 by omega)]]
      norm_num
    simp [v, errors, ht.2.1, ex]
  have v0 : v 0 = 0 := by simp [v, errors, ht.1, extremum]
  have v1 : v 1 = -(1 / 2) + h * τ := by
    dsimp [v, errors]; rw [if_pos (by omega : 1 ≤ d)]
    rw [pp] at he; push_cast at he; change (t 1 : ℝ) - N * z = _; linarith
  have vf : face d h (v, τ) = v := by
    funext j; dsimp [face]; split_ifs with c c
    · subst j; exact v1.symm
    · rcases c with rfl|rfl
      · exact v0.symm
      · exact vd.symm
    · rfl
  have b := H (v, τ) (errors_bounded ht) ⟨hlow.le, hupp.le⟩
  change 0 < _ * remainder _ _ _ _ _ h (face d h (v, τ)) + _ * τ at b
  rw [vf] at b
  let σ := levelSign d 1
  let c := (taylor z (Tch 2 d)).coeff 2
  let R := remainder (range (d + 1)) (Tch 2 d) (extremum d) 1 1 h v
  change 0 < σ * R + 2 * σ * c * τ at b
  have e := grid_expansion ht (by omega : 0 < N) (by decide : 0 < 1) (by omega : 1 < d) 1
  change _ - σ = h ^ 2 * c * ((v 1 + 1) ^ 2 - (v 1) ^ 2) + h ^ 3 * R at e
  rw [v1] at e
  have id : σ * (DP d (fun i => (t i : ℝ))).eval ((t 1 : ℝ) + 1) - 1 = h ^ 3 * (σ * R + 2 * σ * c * τ) := by
    linear_combination σ * e + levelSign_sq d 1
  exact sub_pos.mp (id.trans_gt (mul_pos (pow_pos hp' _) b))

/-- Nearest supports exist at all these sizes, including the project's canonical
nearest rounding. -/
theorem canonical_support {N d : ℕ} (hd : 1 ≤ d) (hn : d ^ 2 < N) :
    NearestSupport N d (fun i => (tNode (N + 1) d i : ℤ)) := by
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  have np : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h : ((d : ℝ) ^ 2) < ((N + 1 : ℕ) : ℝ) - 1 := by
    push_cast; rw [add_sub_cancel_right]; exact_mod_cast hn
  have hp : 0 < ((N + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
  refine ⟨?_, ?_, fun i hi => Int.ofNat_lt.mpr (tNode_adj (N + 1) d hd h hi), ?_⟩
  · simp [tNode, sNode]
  · have e : (d : ℝ) * π / d = π := by field_simp
    simp [tNode, sNode, e, show (N : ℝ) / 2 * (1 + 1) = N by ring]
  · intro i _
    have hh := tNode_dist (N + 1) d i (sNode_nonneg (N + 1) d hp i)
    simpa only [normalized_node, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Int.cast_natCast] using hh

/-- In every degree at least seven there are arbitrarily large grid sizes
at which every nearest resolution overshoots at its first right neighbor. -/
theorem infinitely_many_failures {d : ℕ} (hd : 7 ≤ d) (L : ℕ) :
    ∃ N : ℕ, L ≤ N ∧ d ^ 2 < N ∧
      ∀ t : ℕ → ℤ, NearestSupport N d t →
      1 < levelSign d 1 * (DP d (fun i => (t i : ℝ))).eval ((t 1 : ℝ) + 1) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (first_neighbor_fails hd)
  obtain ⟨N, hN, _, p, hp, lo, hi⟩ := first_extremum_approximations hd (max (max M L) (d ^ 2 + 1))
  have e : extremum d 1 = (1 - cos (π / d)) / 2 := by simp [extremum]
  exact ⟨N, by omega, by omega, hM N (by omega) p hp (by rwa [e]) (by rwa [e])⟩

end
end ApproxDegOr.Nearest
