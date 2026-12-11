import ApproxDegOr.Rounding.KMain

set_option linter.style.header false

/-!
# Existence of a certifying rounding (`exists_certifying_rounding`)

The finite-argmin step discharging `main_certifies`' one-flip minimality
hypothesis: the roundings of the Chebyshev targets form a finite nonempty
family (parametrized by `c : Fin (d+1) → Bool`, floor vs. ceil per interior
node), a `Bval`-minimizer over the family exists, a global minimizer is in
particular one-flip minimal (the flip `⌊s_k⌋ + ⌈s_k⌉ - t_k` is the *other*
rounding of the same target), and so it certifies.  Hence: **for every
`d ≥ 3` and integer `N ≥ (39/10)d², there exists a rounding of the Chebyshev
nodes with `|D_P(z)| ≤ 1` on all of `[0, N]`** — `conj:rounding`'s
mechanism, unconditionally, at the `3.9d²` threshold.
-/

namespace ApproxDegOr

open Real Finset Polynomial

/-- `DP` only reads its node function on `range (d+1)`. -/
lemma DP_congr {d : ℕ} {f g : ℕ → ℝ} (h : ∀ i ∈ Finset.range (d + 1), f i = g i) :
    DP d f = DP d g := by
  rw [DP, DP, Lagrange.interpolate_apply, Lagrange.interpolate_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1
  rw [Lagrange.basis, Lagrange.basis]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [h i hi, h j (Finset.mem_of_mem_erase hj)]

/-- `Bval` only reads its node function on `range (d+1)`. -/
lemma Bval_congr {d : ℕ} {f g : ℕ → ℝ} (x : ℝ)
    (h : ∀ i ∈ Finset.range (d + 1), f i = g i) :
    Bval d f x = Bval d g x := by
  rw [Bval, Bval, DP_congr h]

/-- **A certifying rounding exists** at every `d ≥ 3`, `N ≥ (39/10)d²`:
some floor/ceil rounding `t` of the Chebyshev targets (with exact endpoints)
satisfies `|D_P(z)| ≤ 1` for every integer `z ∈ [0, N]`. -/
theorem exists_certifying_rounding {d : ℕ} {N : ℤ} (hd : 3 ≤ d)
    (hNreg : 39 / 10 * (d : ℝ) ^ 2 ≤ (N : ℝ)) :
    ∃ t : ℕ → ℤ, t 0 = 0 ∧ t d = N ∧
      (∀ k, 0 < k → k < d →
        t k = ⌊(N : ℝ) * Real.sin (k * Real.pi / (2 * d)) ^ 2⌋ ∨
        t k = ⌈(N : ℝ) * Real.sin (k * Real.pi / (2 * d)) ^ 2⌉) ∧
      ∀ z : ℤ, 0 ≤ z → z ≤ N → |(DP d (fun i => (t i : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1 := by
  set s : ℕ → ℝ := fun k => (N : ℝ) * Real.sin (k * Real.pi / (2 * d)) ^ 2 with hsdef
  set T : (Fin (d + 1) → Bool) → ℕ → ℤ := fun c k =>
    if k = 0 then 0 else if k = d then N else
      if h : k < d + 1 then (if c ⟨k, h⟩ then ⌊s k⌋ else ⌈s k⌉) else N with hTdef
  obtain ⟨cmin, -, hcmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (d + 1) → Bool))
    (fun c => Bval d (fun i => ((T c i : ℤ) : ℝ)) ((N + 1 : ℤ) : ℝ)) Finset.univ_nonempty
  have hT0 : ∀ c, T c 0 = 0 := fun c => by
    simp [hTdef]
  have hTd : ∀ c, T c d = N := fun c => by
    simp [hTdef, show d ≠ 0 from by omega]
  have hTint : ∀ (c : Fin (d + 1) → Bool) (k : ℕ) (hklt : k < d + 1), 0 < k → k < d →
      T c k = if c ⟨k, hklt⟩ then ⌊s k⌋ else ⌈s k⌉ := by
    intro c k hklt hk0 hkd
    simp only [hTdef]
    rw [if_neg (by omega), if_neg (by omega), dif_pos hklt]
  have hround : ∀ k, 0 < k → k < d → T cmin k = ⌊s k⌋ ∨ T cmin k = ⌈s k⌉ := by
    intro k hk0 hkd
    have hklt : k < d + 1 := by omega
    rw [hTint cmin k hklt hk0 hkd]
    cases cmin ⟨k, hklt⟩ <;> simp
  have hadjmin : ∀ k, 0 < k → k < d →
      Bval d (fun i => (T cmin i : ℝ)) ((N + 1 : ℤ) : ℝ) ≤
        Bval d (fun i => ((if i = k then ⌊s k⌋ + ⌈s k⌉ - T cmin k else T cmin i : ℤ) : ℝ))
          ((N + 1 : ℤ) : ℝ) := by
    intro k hk0 hkd
    have hklt : k < d + 1 := by omega
    set c' : Fin (d + 1) → Bool :=
      Function.update cmin ⟨k, hklt⟩ (! cmin ⟨k, hklt⟩) with hc'def
    have hagree : ∀ i ∈ Finset.range (d + 1),
        ((if i = k then ⌊s k⌋ + ⌈s k⌉ - T cmin k else T cmin i : ℤ) : ℝ)
          = ((T c' i : ℤ) : ℝ) := by
      intro i hi
      have hi' : i < d + 1 := Finset.mem_range.mp hi
      congr 1
      by_cases hik : i = k
      · subst hik
        rw [if_pos rfl, hTint cmin i hi' hk0 hkd, hTint c' i hi' hk0 hkd]
        have hupd : c' ⟨i, hi'⟩ = ! cmin ⟨i, hi'⟩ := by
          rw [hc'def, Function.update_apply, if_pos rfl]
        rw [hupd]
        cases cmin ⟨i, hi'⟩ <;> simp
      · rw [if_neg hik]
        by_cases hi0 : i = 0
        · subst hi0
          rw [hT0, hT0]
        by_cases hid : i = d
        · subst hid
          rw [hTd, hTd]
        · have hi0' : 0 < i := by omega
          have hid' : i < d := by omega
          rw [hTint cmin i hi' hi0' hid', hTint c' i hi' hi0' hid']
          have hupd : c' ⟨i, hi'⟩ = cmin ⟨i, hi'⟩ := by
            rw [hc'def, Function.update_apply, if_neg (by
              intro hcon
              exact hik (by simpa using congrArg Fin.val hcon))]
          rw [hupd]
    have hBeq : Bval d
          (fun i => ((if i = k then ⌊s k⌋ + ⌈s k⌉ - T cmin k else T cmin i : ℤ) : ℝ))
          ((N + 1 : ℤ) : ℝ)
        = Bval d (fun i => ((T c' i : ℤ) : ℝ)) ((N + 1 : ℤ) : ℝ) :=
      Bval_congr _ hagree
    rw [hBeq]
    exact hcmin c' (Finset.mem_univ _)
  have hcert := main_certifies (t := T cmin) (n := N + 1) (s := s)
    (fun k => by rw [hTd cmin]) hd (by rw [hTd cmin]; exact hNreg) (hT0 cmin)
    hround (by rw [hTd cmin]; omega) hadjmin
  exact ⟨T cmin, hT0 cmin, hTd cmin, hround,
    fun z hz0 hzN => hcert z hz0 (by rw [hTd cmin]; exact hzN)⟩

end ApproxDegOr
