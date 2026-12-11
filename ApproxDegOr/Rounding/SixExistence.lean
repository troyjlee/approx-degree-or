import ApproxDegOr.Rounding.SixCase

set_option linter.style.header false

/-!
# Degree six: existence of a certifying rounding (`prop:dsix`)

`SixCase.lean` proved that a symmetric rounding meeting the two trapping
conditions certifies.  Here we construct one, following the paper: the centre
offset `M₀` and the inner offset `A₂` are pinned outright, and the outer
offset `A₁` comes from an interval tiling.

Write `a = A₂² − M₀²`, `b = N² − M₀²`, `W = a + b + M₀² − A₁²` and
`KK = ab`.  Unwinding the definitions of `SixCase`,

* the two `A₁`-conditions at `A₁` are
  `ψ(A₁) ≤ 0` and `ψ(A₁ − 2) ≥ 0`, where `ψ(A) := W(A)² − 4(A+1)W(A) − KK`
  (`Ltsix_upper`, `Ltsix_lower`);
* the two `A₂`-conditions are `P∓ ⋚ 0` for
  `P± = W² − W(b ∓ 4A₂ − 4) + KK` (`Lsix_left`, `Lsix_right`).

**The tiling.**  The upper condition at `A₁` and the lower condition at
`A₁ + 2` are the *same* expression `ψ(A₁)` with opposite required signs
(`Ltsix_lower` is `ψ(A₁−2) ≥ 0`), so consecutive tiles share an endpoint and
tile the half-line: the least admissible `A₁` in its residue class works
(`six_tiling`, by minimal counterexample as at `d = 4`).

**The inner conditions.**  `A₂` is the class point nearest `N/2`, rounding
down at ties — explicitly `A₂ = N − 2⌊(N+2)/4⌋`.  Then `2A₂ ≥ N − 2`, and the
right inequality holds for *every* `A₁` because the quadratic `P₊` in `W` has
nonpositive discriminant (`six_right`); this is the paper's factorisation
`(H+1)(H − 1 − 2a₂) ≤ 0`.
-/

namespace ApproxDegOr

open Real Finset Polynomial

/-! ## Unwinding the two trapping conditions -/

variable {R : Type*} [CommRing R]

/-- The `A₁`-conditions in the paper's `W`-form.  `L̃((A₁+2)²) ≥ 0` is
`ψ(A₁) ≤ 0`. -/
lemma Ltsix_upper (N A1 A2 M0 : R) :
    Ltsix N A1 A2 M0 ((A1 + 2) ^ 2)
      = -(Wsix N A1 A2 M0 ^ 2 - 4 * (A1 + 1) * Wsix N A1 A2 M0
          - (A2 ^ 2 - M0 ^ 2) * (N ^ 2 - M0 ^ 2)) := by
  simp only [Ltsix, Wsix, Numsix]
  ring

/-- `L̃((A₁−2)²) ≤ 0` is `ψ(A₁−2) ≥ 0` — the *same* expression as the upper
condition one tile down, which is why the tiles share endpoints. -/
lemma Ltsix_lower (N A1 A2 M0 : R) :
    Ltsix N A1 A2 M0 ((A1 - 2) ^ 2)
      = -(Wsix N A1 A2 M0 ^ 2 + 4 * (A1 - 1) * Wsix N A1 A2 M0
          - (A2 ^ 2 - M0 ^ 2) * (N ^ 2 - M0 ^ 2)) := by
  simp only [Ltsix, Wsix, Numsix]
  ring

/-- The inner (`A₂`) conditions, in `W`-form. -/
lemma Lsix_left (N A1 A2 M0 : R) :
    Lsix N A1 A2 M0 ((A2 - 2) ^ 2)
      = Wsix N A1 A2 M0 ^ 2 - Wsix N A1 A2 M0 * (N ^ 2 - M0 ^ 2 + 4 * A2 - 4)
        + (A2 ^ 2 - M0 ^ 2) * (N ^ 2 - M0 ^ 2) := by
  simp only [Lsix, Wsix, Numsix]
  ring

lemma Lsix_right (N A1 A2 M0 : R) :
    Lsix N A1 A2 M0 ((A2 + 2) ^ 2)
      = Wsix N A1 A2 M0 ^ 2 - Wsix N A1 A2 M0 * (N ^ 2 - M0 ^ 2 - 4 * A2 - 4)
        + (A2 ^ 2 - M0 ^ 2) * (N ^ 2 - M0 ^ 2) := by
  simp only [Lsix, Wsix, Numsix]
  ring

/-! ## The inner offset -/

/-- **The `A₂`-conditions' right inequality holds for every `A₁`.**  `P₊` is a
quadratic in `W` whose discriminant `(b − 4A₂ − 4)² − 4ab` is nonpositive as
soon as `2A₂ ≥ N − 2` — the paper's factor `(H+1)(H − 1 − 2a₂) ≤ 0`. -/
lemma six_right {N A2 M0 W : ℤ} (hN : 6 ≤ N) (hM0 : M0 = 0 ∨ M0 = 1)
    (hpar : ∃ k : ℤ, M0 = N - 2 * k)
    (hA2lo : N - 2 ≤ 2 * A2) (hA2hi : 2 * A2 ≤ N + 2) (hA2M : M0 < A2) :
    0 ≤ W ^ 2 - W * (N ^ 2 - M0 ^ 2 - 4 * A2 - 4)
      + (A2 ^ 2 - M0 ^ 2) * (N ^ 2 - M0 ^ 2) := by
  obtain ⟨k, hk⟩ := hpar
  have hdisc : (N ^ 2 - M0 ^ 2 - 4 * A2 - 4) ^ 2
      ≤ 4 * ((A2 ^ 2 - M0 ^ 2) * (N ^ 2 - M0 ^ 2)) := by
    rcases hM0 with rfl | rfl
    · -- `M₀ = 0`: the discriminant factors, and `2A₂ ≥ N − 2` kills the first factor
      have hfac : (N ^ 2 - 0 ^ 2 - 4 * A2 - 4) ^ 2 - 4 * ((A2 ^ 2 - 0 ^ 2) * (N ^ 2 - 0 ^ 2))
          = -(((N + 2) * (2 * A2 - (N - 2))) * (N ^ 2 - 4 * A2 - 4 + 2 * A2 * N)) := by ring
      have h1 : 0 ≤ (N + 2) * (2 * A2 - (N - 2)) := mul_nonneg (by omega) (by omega)
      have h2 : 0 ≤ N ^ 2 - 4 * A2 - 4 + 2 * A2 * N := by nlinarith
      nlinarith [hfac, mul_nonneg h1 h2]
    · -- `M₀ = 1`: `N` is odd, so `2A₂ = N ∓ 1`; both cases are one-variable
      have hodd : 2 * A2 = N - 1 ∨ 2 * A2 = N + 1 := by omega
      rcases hodd with h | h
      · have hsq : 4 * A2 ^ 2 = (N - 1) ^ 2 := by nlinarith [h]
        have hpos : 0 ≤ (N ^ 2 - 2 * N - 3) * (2 * N + 2) :=
          mul_nonneg (by nlinarith) (by omega)
        nlinarith [hsq, hpos, h]
      · have hsq : 4 * A2 ^ 2 = (N + 1) ^ 2 := by nlinarith [h]
        have hpos : 0 ≤ 6 * N ^ 3 + 6 * N ^ 2 - 30 * N - 46 := by nlinarith
        nlinarith [hsq, hpos, h]
  nlinarith [sq_nonneg (2 * W - (N ^ 2 - M0 ^ 2 - 4 * A2 - 4)), hdisc]

/-! ## The tiling -/

/-- `ψ(A) = W(A)² − 4(A+1)W(A) − ab`, the expression whose sign decides both
the upper condition at `A` and the lower condition at `A + 2`. -/
def psiSix (N A2 M0 A : ℤ) : ℤ :=
  Wsix N A A2 M0 ^ 2 - 4 * (A + 1) * Wsix N A A2 M0
    - (A2 ^ 2 - M0 ^ 2) * (N ^ 2 - M0 ^ 2)

/-- **The tiles share endpoints.**  `ψ(A − 2)` is the lower condition at `A`. -/
lemma psiSix_shift (N A2 M0 A : ℤ) :
    psiSix N A2 M0 (A - 2)
      = Wsix N A A2 M0 ^ 2 + 4 * (A - 1) * Wsix N A A2 M0
        - (A2 ^ 2 - M0 ^ 2) * (N ^ 2 - M0 ^ 2) := by
  simp only [psiSix, Wsix]
  ring

/-- **The tiling.**  Some `A₁` in the residue class of `N` satisfies both
`A₁`-conditions: take the least one whose tile has started. -/
lemma six_tiling {N A2 M0 : ℤ} (hN : 6 ≤ N) (hM0 : M0 = 0 ∨ M0 = 1)
    (hA2M : M0 + 2 ≤ A2) (hA2N : A2 + 2 ≤ N) (hpar : ∃ k : ℤ, M0 = N - 2 * k) :
    ∃ A1 : ℤ, M0 + 2 ≤ A1 ∧ A1 ≤ N ∧ (∃ k : ℤ, A1 = N - 2 * k) ∧
      psiSix N A2 M0 A1 ≤ 0 ∧ 0 ≤ psiSix N A2 M0 (A1 - 2) := by
  classical
  obtain ⟨kM0, hkM0⟩ := hpar
  have hM01 : 0 ≤ M0 ∧ M0 ≤ 1 := by rcases hM0 with rfl | rfl <;> omega
  set a : ℤ := A2 ^ 2 - M0 ^ 2 with hadef
  set b : ℤ := N ^ 2 - M0 ^ 2 with hbdef
  have ha3 : 3 ≤ a := by rw [hadef]; nlinarith [hM01.1, hM01.2]
  have hb24 : 24 ≤ b := by rw [hbdef]; nlinarith [hM01.1, hM01.2]
  have hab : a < b := by rw [hadef, hbdef]; nlinarith
  have hW : ∀ A : ℤ, Wsix N A A2 M0 = a + b + M0 ^ 2 - A ^ 2 := by
    intro A; simp only [Wsix, hadef, hbdef]; ring
  have hbig : psiSix N A2 M0 N ≤ 0 := by
    simp only [psiSix, hW]
    have hWN : a + b + M0 ^ 2 - N ^ 2 = a := by rw [hbdef]; ring
    rw [hWN]
    nlinarith [ha3, hb24, hab, hM01.1, hM01.2]
  have hsmall : 0 < psiSix N A2 M0 M0 := by
    simp only [psiSix, hW]
    have hWM : a + b + M0 ^ 2 - M0 ^ 2 = a + b := by ring
    rw [hWM]
    nlinarith [ha3, hb24, hab, hM01.1, hM01.2]
  have hex : ∃ j : ℕ, psiSix N A2 M0 (M0 + 2 * (j : ℤ)) ≤ 0 := by
    refine ⟨((N - M0) / 2).toNat, ?_⟩
    have hc : ((((N - M0) / 2).toNat : ℕ) : ℤ) = (N - M0) / 2 :=
      Int.toNat_of_nonneg (by omega)
    rw [hc, show M0 + 2 * ((N - M0) / 2) = N from by omega]
    exact hbig
  set j0 := Nat.find hex with hj0def
  have hspec : psiSix N A2 M0 (M0 + 2 * (j0 : ℤ)) ≤ 0 := Nat.find_spec hex
  have hj0pos : 1 ≤ j0 := by
    rcases Nat.eq_zero_or_pos j0 with h | h
    · exfalso
      rw [h] at hspec
      norm_num at hspec
      linarith [hsmall]
    · omega
  have hprev : ¬ psiSix N A2 M0 (M0 + 2 * (((j0 - 1 : ℕ)) : ℤ)) ≤ 0 :=
    Nat.find_min hex (by omega)
  have hcast : (((j0 - 1 : ℕ) : ℕ) : ℤ) = (j0 : ℤ) - 1 := by
    have h1 : (1 : ℕ) ≤ j0 := hj0pos
    push_cast [Nat.cast_sub h1]
    ring
  rw [hcast] at hprev
  have hle : j0 ≤ ((N - M0) / 2).toNat := Nat.find_min' hex (by
    have hc : ((((N - M0) / 2).toNat : ℕ) : ℤ) = (N - M0) / 2 :=
      Int.toNat_of_nonneg (by omega)
    rw [hc, show M0 + 2 * ((N - M0) / 2) = N from by omega]
    exact hbig)
  have hj0le : (j0 : ℤ) ≤ (N - M0) / 2 := by
    have hc : ((((N - M0) / 2).toNat : ℕ) : ℤ) = (N - M0) / 2 :=
      Int.toNat_of_nonneg (by omega)
    rw [← hc]; exact_mod_cast hle
  have hj0pos' : (1 : ℤ) ≤ (j0 : ℤ) := by exact_mod_cast hj0pos
  refine ⟨M0 + 2 * (j0 : ℤ), by omega, by omega, ⟨kM0 - (j0 : ℤ), by omega⟩, hspec, ?_⟩
  have h := not_le.mp hprev
  have he : M0 + 2 * ((j0 : ℤ) - 1) = M0 + 2 * (j0 : ℤ) - 2 := by ring
  rw [he] at h
  linarith

/-! ## Towards the inner left inequality (`prop:estsix`) -/

/-- **The inner left condition, expanded about `W = 2a`.**  With
`t = W − 2a`, `D = 4a − b` and `E = 4A₂ − 4 − D`,
`P₋ = t² − tE − a(E + 4A₂ − 4)`, so `P₋ ≤ 0` is exactly
`t² ≤ tE + a(E + 4A₂ − 4)`.  The constant term has size `aN ≍ N³` while `t`
has size `N`, which is the room the condition has to spare. -/
lemma Lsix_left_expand (N A1 A2 M0 : ℤ) :
    Lsix N A1 A2 M0 ((A2 - 2) ^ 2)
      = (Wsix N A1 A2 M0 - 2 * (A2 ^ 2 - M0 ^ 2)) ^ 2
        - (Wsix N A1 A2 M0 - 2 * (A2 ^ 2 - M0 ^ 2))
          * (4 * A2 - 4 - (4 * (A2 ^ 2 - M0 ^ 2) - (N ^ 2 - M0 ^ 2)))
        - (A2 ^ 2 - M0 ^ 2)
          * ((4 * A2 - 4 - (4 * (A2 ^ 2 - M0 ^ 2) - (N ^ 2 - M0 ^ 2))) + 4 * A2 - 4) := by
  simp only [Lsix, Wsix, Numsix]
  ring

/-- **The inner left condition follows from a localisation of `W`.**  If
`|t| ≤ K` and `K² + KE ≤ a(E + 4A₂ − 4)`, then `P₋ ≤ 0`. -/
lemma six_left_of_bound {N A1 A2 M0 K : ℤ}
    (hE : 0 ≤ 4 * A2 - 4 - (4 * (A2 ^ 2 - M0 ^ 2) - (N ^ 2 - M0 ^ 2)))
    (hK : |Wsix N A1 A2 M0 - 2 * (A2 ^ 2 - M0 ^ 2)| ≤ K)
    (hbound : K ^ 2 + K * (4 * A2 - 4 - (4 * (A2 ^ 2 - M0 ^ 2) - (N ^ 2 - M0 ^ 2)))
      ≤ (A2 ^ 2 - M0 ^ 2)
        * ((4 * A2 - 4 - (4 * (A2 ^ 2 - M0 ^ 2) - (N ^ 2 - M0 ^ 2))) + 4 * A2 - 4)) :
    Lsix N A1 A2 M0 ((A2 - 2) ^ 2) ≤ 0 := by
  rw [Lsix_left_expand]
  set t : ℤ := Wsix N A1 A2 M0 - 2 * (A2 ^ 2 - M0 ^ 2) with htdef
  set E : ℤ := 4 * A2 - 4 - (4 * (A2 ^ 2 - M0 ^ 2) - (N ^ 2 - M0 ^ 2)) with hEdef
  rw [abs_le] at hK
  have ht2 : t ^ 2 ≤ K ^ 2 := by nlinarith [hK.1, hK.2]
  have htE : -(t * E) ≤ K * E := by nlinarith [hK.1, hE]
  linarith

/-- Variant of `six_left_of_bound` bounding `4t` instead of `t`, so the
per-class constants stay integral. -/
lemma six_left_of_bound4 {N A1 A2 M0 K : ℤ}
    (hE : 0 ≤ 4 * A2 - 4 - (4 * (A2 ^ 2 - M0 ^ 2) - (N ^ 2 - M0 ^ 2)))
    (hK : |4 * (Wsix N A1 A2 M0 - 2 * (A2 ^ 2 - M0 ^ 2))| ≤ K)
    (hbound : K ^ 2 + 4 * K * (4 * A2 - 4 - (4 * (A2 ^ 2 - M0 ^ 2) - (N ^ 2 - M0 ^ 2)))
      ≤ 16 * ((A2 ^ 2 - M0 ^ 2)
          * ((4 * A2 - 4 - (4 * (A2 ^ 2 - M0 ^ 2) - (N ^ 2 - M0 ^ 2))) + 4 * A2 - 4))) :
    Lsix N A1 A2 M0 ((A2 - 2) ^ 2) ≤ 0 := by
  rw [Lsix_left_expand]
  set t : ℤ := Wsix N A1 A2 M0 - 2 * (A2 ^ 2 - M0 ^ 2) with htdef
  set E : ℤ := 4 * A2 - 4 - (4 * (A2 ^ 2 - M0 ^ 2) - (N ^ 2 - M0 ^ 2)) with hEdef
  rw [abs_le] at hK
  have ht2 : (4 * t) ^ 2 ≤ K ^ 2 := by nlinarith [hK.1, hK.2]
  have htE : -(4 * (4 * t) * E) ≤ 4 * K * E := by
    nlinarith [mul_nonneg hE (by linarith [hK.1] : (0 : ℤ) ≤ K + 4 * t)]
  linarith

/-! ## Legality: every admissible `A₁` is a floor/ceil rounding of `g₁`

The two tiling signs localise `A₁` to the open window `(G − 2, G + 2)` around
`G = √3·N/2` — which is simultaneously the legality statement of the paper
(the tiling's `A₁` is a genuine rounding of the Chebyshev target) and the
localisation that the inner left inequality (`prop:estsix`) consumes.  `G`
enters only through `4G² = 3N²`; the two comparison-point evaluations are
*pure ring identities* (the paper's `ℚ(√3)` computations). -/

set_option maxHeartbeats 1600000 in
-- Quartic `nlinarith`/`linarith` certificates over six atoms need headroom.
/-- **The window from below.**  If `A₁ ≤ G − 2` then `W` still exceeds the
tile's upper root, so `ψ(A₁) > 0`: the tile has not started. -/
lemma legal_gt {N A1 a b W G : ℝ} (hN : 6 ≤ N) (hG : 4 * G ^ 2 = 3 * N ^ 2)
    (hGpos : 0 < G) (ha : 0 < a) (hbN : b ≤ N ^ 2) (hA1 : 2 ≤ A1)
    (hWdef : W = a + N ^ 2 - A1 ^ 2)
    (hpsi : W ^ 2 - 4 * (A1 + 1) * W - a * b ≤ 0) :
    G - 2 < A1 := by
  by_contra hcon
  rw [not_lt] at hcon
  have hN2 : 36 ≤ N ^ 2 := by nlinarith
  have hG5 : 5 ≤ G := by nlinarith
  -- `W` is at least the comparison point `X̃ = a + N²/4 + 4G − 4`
  have hsq : A1 ^ 2 ≤ G ^ 2 - 4 * G + 4 := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ G - 2 - A1)
      (by linarith : (0 : ℝ) ≤ G - 2 + A1)]
  have hXle : a + N ^ 2 / 4 + 4 * G - 4 ≤ W := by
    rw [hWdef]; linarith [hG]
  have hXpos : 0 < a + N ^ 2 / 4 + 4 * G - 4 := by linarith
  have hWpos : (0 : ℝ) ≤ W := by linarith
  -- widen the linear coefficient from `4(A₁+1)` to `4(G−1)`
  have hstep1 : W ^ 2 - 4 * (G - 1) * W - a * b ≤ W ^ 2 - 4 * (A1 + 1) * W - a * b := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ G - 2 - A1) hWpos]
  -- slide down to the comparison point (which is past the vertex `2(G−1)`)
  have hstep2 : (a + N ^ 2 / 4 + 4 * G - 4) ^ 2
        - 4 * (G - 1) * (a + N ^ 2 / 4 + 4 * G - 4) - a * b
      ≤ W ^ 2 - 4 * (G - 1) * W - a * b := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ W - (a + N ^ 2 / 4 + 4 * G - 4))
      (by linarith : (0 : ℝ) ≤ W + (a + N ^ 2 / 4 + 4 * G - 4) - 4 * (G - 1))]
  -- the exact identity: every term nonnegative, the last positive
  have hid : (a + N ^ 2 / 4 + 4 * G - 4) ^ 2
        - 4 * (G - 1) * (a + N ^ 2 / 4 + 4 * G - 4) - a * b
      = (4 * a - N ^ 2) ^ 2 / 16 + a * (N ^ 2 - b) + (G - 1) * (4 * a + N ^ 2) := by
    ring
  linarith [hstep1, hstep2, hid, sq_nonneg (4 * a - N ^ 2),
    mul_nonneg ha.le (by linarith : (0 : ℝ) ≤ N ^ 2 - b),
    mul_pos (by linarith : (0 : ℝ) < G - 1) (by nlinarith : (0 : ℝ) < 4 * a + N ^ 2)]

set_option maxHeartbeats 1600000 in
-- Quartic `nlinarith`/`linarith` certificates over six atoms need headroom.
/-- **The window from above.**  If `A₁ ≥ G + 2` then `W(A₁ − 2)` is already
below the next tile's lower root, so `ψ(A₁ − 2) < 0`: the previous tile has
already ended. -/
lemma legal_lt {N A1 a b W G : ℝ} (hN : 6 ≤ N) (hG : 4 * G ^ 2 = 3 * N ^ 2)
    (hGpos : 0 < G) (ha : 0 < a) (_hb : 0 < b) (hbN1 : N ^ 2 - b ≤ 1)
    (ha4 : 4 * a ≤ (N + 2) ^ 2) (haN : N ^ 2 - 4 * a ≤ 4 * N) (_hA1 : 2 ≤ A1)
    (hWpos : 0 < W) (hWdef : W = a + N ^ 2 - A1 ^ 2)
    (hpsi2 : 0 ≤ (W + 4 * A1 - 4) ^ 2 - 4 * (A1 - 1) * (W + 4 * A1 - 4) - a * b) :
    A1 < G + 2 := by
  by_contra hcon
  rw [not_lt] at hcon
  have hW2pos : 0 < W + 4 * A1 - 4 := by linarith [_hA1, hWpos]
  -- `W(A₁−2)` is at most the comparison point `Z = a + N²/4`
  have hsq : G ^ 2 ≤ A1 ^ 2 - 4 * A1 + 4 := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A1 - 2 - G)
      (by linarith : (0 : ℝ) ≤ A1 - 2 + G)]
  have hW2le : W + 4 * A1 - 4 ≤ a + N ^ 2 / 4 := by
    rw [hWdef]; linarith [hG]
  have hG86 : 86 * N ≤ 100 * G := by
    nlinarith [sq_nonneg (100 * G - 86 * N), sq_nonneg N]
  -- the comparison value is negative: the exact identity plus size bounds
  have hZneg : (a + N ^ 2 / 4) ^ 2 - 4 * (G + 1) * (a + N ^ 2 / 4) - a * b < 0 := by
    have hid : (a + N ^ 2 / 4) ^ 2 - 4 * (G + 1) * (a + N ^ 2 / 4) - a * b
        = (4 * a - N ^ 2) ^ 2 / 16 + a * (N ^ 2 - b) - (G + 1) * (4 * a + N ^ 2) := by
      ring
    rw [hid]
    have h1 : (4 * a - N ^ 2) ^ 2 ≤ (4 * N + 4) ^ 2 := by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * N + 4 - (4 * a - N ^ 2))
        (by linarith : (0 : ℝ) ≤ 4 * N + 4 + (4 * a - N ^ 2))]
    have h2 : a * (N ^ 2 - b) ≤ a := by
      linarith [mul_nonneg ha.le (by linarith : (0 : ℝ) ≤ 1 - (N ^ 2 - b))]
    have h3 : 86 * N * N ^ 2 ≤ 100 * ((G + 1) * (4 * a + N ^ 2)) := by
      nlinarith [mul_le_mul_of_nonneg_right hG86 (by positivity : (0 : ℝ) ≤ N ^ 2),
        mul_pos hGpos ha]
    linarith [h1, h2, h3, mul_nonneg (mul_nonneg
      (by linarith : (0 : ℝ) ≤ N - 6) (by linarith : (0 : ℝ) ≤ N)) (by linarith : (0 : ℝ) ≤ N),
      mul_nonneg (by linarith : (0 : ℝ) ≤ N - 6) (by linarith : (0 : ℝ) ≤ N)]
  -- convexity: negative at both `0⁺` and `Z`, hence on all of `(0, Z]`
  have hq : (W + 4 * A1 - 4) ^ 2 - 4 * (G + 1) * (W + 4 * A1 - 4) - a * b < 0 := by
    rcases le_or_gt (4 * (G + 1)) ((W + 4 * A1 - 4) + (a + N ^ 2 / 4)) with hc | hc
    · linarith [hZneg, mul_nonneg (by linarith : (0 : ℝ) ≤ (a + N ^ 2 / 4) - (W + 4 * A1 - 4))
        (by linarith : (0 : ℝ) ≤ (W + 4 * A1 - 4) + (a + N ^ 2 / 4) - 4 * (G + 1))]
    · linarith [mul_pos hW2pos
        (by nlinarith [ha, sq_nonneg N] : (0 : ℝ) < 4 * (G + 1) - (W + 4 * A1 - 4)),
        mul_pos ha _hb]
  -- shrink the linear coefficient back to `4(A₁−1)` and contradict
  have hstep1 : (W + 4 * A1 - 4) ^ 2 - 4 * (A1 - 1) * (W + 4 * A1 - 4) - a * b
      ≤ (W + 4 * A1 - 4) ^ 2 - 4 * (G + 1) * (W + 4 * A1 - 4) - a * b := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A1 - 2 - G) hW2pos.le]
  linarith [hpsi2, hstep1, hq]

set_option maxHeartbeats 1600000 in
-- The square-comparison steps mix `√3` with cast integers.
/-- The real legality window, from its integer form.  Shared by the tiling
route and the finite table. -/
lemma window_of_legal {N A1 : ℤ} (hN : 6 ≤ N) (hA1 : 2 ≤ A1)
    (h1 : 4 * (A1 - 2) ^ 2 < 3 * N ^ 2) (h2 : 3 * N ^ 2 < 4 * (A1 + 2) ^ 2) :
    |((A1 : ℤ) : ℝ) - (N : ℝ) * Real.sqrt 3 / 2| < 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hNR : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hA1R : (2 : ℝ) ≤ ((A1 : ℤ) : ℝ) := by exact_mod_cast hA1
  have h1R : 4 * (((A1 : ℤ) : ℝ) - 2) ^ 2 < 3 * (N : ℝ) ^ 2 := by exact_mod_cast h1
  have h2R : 3 * (N : ℝ) ^ 2 < 4 * (((A1 : ℤ) : ℝ) + 2) ^ 2 := by exact_mod_cast h2
  have hGpos : 0 < (N : ℝ) * Real.sqrt 3 / 2 := by positivity
  have hGsq : ((N : ℝ) * Real.sqrt 3 / 2) ^ 2 = 3 * (N : ℝ) ^ 2 / 4 := by
    linear_combination ((N : ℝ) ^ 2 / 4) * h3
  have hup : (N : ℝ) * Real.sqrt 3 / 2 < ((A1 : ℤ) : ℝ) + 2 := by
    by_contra hcon
    rw [not_lt] at hcon
    have hle : (((A1 : ℤ) : ℝ) + 2) ^ 2 ≤ ((N : ℝ) * Real.sqrt 3 / 2) ^ 2 := by
      linarith [mul_nonneg
        (by linarith : (0 : ℝ) ≤ (N : ℝ) * Real.sqrt 3 / 2 - (((A1 : ℤ) : ℝ) + 2))
        (by linarith : (0 : ℝ) ≤ (N : ℝ) * Real.sqrt 3 / 2 + (((A1 : ℤ) : ℝ) + 2))]
    linarith [hle, hGsq, h2R]
  have hdn : ((A1 : ℤ) : ℝ) - 2 < (N : ℝ) * Real.sqrt 3 / 2 := by
    by_contra hcon
    rw [not_lt] at hcon
    have hle : ((N : ℝ) * Real.sqrt 3 / 2) ^ 2 ≤ (((A1 : ℤ) : ℝ) - 2) ^ 2 := by
      linarith [mul_nonneg
        (by linarith : (0 : ℝ) ≤ (((A1 : ℤ) : ℝ) - 2) - (N : ℝ) * Real.sqrt 3 / 2)
        (by linarith : (0 : ℝ) ≤ (((A1 : ℤ) : ℝ) - 2) + (N : ℝ) * Real.sqrt 3 / 2)]
    linarith [hle, hGsq, h1R]
  rw [abs_lt]
  constructor <;> linarith

/-! ## The inner left inequality (`prop:estsix`) -/

set_option maxHeartbeats 1600000 in
-- Four congruence classes, each ending in a one-variable cubic certificate.
/-- **The inner left inequality holds above the threshold.**  For `N ≥ 37`,
the rule's `(M₀, A₂)` and any `A₁` in the legality window satisfy
`L((A₂−2)²) ≤ 0`: by legality `4t = (3N² − 4A₁²) + (N² − 4a)` is `O(N)`,
while the constant term of `P₋` is `≍ N³`. -/
lemma six_left_large {N A1 A2 M0 : ℤ} (hN : 37 ≤ N) (_hA1 : 2 ≤ A1)
    (hcase : M0 = 0 ∧ 2 * A2 = N ∨ M0 = 1 ∧ 2 * A2 = N + 1 ∨
             M0 = 0 ∧ 2 * A2 = N - 2 ∨ M0 = 1 ∧ 2 * A2 = N - 1)
    (hleg1 : 4 * (A1 - 2) ^ 2 < 3 * N ^ 2) (hleg2 : 3 * N ^ 2 < 4 * (A1 + 2) ^ 2) :
    Lsix N A1 A2 M0 ((A2 - 2) ^ 2) ≤ 0 := by
  -- the legality window, in the two-sided linear form
  have hup : 3 * N ^ 2 - 4 * A1 ^ 2 ≤ 16 * A1 + 15 := by nlinarith [hleg2]
  have hlo : 16 - 16 * A1 ≤ 3 * N ^ 2 - 4 * A1 ^ 2 := by nlinarith [hleg1]
  have hA1N : 8 * A1 ≤ 7 * N + 15 := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : (7 * N) ^ 2 ≤ (8 * A1 - 16) ^ 2 := by
      nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ 8 * A1 - 16 - 7 * N)
        (by omega : (0 : ℤ) ≤ 8 * A1 - 16 + 7 * N)]
    nlinarith [hleg1, h1, mul_pos (by omega : (0 : ℤ) < N) (by omega : (0 : ℤ) < N)]
  rcases hcase with ⟨hM0, h2A2⟩ | ⟨hM0, h2A2⟩ | ⟨hM0, h2A2⟩ | ⟨hM0, h2A2⟩ <;> subst hM0
  · -- `N ≡ 0`: `N = 2A₂`, `E = 2N − 4`, `N² − 4a = 0`
    obtain rfl : N = 2 * A2 := by omega
    have hA2 : 19 ≤ A2 := by omega
    have hc1 : (0 : ℤ) ≤ (A2 - 19) * (A2 * A2) :=
      mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
    have hc2 : (0 : ℤ) ≤ (A2 - 19) * A2 := mul_nonneg (by omega) (by omega)
    apply six_left_of_bound4 (K := 28 * A2 + 45)
    · linarith
    · rw [abs_le]
      constructor <;> simp only [Wsix] <;> linarith
    · linarith [hc1, hc2]
  · -- `N ≡ 1`: `N = 2A₂ − 1`, `E = 0`
    obtain rfl : N = 2 * A2 - 1 := by omega
    have hA2 : 19 ≤ A2 := by omega
    have hc1 : (0 : ℤ) ≤ (A2 - 19) * (A2 * A2) :=
      mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
    have hc2 : (0 : ℤ) ≤ (A2 - 19) * A2 := mul_nonneg (by omega) (by omega)
    apply six_left_of_bound4 (K := 32 * A2 + 26)
    · linarith
    · rw [abs_le]
      constructor <;> simp only [Wsix] <;> linarith
    · linarith [hc1, hc2]
  · -- `N ≡ 2`: `N = 2A₂ + 2`, `E = 12A₂`
    obtain rfl : N = 2 * A2 + 2 := by omega
    have hA2 : 18 ≤ A2 := by omega
    have hc1 : (0 : ℤ) ≤ (A2 - 18) * (A2 * A2) :=
      mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
    have hc2 : (0 : ℤ) ≤ (A2 - 18) * A2 := mul_nonneg (by omega) (by omega)
    apply six_left_of_bound4 (K := 36 * A2 + 77)
    · linarith
    · rw [abs_le]
      constructor <;> simp only [Wsix] <;> linarith
    · linarith [hc1, hc2]
  · -- `N ≡ 3`: `N = 2A₂ + 1`, `E = 8A₂`
    obtain rfl : N = 2 * A2 + 1 := by omega
    have hA2 : 18 ≤ A2 := by omega
    have hc1 : (0 : ℤ) ≤ (A2 - 18) * (A2 * A2) :=
      mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
    have hc2 : (0 : ℤ) ≤ (A2 - 18) * A2 := mul_nonneg (by omega) (by omega)
    apply six_left_of_bound4 (K := 32 * A2 + 64)
    · linarith
    · rw [abs_le]
      constructor <;> simp only [Wsix] <;> linarith
    · linarith [hc1, hc2]

/-! ## The bundled construction -/

/-- Everything the `d = 6` construction provides at one `N`: the hypotheses of
`six_certifies`, the `t₂`-window, and the legality window for `t₁`. -/
def SixBundle (N t1 t2 t3 : ℤ) : Prop :=
  1 ≤ t1 ∧ t1 < t2 ∧ (2 * t3 - N = 0 ∨ 2 * t3 - N = 1) ∧ 2 * t2 < N ∧
    2 * t3 - N < N - 2 * t2 ∧
    0 < Wsix N (N - 2 * t1) (N - 2 * t2) (2 * t3 - N) ∧
    Lsix N (N - 2 * t1) (N - 2 * t2) (2 * t3 - N) ((N - 2 * t2 - 2) ^ 2) ≤ 0 ∧
    0 ≤ Lsix N (N - 2 * t1) (N - 2 * t2) (2 * t3 - N) ((N - 2 * t2 + 2) ^ 2) ∧
    Ltsix N (N - 2 * t1) (N - 2 * t2) (2 * t3 - N) ((N - 2 * t1 - 2) ^ 2) ≤ 0 ∧
    0 ≤ Ltsix N (N - 2 * t1) (N - 2 * t2) (2 * t3 - N) ((N - 2 * t1 + 2) ^ 2) ∧
    |4 * t2 - N| ≤ 2 ∧
    |((N - 2 * t1 : ℤ) : ℝ) - (N : ℝ) * Real.sqrt 3 / 2| < 2

/-- Build a bundle from purely integer facts: the real legality window comes
from its integer form via `window_of_legal`. -/
lemma six_row {N t1 t2 t3 : ℤ} (hN : 6 ≤ N)
    (h : 1 ≤ t1 ∧ t1 < t2 ∧ (2 * t3 - N = 0 ∨ 2 * t3 - N = 1) ∧ 2 * t2 < N ∧
      2 * t3 - N < N - 2 * t2 ∧
      0 < Wsix N (N - 2 * t1) (N - 2 * t2) (2 * t3 - N) ∧
      Lsix N (N - 2 * t1) (N - 2 * t2) (2 * t3 - N) ((N - 2 * t2 - 2) ^ 2) ≤ 0 ∧
      0 ≤ Lsix N (N - 2 * t1) (N - 2 * t2) (2 * t3 - N) ((N - 2 * t2 + 2) ^ 2) ∧
      Ltsix N (N - 2 * t1) (N - 2 * t2) (2 * t3 - N) ((N - 2 * t1 - 2) ^ 2) ≤ 0 ∧
      0 ≤ Ltsix N (N - 2 * t1) (N - 2 * t2) (2 * t3 - N) ((N - 2 * t1 + 2) ^ 2) ∧
      |4 * t2 - N| ≤ 2 ∧
      4 * (N - 2 * t1 - 2) ^ 2 < 3 * N ^ 2 ∧ 3 * N ^ 2 < 4 * (N - 2 * t1 + 2) ^ 2) :
    SixBundle N t1 t2 t3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    window_of_legal hN (by omega) h12 h13⟩

set_option maxHeartbeats 1600000 in
-- The chain accumulates a large context of quadratic facts.
/-- **The construction above the threshold.**  Given the rule's `(t₂, t₃)` for
one congruence class, the tiling produces a legal `t₁`, and all four trapping
conditions hold. -/
lemma six_corner_of_rule {N t2 t3 : ℤ} (hN : 37 ≤ N)
    (hcase : 2 * t3 - N = 0 ∧ 2 * (N - 2 * t2) = N ∨
             2 * t3 - N = 1 ∧ 2 * (N - 2 * t2) = N + 1 ∨
             2 * t3 - N = 0 ∧ 2 * (N - 2 * t2) = N - 2 ∨
             2 * t3 - N = 1 ∧ 2 * (N - 2 * t2) = N - 1) :
    ∃ t1 : ℤ, SixBundle N t1 t2 t3 := by
  obtain ⟨A2, hA2def⟩ : ∃ A2 : ℤ, A2 = N - 2 * t2 := ⟨_, rfl⟩
  obtain ⟨M0, hM0def⟩ : ∃ M0 : ℤ, M0 = 2 * t3 - N := ⟨_, rfl⟩
  rw [← hA2def, ← hM0def] at hcase
  have hM01 : M0 = 0 ∨ M0 = 1 := by omega
  have hA2lo : N - 2 ≤ 2 * A2 := by omega
  have hA2hi : 2 * A2 ≤ N + 2 := by omega
  have hA2M : M0 < A2 := by omega
  have hpar : ∃ k : ℤ, M0 = N - 2 * k := ⟨N - t3, by omega⟩
  -- the tiling
  obtain ⟨A1, hA1lo, hA1N, ⟨k1, hk1⟩, hψup, hψlo⟩ :=
    six_tiling (N := N) (A2 := A2) (M0 := M0) (by omega) hM01 (by omega) (by omega) hpar
  have hA1ge2 : 2 ≤ A1 := by omega
  -- integer size facts
  have haZ : 0 < A2 ^ 2 - M0 ^ 2 := by
    linarith [mul_pos (by omega : (0 : ℤ) < A2 - M0) (by omega : (0 : ℤ) < A2 + M0)]
  have hbZ : 0 < N ^ 2 - M0 ^ 2 := by
    linarith [mul_pos (by omega : (0 : ℤ) < N - M0) (by omega : (0 : ℤ) < N + M0)]
  have ha4Z : 4 * (A2 ^ 2 - M0 ^ 2) ≤ (N + 2) ^ 2 := by
    linarith [mul_nonneg (by omega : (0 : ℤ) ≤ N + 2 - 2 * A2)
      (by omega : (0 : ℤ) ≤ N + 2 + 2 * A2), sq_nonneg M0]
  have haNZ : N ^ 2 - 4 * (A2 ^ 2 - M0 ^ 2) ≤ 4 * N := by
    linarith [mul_nonneg (by omega : (0 : ℤ) ≤ 2 * A2 - (N - 2))
      (by omega : (0 : ℤ) ≤ 2 * A2 + (N - 2)),
      mul_nonneg (by omega : (0 : ℤ) ≤ 1 - M0) (by omega : (0 : ℤ) ≤ 1 + M0)]
  have hM0sq : M0 ^ 2 ≤ 1 := by rcases hM01 with rfl | rfl <;> norm_num
  have hWZ : 0 < Wsix N A1 A2 M0 := by
    simp only [Wsix]
    linarith [haZ, mul_nonneg (by omega : (0 : ℤ) ≤ N - A1) (by omega : (0 : ℤ) ≤ N + A1)]
  -- the real legality window
  have h3s : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hNRpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < N)
  have hNR6 : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : (6 : ℤ) ≤ N)
  have hG : 4 * ((N : ℝ) * Real.sqrt 3 / 2) ^ 2 = 3 * (N : ℝ) ^ 2 := by
    linear_combination (N : ℝ) ^ 2 * h3s
  have hGpos : 0 < (N : ℝ) * Real.sqrt 3 / 2 := div_pos (mul_pos hNRpos h3pos) two_pos
  have haR : (0 : ℝ) < (A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2 := by exact_mod_cast haZ
  have hbR : (0 : ℝ) < (N : ℝ) ^ 2 - (M0 : ℝ) ^ 2 := by exact_mod_cast hbZ
  have hbNR : (N : ℝ) ^ 2 - (M0 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (M0 : ℝ) ^ 2 := sq_nonneg _
    linarith
  have hbN1R : (N : ℝ) ^ 2 - ((N : ℝ) ^ 2 - (M0 : ℝ) ^ 2) ≤ 1 := by
    have : (M0 : ℝ) ^ 2 ≤ 1 := by exact_mod_cast hM0sq
    linarith
  have ha4R : 4 * ((A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2) ≤ ((N : ℝ) + 2) ^ 2 := by
    have h := ha4Z
    have : (4 * (A2 ^ 2 - M0 ^ 2) : ℤ) ≤ ((N + 2) ^ 2 : ℤ) := h
    exact_mod_cast this
  have haNR : (N : ℝ) ^ 2 - 4 * ((A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2) ≤ 4 * (N : ℝ) := by
    exact_mod_cast haNZ
  have hA1R : (2 : ℝ) ≤ (A1 : ℝ) := by exact_mod_cast hA1ge2
  have hψupR : ((A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2 + (N : ℝ) ^ 2 - (A1 : ℝ) ^ 2) ^ 2
      - 4 * ((A1 : ℝ) + 1) * ((A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2 + (N : ℝ) ^ 2 - (A1 : ℝ) ^ 2)
      - ((A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2) * ((N : ℝ) ^ 2 - (M0 : ℝ) ^ 2) ≤ 0 := by
    have h : ((psiSix N A2 M0 A1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hψup
    rwa [show ((psiSix N A2 M0 A1 : ℤ) : ℝ)
        = ((A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2 + (N : ℝ) ^ 2 - (A1 : ℝ) ^ 2) ^ 2
          - 4 * ((A1 : ℝ) + 1) * ((A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2 + (N : ℝ) ^ 2 - (A1 : ℝ) ^ 2)
          - ((A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2) * ((N : ℝ) ^ 2 - (M0 : ℝ) ^ 2) from by
      simp only [psiSix, Wsix]; push_cast; ring] at h
  have hψloR : 0 ≤ ((A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2 + (N : ℝ) ^ 2 - (A1 : ℝ) ^ 2
        + 4 * (A1 : ℝ) - 4) ^ 2
      - 4 * ((A1 : ℝ) - 1) * ((A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2 + (N : ℝ) ^ 2 - (A1 : ℝ) ^ 2
        + 4 * (A1 : ℝ) - 4)
      - ((A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2) * ((N : ℝ) ^ 2 - (M0 : ℝ) ^ 2) := by
    have h : (0 : ℝ) ≤ ((psiSix N A2 M0 (A1 - 2) : ℤ) : ℝ) := by exact_mod_cast hψlo
    rwa [show ((psiSix N A2 M0 (A1 - 2) : ℤ) : ℝ)
        = ((A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2 + (N : ℝ) ^ 2 - (A1 : ℝ) ^ 2 + 4 * (A1 : ℝ) - 4) ^ 2
          - 4 * ((A1 : ℝ) - 1)
            * ((A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2 + (N : ℝ) ^ 2 - (A1 : ℝ) ^ 2 + 4 * (A1 : ℝ) - 4)
          - ((A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2) * ((N : ℝ) ^ 2 - (M0 : ℝ) ^ 2) from by
      simp only [psiSix, Wsix]; push_cast; ring] at h
  have hWposR : (0 : ℝ) < (A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2 + (N : ℝ) ^ 2 - (A1 : ℝ) ^ 2 := by
    have h : (0 : ℝ) < ((Wsix N A1 A2 M0 : ℤ) : ℝ) := by exact_mod_cast hWZ
    rwa [show ((Wsix N A1 A2 M0 : ℤ) : ℝ)
        = (A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2 + (N : ℝ) ^ 2 - (A1 : ℝ) ^ 2 from by
      simp only [Wsix]; push_cast; ring] at h
  have hgt := legal_gt (N := (N : ℝ)) (A1 := (A1 : ℝ))
    (a := (A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2) (b := (N : ℝ) ^ 2 - (M0 : ℝ) ^ 2)
    (W := (A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2 + (N : ℝ) ^ 2 - (A1 : ℝ) ^ 2)
    (G := (N : ℝ) * Real.sqrt 3 / 2)
    hNR6 hG hGpos haR hbNR hA1R (by ring) hψupR
  have hlt := legal_lt (N := (N : ℝ)) (A1 := (A1 : ℝ))
    (a := (A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2) (b := (N : ℝ) ^ 2 - (M0 : ℝ) ^ 2)
    (W := (A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2 + (N : ℝ) ^ 2 - (A1 : ℝ) ^ 2)
    (G := (N : ℝ) * Real.sqrt 3 / 2)
    hNR6 hG hGpos haR hbR hbN1R ha4R haNR hA1R hWposR (by ring) hψloR
  -- the integer legality window
  have hleg1 : 4 * (A1 - 2) ^ 2 < 3 * N ^ 2 := by
    have h1 : 4 * ((A1 : ℝ) - 2) ^ 2 < 3 * (N : ℝ) ^ 2 := by
      have hprod := mul_pos
        (show (0 : ℝ) < (N : ℝ) * Real.sqrt 3 / 2 - ((A1 : ℝ) - 2) by linarith)
        (show (0 : ℝ) < (N : ℝ) * Real.sqrt 3 / 2 + ((A1 : ℝ) - 2) by linarith)
      linarith [hprod, hG]
    exact_mod_cast h1
  have hleg2 : 3 * N ^ 2 < 4 * (A1 + 2) ^ 2 := by
    have h1 : 3 * (N : ℝ) ^ 2 < 4 * ((A1 : ℝ) + 2) ^ 2 := by
      have hprod := mul_pos
        (show (0 : ℝ) < (A1 : ℝ) + 2 - (N : ℝ) * Real.sqrt 3 / 2 by linarith)
        (show (0 : ℝ) < (A1 : ℝ) + 2 + (N : ℝ) * Real.sqrt 3 / 2 by linarith)
      linarith [hprod, hG]
    exact_mod_cast h1
  -- side conditions from the window
  have hA1ub : A1 ≤ N - 2 := by
    by_contra hcon
    rw [not_le] at hcon
    have hA1eqN : A1 = N := by omega
    rw [hA1eqN] at hleg1
    nlinarith [hleg1, hN]
  have hA2A1 : A2 < A1 := by
    by_contra hcon
    rw [not_lt] at hcon
    linarith [hleg2, mul_nonneg (by omega : (0 : ℤ) ≤ N + 6 - (2 * A1 + 4))
      (by omega : (0 : ℤ) ≤ N + 6 + (2 * A1 + 4)),
      mul_nonneg (by omega : (0 : ℤ) ≤ N - 37) (by omega : (0 : ℤ) ≤ N)]
  -- the four trapping conditions
  have hin2 : Lsix N A1 A2 M0 ((A2 - 2) ^ 2) ≤ 0 :=
    six_left_large hN hA1ge2 hcase hleg1 hleg2
  have hout2 : 0 ≤ Lsix N A1 A2 M0 ((A2 + 2) ^ 2) := by
    rw [Lsix_right]
    exact six_right (by omega) hM01 hpar hA2lo hA2hi hA2M
  have hin1 : Ltsix N A1 A2 M0 ((A1 - 2) ^ 2) ≤ 0 := by
    rw [Ltsix_lower]
    rw [psiSix_shift] at hψlo
    linarith
  have hout1 : 0 ≤ Ltsix N A1 A2 M0 ((A1 + 2) ^ 2) := by
    rw [Ltsix_upper]
    simp only [psiSix] at hψup
    linarith
  -- assemble
  refine ⟨k1, six_row (by omega) ?_⟩
  rw [← hA2def, ← hM0def, show N - 2 * k1 = A1 from hk1.symm]
  exact ⟨by omega, by omega, hM01, by omega, hA2M, hWZ, hin2, hout2, hin1, hout1,
    by rw [abs_le]; omega, hleg1, hleg2⟩

/-- The rule's `(t₂, t₃)` per congruence class, and the tiling's `t₁`. -/
theorem six_corner_exists {N : ℤ} (hN : 37 ≤ N) :
    ∃ t1 t2 t3 : ℤ, SixBundle N t1 t2 t3 := by
  obtain ⟨q, r, hqr, hr0, hr4⟩ : ∃ q r : ℤ, N = 4 * q + r ∧ 0 ≤ r ∧ r < 4 :=
    ⟨N / 4, N % 4, by omega, by omega, by omega⟩
  interval_cases r
  · obtain ⟨t1, hb⟩ := six_corner_of_rule (N := N) (t2 := q) (t3 := 2 * q) hN
      (Or.inl ⟨by omega, by omega⟩)
    exact ⟨t1, q, 2 * q, hb⟩
  · obtain ⟨t1, hb⟩ := six_corner_of_rule (N := N) (t2 := q) (t3 := 2 * q + 1) hN
      (Or.inr (Or.inl ⟨by omega, by omega⟩))
    exact ⟨t1, q, 2 * q + 1, hb⟩
  · obtain ⟨t1, hb⟩ := six_corner_of_rule (N := N) (t2 := q + 1) (t3 := 2 * q + 1) hN
      (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    exact ⟨t1, q + 1, 2 * q + 1, hb⟩
  · obtain ⟨t1, hb⟩ := six_corner_of_rule (N := N) (t2 := q + 1) (t3 := 2 * q + 2) hN
      (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    exact ⟨t1, q + 1, 2 * q + 2, hb⟩

/-! ## Small `N` -/

set_option maxHeartbeats 4000000 in
-- 31 numeric rows, each a `norm_num` evaluation of the criterion.
/-- The remaining range `6 ≤ N ≤ 36`, by explicit table. -/
theorem six_small {N : ℤ} (h6 : 6 ≤ N) (h36 : N ≤ 36) :
    ∃ t1 t2 t3 : ℤ, SixBundle N t1 t2 t3 := by
  interval_cases N
  · exact ⟨1, 2, 3, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨1, 2, 4, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨1, 2, 4, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨1, 2, 5, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨1, 3, 5, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨1, 3, 6, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨1, 3, 6, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨1, 3, 7, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨1, 4, 7, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨1, 4, 8, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨1, 4, 8, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨1, 4, 9, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨1, 5, 9, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨1, 5, 10, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨1, 5, 10, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨1, 5, 11, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨2, 6, 11, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨2, 6, 12, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨2, 6, 12, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨2, 6, 13, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨2, 7, 13, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨2, 7, 14, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨2, 7, 14, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨2, 7, 15, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨2, 8, 15, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨2, 8, 16, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨2, 8, 16, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨2, 8, 17, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨2, 9, 17, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨2, 9, 18, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩
  · exact ⟨2, 9, 18, six_row (by norm_num)
      (by norm_num [Wsix, Lsix, Ltsix, Numsix])⟩

/-- **`prop:dsix`, existence.**  At every `N ≥ 6` the symmetric rule data
exists: `t₃` the ceiling of `N/2`, `t₂` the rule's rounding of `N/4`, and
`t₁` from the tiling — legal and satisfying all four trapping conditions. -/
theorem six_exists {N : ℤ} (hN : 6 ≤ N) : ∃ t1 t2 t3 : ℤ, SixBundle N t1 t2 t3 := by
  rcases le_or_gt 37 N with h | h
  · exact six_corner_exists h
  · exact six_small hN (by omega)

end ApproxDegOr


