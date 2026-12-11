import ApproxDegOr.Rounding.SixComplete
import ApproxDegOr.Rounding.FourCase

set_option linter.style.header false

/-!
# The `d = 6` failure law (`thm:dsixlaw`): Pell orbits in `ℤ[√3]`

For `n ≥ 8` with `n ≢ 3 (mod 4)` (so nearest rounding is unambiguous), the
nearest rounding of the Chebyshev targets at `d = 6` certifies **if and only
if** `(2A₁−2)² − 3N² ∉ {−3, −11, −12}` (`N = n−1`, `A₁ = N − 2t₁`): the
`X² − 3N²` norm forms whose solution sets are four orbits of `(2+√3)²` in
`ℤ[√3]` (`n = 53, 725, …` for `−12`; `n = 8, 98, …` for `−3`; `n = 38, 516, …`
and `n = 68, 934, …` for `−11`).

The nearest `t₁` is characterized by the integer window
`4(A₁−1)² < 3N² < 4(A₁+1)²` (strict by the irrationality of `√3`), and
`t₂, t₃` round the rational targets `N/4, N/2`.  Setting
`v := 3N² − (2A₁−2)²`, the window and the parities force `v ≡ 12 (mod 16)`,
`v ≥ 12` for even `N` and `v ≡ 3 (mod 8)`, `v ≥ 3` for odd `N`; the failure
values are exactly the minimal ones, `v = 12` resp. `v ∈ {3, 11}`.  The
`A₁`-side trapping conditions collapse to explicit quadratics in `v` (the
`hkey` identities below, found and verified in exact arithmetic first), from
which both the success sign (`v ≥ 28` resp. `v ≥ 19`) and the failure sign
are direct.  A failure manifests concretely as `D_P(t₁+1) < −1`, through the
`K̃`-form `D_P = −1 + κ(Ξ−M₀²)(Ξ−A₁²)L̃(Ξ)` at `Ξ = (A₁−2)²`.

The whole law was verified in exact rational arithmetic for `n ≤ 3000`
before formalization.
-/

namespace ApproxDegOr

open Real Finset Polynomial

/-! ## The `A₁`-side sign lemmas

Throughout, `i₁ := L̃((A₁−2)²)` and `o₁ := L̃((A₁+2)²)` are the two `A₁`-side
trapping quantities; the certificate needs `i₁ ≤ 0 ≤ o₁`.  The `hkey`
identities below hold after eliminating the class data and are pure `ring`
once `v` is unfolded. -/

/-- Even `N = 4k`: `48·i₁ = 208 + 24v − 7v² − 512A₁ + 32A₁v + 256A₁² − 16A₁²v`.
On the Pell value `v = 12` this is `64(A₁−4)(A₁+2) > 0`: the inner `A₁`
condition fails. -/
lemma six_law_in1_pos_even {N k A1 A2 M0 : ℤ} (hNk : N = 4 * k)
    (hA2 : A2 = 2 * k) (hM0 : M0 = 0) (_hk : 2 ≤ k) (hA1 : 6 ≤ A1)
    (hpell : 3 * N ^ 2 - (2 * A1 - 2) ^ 2 = 12) :
    0 < Ltsix N A1 A2 M0 ((A1 - 2) ^ 2) := by
  subst hNk hA2 hM0
  have hkey : 48 * Ltsix (4 * k) A1 (2 * k) 0 ((A1 - 2) ^ 2)
      = 208 + 24 * (3 * (4 * k) ^ 2 - (2 * A1 - 2) ^ 2)
        - 7 * (3 * (4 * k) ^ 2 - (2 * A1 - 2) ^ 2) ^ 2
        - 512 * A1 + 32 * A1 * (3 * (4 * k) ^ 2 - (2 * A1 - 2) ^ 2)
        + 256 * A1 ^ 2 - 16 * A1 ^ 2 * (3 * (4 * k) ^ 2 - (2 * A1 - 2) ^ 2) := by
    simp only [Ltsix, Wsix, Numsix]
    ring
  rw [hpell] at hkey
  nlinarith [hkey, mul_pos (by omega : (0 : ℤ) < A1 - 4) (by omega : (0 : ℤ) < A1 + 2)]

/-- Even `N = 4k`, success side: `v ≡ 12 (mod 16)` and `v ≠ 12` force
`v ≥ 28`, and then `i₁ < 0`. -/
lemma six_law_in1_nonpos_even {N k A1 A2 M0 j : ℤ} (hNk : N = 4 * k)
    (hA2 : A2 = 2 * k) (hM0 : M0 = 0) (_hk : 2 ≤ k) (hA1 : 6 ≤ A1)
    (hAj : A1 = 2 * j)
    (hlo : 4 * (A1 - 1) ^ 2 < 3 * N ^ 2)
    (hpell : 3 * N ^ 2 - (2 * A1 - 2) ^ 2 ≠ 12) :
    Ltsix N A1 A2 M0 ((A1 - 2) ^ 2) ≤ 0 := by
  subst hNk hA2 hM0
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = 3 * (4 * k) ^ 2 - (2 * A1 - 2) ^ 2 := ⟨_, rfl⟩
  have hkey : 48 * Ltsix (4 * k) A1 (2 * k) 0 ((A1 - 2) ^ 2)
      = 208 + 24 * v - 7 * v ^ 2 - 512 * A1 + 32 * A1 * v
        + 256 * A1 ^ 2 - 16 * A1 ^ 2 * v := by
    rw [hv]
    simp only [Ltsix, Wsix, Numsix]
    ring
  -- the residue: `v = 16(3k² − j² + j − 1) + 12`
  have hres : v = 16 * (3 * k ^ 2 - j ^ 2 + j - 1) + 12 := by
    rw [hv, hAj]
    ring
  have hv1 : 1 ≤ v := by
    rw [hv]
    nlinarith [hlo]
  have hv28 : 28 ≤ v := by
    have hne : v ≠ 12 := by rw [hv]; exact hpell
    omega
  nlinarith [hkey, hv28,
    mul_nonneg (mul_nonneg (by omega : (0 : ℤ) ≤ A1) (by omega : (0 : ℤ) ≤ A1 - 2))
      (by omega : (0 : ℤ) ≤ v - 16),
    mul_nonneg (by omega : (0 : ℤ) ≤ v - 28) (by omega : (0 : ℤ) ≤ v)]

/-- Odd `N = 2A₂ − σ` (`σ = 1` for `N ≡ 1 (mod 4)`, `σ = −1` for `N ≡ 3`):
on the Pell values `v ∈ {3, 11}` the inner `A₁` condition fails. -/
lemma six_law_in1_pos_odd {N A2 A1 M0 σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hNeq : N = 2 * A2 - σ) (hM0 : M0 = 1)
    (hN : 7 ≤ 2 * A2 - σ) (hA1 : 6 ≤ A1)
    (hup : 3 * (2 * A2 - σ) ^ 2 < 4 * (A1 + 1) ^ 2)
    (hpell : 3 * (2 * A2 - σ) ^ 2 - (2 * A1 - 2) ^ 2 = 3 ∨
             3 * (2 * A2 - σ) ^ 2 - (2 * A1 - 2) ^ 2 = 11) :
    0 < Ltsix N A1 A2 M0 ((A1 - 2) ^ 2) := by
  subst hNeq hM0
  have hA1N : A1 ≤ 2 * A2 - σ := by
    by_contra hcon
    rw [not_le] at hcon
    rcases hpell with hp | hp <;>
      nlinarith [hp, hN, hA1,
        mul_nonneg (by omega : (0 : ℤ) ≤ 2 * A1 - 2 - 2 * (2 * A2 - σ))
          (by omega : (0 : ℤ) ≤ 2 * A1 - 2 + 2 * (2 * A2 - σ))]
  rcases hσ with rfl | rfl
  · have hkey : 48 * Ltsix (2 * A2 - 1) A1 A2 1 ((A1 - 2) ^ 2)
        = -7 * (3 * (2 * A2 - 1) ^ 2 - (2 * A1 - 2) ^ 2) ^ 2
          + (3 * (2 * A2 - 1) ^ 2 - (2 * A1 - 2) ^ 2)
            * (34 + 32 * A1 - 16 * A1 ^ 2 - 12 * (2 * A2 - 1))
          + (113 - 448 * A1 + 224 * A1 ^ 2 + 60 * (2 * A2 - 1)) := by
      simp only [Ltsix, Wsix, Numsix]
      ring
    rcases hpell with hp | hp <;> rw [hp] at hkey <;>
      nlinarith [hkey, hA1, hA1N, hup, sq_nonneg (A1 - 1)]
  · have hkey : 48 * Ltsix (2 * A2 + 1) A1 A2 1 ((A1 - 2) ^ 2)
        = -7 * (3 * (2 * A2 + 1) ^ 2 - (2 * A1 - 2) ^ 2) ^ 2
          + (3 * (2 * A2 + 1) ^ 2 - (2 * A1 - 2) ^ 2)
            * (34 + 32 * A1 - 16 * A1 ^ 2 + 12 * (2 * A2 + 1))
          + (113 - 448 * A1 + 224 * A1 ^ 2 - 60 * (2 * A2 + 1)) := by
      simp only [Ltsix, Wsix, Numsix]
      ring
    rcases hpell with hp | hp <;>
      · rw [show (3 : ℤ) * (2 * A2 - -1) ^ 2 - (2 * A1 - 2) ^ 2
            = 3 * (2 * A2 + 1) ^ 2 - (2 * A1 - 2) ^ 2 from by ring] at hp
        rw [show (2 : ℤ) * A2 - -1 = 2 * A2 + 1 from by ring]
        rw [hp] at hkey
        nlinarith [hkey, hA1, hA1N, hup, sq_nonneg (A1 - 1)]

/-- Odd `N`, success side: `v ≡ 3 (mod 8)` and `v ∉ {3, 11}` force `v ≥ 19`,
and then `i₁ < 0`. -/
lemma six_law_in1_nonpos_odd {N A2 A1 M0 σ i j : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hNeq : N = 2 * A2 - σ) (hM0 : M0 = 1)
    (hN : 7 ≤ 2 * A2 - σ) (hA1 : 6 ≤ A1)
    (hNi : 2 * A2 - σ = 2 * i + 1) (hAj : A1 = 2 * j + 1)
    (hlo : 4 * (A1 - 1) ^ 2 < 3 * (2 * A2 - σ) ^ 2)
    (hup : 3 * (2 * A2 - σ) ^ 2 < 4 * (A1 + 1) ^ 2)
    (hp3 : 3 * (2 * A2 - σ) ^ 2 - (2 * A1 - 2) ^ 2 ≠ 3)
    (hp11 : 3 * (2 * A2 - σ) ^ 2 - (2 * A1 - 2) ^ 2 ≠ 11) :
    Ltsix N A1 A2 M0 ((A1 - 2) ^ 2) ≤ 0 := by
  subst hNeq hM0
  have hA1N : A1 ≤ 2 * A2 - σ := by nlinarith [hup, hN]
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = 3 * (2 * A2 - σ) ^ 2 - (2 * A1 - 2) ^ 2 := ⟨_, rfl⟩
  -- the residue: `v = 12i(i+1) + 3 − 16j²`, and `i(i+1)` is even
  obtain ⟨c, hc⟩ : ∃ c : ℤ, i * (i + 1) = 2 * c := (Int.even_mul_succ_self i).exists_two_nsmul _
  have hres : v = 24 * c + 3 - 16 * j ^ 2 := by
    have h1 : (2 * A2 - σ) ^ 2 = 4 * (i * (i + 1)) + 1 := by
      rw [show (2 * A2 - σ) = 2 * i + 1 from hNi]
      ring
    rw [hv, hAj, h1, hc]
    ring
  have hv1 : 1 ≤ v := by
    rw [hv]
    nlinarith [hlo]
  have hv19 : 19 ≤ v := by
    have h3 : v ≠ 3 := by rw [hv]; exact hp3
    have h11 : v ≠ 11 := by rw [hv]; exact hp11
    omega
  have hvA : v ≤ 16 * A1 := by
    rw [hv]
    nlinarith [hup]
  rcases hσ with rfl | rfl
  · have hkey : 48 * Ltsix (2 * A2 - 1) A1 A2 1 ((A1 - 2) ^ 2)
        = -7 * v ^ 2 + v * (34 + 32 * A1 - 16 * A1 ^ 2 - 12 * (2 * A2 - 1))
          + (113 - 448 * A1 + 224 * A1 ^ 2 + 60 * (2 * A2 - 1)) := by
      rw [hv]
      simp only [Ltsix, Wsix, Numsix]
      ring
    nlinarith [hkey, hv19, hA1, hN,
      mul_nonneg (mul_nonneg (by omega : (0 : ℤ) ≤ A1) (by omega : (0 : ℤ) ≤ A1 - 2))
        (by omega : (0 : ℤ) ≤ v - 14),
      mul_nonneg (by omega : (0 : ℤ) ≤ v - 19) (by omega : (0 : ℤ) ≤ v),
      mul_nonneg (by omega : (0 : ℤ) ≤ v - 19) (by omega : (0 : ℤ) ≤ 2 * A2 - 1)]
  · have hkey : 48 * Ltsix (2 * A2 + 1) A1 A2 1 ((A1 - 2) ^ 2)
        = -7 * v ^ 2 + v * (34 + 32 * A1 - 16 * A1 ^ 2 + 12 * (2 * A2 + 1))
          + (113 - 448 * A1 + 224 * A1 ^ 2 - 60 * (2 * A2 + 1)) := by
      rw [hv, show (3 : ℤ) * (2 * A2 - -1) ^ 2 = 3 * (2 * A2 + 1) ^ 2 from by ring]
      simp only [Ltsix, Wsix, Numsix]
      ring
    rw [show (2 : ℤ) * A2 - -1 = 2 * A2 + 1 from by ring] at hN hup hA1N
    rw [show (2 : ℤ) * A2 - -1 = 2 * A2 + 1 from by ring]
    nlinarith [hkey, hv19, hA1, hN, hvA, hA1N,
      mul_nonneg (mul_nonneg (by omega : (0 : ℤ) ≤ A1) (by omega : (0 : ℤ) ≤ A1 - 2))
        (by omega : (0 : ℤ) ≤ v - 14),
      mul_nonneg (by omega : (0 : ℤ) ≤ v - 19) (by omega : (0 : ℤ) ≤ v),
      mul_nonneg (by omega : (0 : ℤ) ≤ v - 19)
        (by nlinarith [hup, hA1N] : (0 : ℤ) ≤ 4 * A1 * (A1 - 2) - 3 * (2 * A2 + 1)),
      mul_pos (by omega : (0 : ℤ) < A1) (by omega : (0 : ℤ) < 2 * A2 + 1)]

/-- The outer `A₁` condition holds for every nearest rounding, even `N`. -/
lemma six_law_out1_even {N k A1 A2 M0 : ℤ} (hNk : N = 4 * k)
    (hA2 : A2 = 2 * k) (hM0 : M0 = 0) (hk : 2 ≤ k) (hA1 : 6 ≤ A1)
    (hup : 3 * N ^ 2 < 4 * (A1 + 1) ^ 2)
    (hlo : 4 * (A1 - 1) ^ 2 < 3 * N ^ 2) :
    0 ≤ Ltsix N A1 A2 M0 ((A1 + 2) ^ 2) := by
  subst hNk hA2 hM0
  obtain ⟨v', hv'⟩ : ∃ v' : ℤ, v' = 3 * (4 * k) ^ 2 - (2 * A1 + 2) ^ 2 := ⟨_, rfl⟩
  have hkey : 48 * Ltsix (4 * k) A1 (2 * k) 0 ((A1 + 2) ^ 2)
      = 208 + 24 * v' - 7 * v' ^ 2 + 512 * A1 - 32 * A1 * v'
        + 256 * A1 ^ 2 - 16 * A1 ^ 2 * v' := by
    rw [hv']
    simp only [Ltsix, Wsix, Numsix]
    ring
  have hv'0 : v' ≤ -1 := by
    rw [hv']
    nlinarith [hup]
  have hv'lo : -16 * A1 + 1 ≤ v' := by
    rw [hv']
    nlinarith [hlo]
  nlinarith [hkey, hv'0, hv'lo, hA1,
    mul_nonneg (by omega : (0 : ℤ) ≤ -v')
      (by nlinarith : (0 : ℤ) ≤ 16 * A1 ^ 2 + 32 * A1 - 24 - 7 * (-v')),
    mul_nonneg (by omega : (0 : ℤ) ≤ -v' - 1) (by omega : (0 : ℤ) ≤ -v')]

/-- The outer `A₁` condition holds for every nearest rounding, odd `N`. -/
lemma six_law_out1_odd {N A2 A1 M0 σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hNeq : N = 2 * A2 - σ) (hM0 : M0 = 1)
    (hN : 7 ≤ 2 * A2 - σ) (hA1 : 6 ≤ A1)
    (hup : 3 * (2 * A2 - σ) ^ 2 < 4 * (A1 + 1) ^ 2)
    (hlo : 4 * (A1 - 1) ^ 2 < 3 * (2 * A2 - σ) ^ 2) :
    0 ≤ Ltsix N A1 A2 M0 ((A1 + 2) ^ 2) := by
  subst hNeq hM0
  have hA1N : A1 ≤ 2 * A2 - σ := by nlinarith [hup, hN]
  obtain ⟨v', hv'⟩ : ∃ v' : ℤ, v' = 3 * (2 * A2 - σ) ^ 2 - (2 * A1 + 2) ^ 2 := ⟨_, rfl⟩
  have hv'0 : v' ≤ -1 := by
    rw [hv']
    nlinarith [hup]
  have hv'lo : -16 * A1 + 1 ≤ v' := by
    rw [hv']
    nlinarith [hlo]
  rcases hσ with rfl | rfl
  · have hkey : 48 * Ltsix (2 * A2 - 1) A1 A2 1 ((A1 + 2) ^ 2)
        = -7 * v' ^ 2 + v' * (34 - 32 * A1 - 16 * A1 ^ 2 - 12 * (2 * A2 - 1))
          + (113 + 448 * A1 + 224 * A1 ^ 2 + 60 * (2 * A2 - 1)) := by
      rw [hv']
      simp only [Ltsix, Wsix, Numsix]
      ring
    nlinarith [hkey, hv'0, hv'lo, hA1, hN, hA1N,
      mul_nonneg (by omega : (0 : ℤ) ≤ -v')
        (by nlinarith : (0 : ℤ) ≤ 16 * A1 ^ 2 + 32 * A1 - 34 - 7 * (-v') + 12 * (2 * A2 - 1)),
      mul_nonneg (by omega : (0 : ℤ) ≤ -v' - 1) (by omega : (0 : ℤ) ≤ -v')]
  · rw [show (2 : ℤ) * A2 - -1 = 2 * A2 + 1 from by ring] at hN hup hlo hA1N hv' ⊢
    have hkey : 48 * Ltsix (2 * A2 + 1) A1 A2 1 ((A1 + 2) ^ 2)
        = -7 * v' ^ 2 + v' * (34 - 32 * A1 - 16 * A1 ^ 2 + 12 * (2 * A2 + 1))
          + (113 + 448 * A1 + 224 * A1 ^ 2 - 60 * (2 * A2 + 1)) := by
      rw [hv']
      simp only [Ltsix, Wsix, Numsix]
      ring
    nlinarith [hkey, hv'0, hv'lo, hA1, hN, hA1N,
      mul_nonneg (by omega : (0 : ℤ) ≤ -v')
        (by nlinarith : (0 : ℤ) ≤ 16 * A1 ^ 2 + 32 * A1 - 34 - 7 * (-v') - 12 * (2 * A2 + 1)),
      mul_nonneg (by omega : (0 : ℤ) ≤ -v' - 1) (by omega : (0 : ℤ) ≤ -v')]

/-- `W > 0` for every nearest rounding. -/
lemma six_law_W_pos {N A1 A2 M0 : ℤ} (hN : 7 ≤ N) (hM0 : M0 = 0 ∨ M0 = 1)
    (hA2lo : N - 1 ≤ 2 * A2) (_hA2hi : 2 * A2 ≤ N + 1)
    (hlo : 4 * (A1 - 1) ^ 2 < 3 * N ^ 2) (hA1 : 2 ≤ A1) :
    0 < Wsix N A1 A2 M0 := by
  have hA1N : A1 ≤ N := by nlinarith [hlo]
  have h4A2 : (N - 1) ^ 2 ≤ 4 * A2 ^ 2 := by nlinarith [hA2lo, hN]
  have hM0sq : M0 ^ 2 ≤ 1 := by rcases hM0 with rfl | rfl <;> norm_num
  have h4A1 : 4 * A1 ^ 2 < 3 * N ^ 2 + 8 * A1 - 4 := by nlinarith [hlo]
  simp only [Wsix]
  nlinarith [h4A2, hM0sq, h4A1, hA1N, hN]

/-! ## The inner `A₂` condition at the nearest rounding

Above small thresholds this is `six_left_of_bound4` with the *nearest*
constants — the window `|3N² − 4A₁²| ≤ 8A₁ + 3` is twice as tight as
legality, which drops `prop:estsix`'s threshold to single digits per class.
Four rows remain (`N = 8, 9, 11, 13`). -/

set_option maxHeartbeats 1600000 in
-- Three per-class quadratic certificates plus four finite rows.
lemma six_law_in2 {N A1 A2 M0 : ℤ} (hN : 8 ≤ N) (hA1 : 6 ≤ A1)
    (hcase : M0 = 0 ∧ 2 * A2 = N ∨ M0 = 1 ∧ 2 * A2 = N + 1 ∨
             M0 = 1 ∧ 2 * A2 = N - 1)
    (hlo : 4 * (A1 - 1) ^ 2 < 3 * N ^ 2) (hup : 3 * N ^ 2 < 4 * (A1 + 1) ^ 2) :
    Lsix N A1 A2 M0 ((A2 - 2) ^ 2) ≤ 0 := by
  have hA1N : A1 ≤ N := by nlinarith [hlo]
  rcases hcase with ⟨rfl, hA2⟩ | ⟨rfl, hA2⟩ | ⟨rfl, hA2⟩
  · -- `M₀ = 0`, `N = 2A₂`, `E = 4A₂ − 4`
    obtain rfl : N = 2 * A2 := by omega
    rcases le_or_gt 5 A2 with hA25 | hA25
    · refine six_left_of_bound4 (K := 8 * A1 + 3) (by nlinarith) ?_ ?_
      · rw [abs_le]
        constructor <;> simp only [Wsix] <;> nlinarith [hlo, hup]
      · nlinarith [hA1N, hA25, mul_nonneg (mul_nonneg
          (by omega : (0 : ℤ) ≤ A2 - 5) (by omega : (0 : ℤ) ≤ A2))
          (by omega : (0 : ℤ) ≤ A2)]
    · -- the row `N = 8`
      obtain rfl : A2 = 4 := by omega
      have h1 : A1 ≤ 7 := by nlinarith [hlo]
      interval_cases A1 <;> revert hlo hup <;> norm_num [Lsix, Wsix, Numsix]
  · -- `M₀ = 1`, `N = 2A₂ − 1`, `E = 0`
    obtain rfl : N = 2 * A2 - 1 := by omega
    rcases le_or_gt 8 A2 with hA28 | hA28
    · refine six_left_of_bound4 (K := 8 * A1 + 4 * A2 + 4) (by nlinarith) ?_ ?_
      · rw [abs_le]
        constructor <;> simp only [Wsix] <;> nlinarith [hlo, hup]
      · nlinarith [hA1N, hA28, mul_nonneg (mul_nonneg
          (by omega : (0 : ℤ) ≤ A2 - 8) (by omega : (0 : ℤ) ≤ A2))
          (by omega : (0 : ℤ) ≤ A2)]
    · -- the rows `N = 9, 13` (`A₂ = 5, 7`; `A₂ = 6` gives `N ≡ 3 (mod 4)` but
      -- is included for robustness)
      have h0 : 5 ≤ A2 := by omega
      have h1 : A1 ≤ 2 * A2 - 1 := hA1N
      interval_cases A2 <;> interval_cases A1 <;>
        revert hlo hup <;> norm_num [Lsix, Wsix, Numsix]
  · -- `M₀ = 1`, `N = 2A₂ + 1`, `E = 8A₂`
    obtain rfl : N = 2 * A2 + 1 := by omega
    rcases le_or_gt 7 A2 with hA27 | hA27
    · refine six_left_of_bound4 (K := 8 * A1 + 4 * A2 + 8) (by nlinarith) ?_ ?_
      · rw [abs_le]
        constructor <;> simp only [Wsix] <;> nlinarith [hlo, hup]
      · nlinarith [hA1N, hA27, mul_nonneg (mul_nonneg
          (by omega : (0 : ℤ) ≤ A2 - 7) (by omega : (0 : ℤ) ≤ A2))
          (by omega : (0 : ℤ) ≤ A2)]
    · -- the rows `N = 9, 11, 13` (`A₂ = 4, 5, 6`; the even `A₂` give
      -- `N ≡ 1 (mod 4)` but are included for robustness)
      have h0 : 4 ≤ A2 := by omega
      have h1 : A1 ≤ 2 * A2 + 1 := hA1N
      interval_cases A2 <;> interval_cases A1 <;>
        revert hlo hup <;> norm_num [Lsix, Wsix, Numsix]

/-! ## The failure witness -/

set_option maxHeartbeats 1600000 in
-- Mirrors the identification steps inside `six_certifies`, then evaluates at
-- the single violating grid point.
/-- **A violated inner `A₁` condition shows up on the grid**: if
`L̃((A₁−2)²) > 0` then `D_P(t₁+1) < −1`, so the rounding does not certify. -/
theorem six_fails_at {N t1 t2 t3 : ℤ} (ht1 : 1 ≤ t1) (ht12 : t1 < t2)
    (ht3 : 2 * t3 - N = 0 ∨ 2 * t3 - N = 1) (ht2N : 2 * t2 < N)
    (hM0A2 : 2 * t3 - N < N - 2 * t2)
    (hA1M0 : 2 * t3 - N + 2 < N - 2 * t1)
    (hviol : 0 < Ltsix N (N - 2 * t1) (N - 2 * t2) (2 * t3 - N) ((N - 2 * t1 - 2) ^ 2)) :
    ∃ z : ℤ, 0 ≤ z ∧ z ≤ N ∧
      1 < |(DP 6 (fun i => ((sixNodes N t1 t2 t3 i : ℤ) : ℝ))).eval ((z : ℤ) : ℝ)| := by
  set A1 : ℤ := N - 2 * t1 with hA1def
  set A2 : ℤ := N - 2 * t2 with hA2def
  set M0 : ℤ := 2 * t3 - N with hM0def
  clear_value A1 A2 M0
  have hM00 : 0 ≤ M0 := by omega
  have hA2pos : M0 < A2 := hM0A2
  have hA21 : A2 < A1 := by omega
  have hA1N : A1 < N := by omega
  have hfac : 0 < (A2 ^ 2 - M0 ^ 2) * ((A1 ^ 2 - A2 ^ 2) * ((N ^ 2 - A1 ^ 2) * (N ^ 2 - M0 ^ 2))) :=
    mul_pos (by nlinarith) (mul_pos (by nlinarith) (mul_pos (by nlinarith) (by nlinarith)))
  have hfacR : (0 : ℝ) < (((A2 ^ 2 - M0 ^ 2) * ((A1 ^ 2 - A2 ^ 2) *
      ((N ^ 2 - A1 ^ 2) * (N ^ 2 - M0 ^ 2))) : ℤ) : ℝ) := by exact_mod_cast hfac
  set κ : ℝ := 2 / (((A2 ^ 2 - M0 ^ 2) * ((A1 ^ 2 - A2 ^ 2) *
      ((N ^ 2 - A1 ^ 2) * (N ^ 2 - M0 ^ 2))) : ℤ) : ℝ) with hκdef
  have hκpos : 0 < κ := by rw [hκdef]; positivity
  have hκ : κ * (((A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2) * ((A2 : ℝ) ^ 2 - (A1 : ℝ) ^ 2)
      * ((N : ℝ) ^ 2 - (A1 : ℝ) ^ 2) * ((N : ℝ) ^ 2 - (M0 : ℝ) ^ 2)) = -2 := by
    rw [hκdef]
    rw [show ((A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2) * ((A2 : ℝ) ^ 2 - (A1 : ℝ) ^ 2)
        * ((N : ℝ) ^ 2 - (A1 : ℝ) ^ 2) * ((N : ℝ) ^ 2 - (M0 : ℝ) ^ 2)
        = -((((A2 ^ 2 - M0 ^ 2) * ((A1 ^ 2 - A2 ^ 2) *
            ((N ^ 2 - A1 ^ 2) * (N ^ 2 - M0 ^ 2))) : ℤ) : ℝ)) from by push_cast; ring]
    field_simp
  have hKtcast : ∀ v : ℤ, ((Ktsix N A1 A2 M0 v : ℤ) : ℝ)
      = Ktsix (N : ℝ) (A1 : ℝ) (A2 : ℝ) (M0 : ℝ) ((v : ℤ) : ℝ) := by
    intro v; simp only [Ktsix, Ltsix, Wsix, Numsix]; push_cast; ring
  have halt : ∀ z : ℝ, (Dsix (N : ℝ) (A1 : ℝ) (A2 : ℝ) (M0 : ℝ) κ).eval z
      = -1 + κ * Ktsix (N : ℝ) (A1 : ℝ) (A2 : ℝ) (M0 : ℝ) ((2 * z - (N : ℝ)) ^ 2) := by
    intro z
    rw [Dsix_eval]
    have h := Ksix_sub (N : ℝ) (A1 : ℝ) (A2 : ℝ) (M0 : ℝ) ((2 * z - (N : ℝ)) ^ 2)
    have h2 : Ksix (N : ℝ) (A1 : ℝ) (A2 : ℝ) (M0 : ℝ) ((2 * z - (N : ℝ)) ^ 2)
        = Ktsix (N : ℝ) (A1 : ℝ) (A2 : ℝ) (M0 : ℝ) ((2 * z - (N : ℝ)) ^ 2)
          + ((A2 : ℝ) ^ 2 - (M0 : ℝ) ^ 2) * ((A2 : ℝ) ^ 2 - (A1 : ℝ) ^ 2)
            * ((N : ℝ) ^ 2 - (A1 : ℝ) ^ 2) * ((N : ℝ) ^ 2 - (M0 : ℝ) ^ 2) := by linarith
    rw [h2]
    linear_combination hκ
  have hadjZ : ∀ i, i < 6 → sixNodes N t1 t2 t3 i < sixNodes N t1 t2 t3 (i + 1) := by
    intro i hi
    interval_cases i <;>
      simp only [Nat.reduceAdd, sixNodes_zero, sixNodes_one, sixNodes_two, sixNodes_three,
        sixNodes_four, sixNodes_five, sixNodes_six] <;> omega
  have hadj : ∀ i, i < 6 → ((sixNodes N t1 t2 t3 i : ℤ) : ℝ)
      < ((sixNodes N t1 t2 t3 (i + 1) : ℤ) : ℝ) := by
    intro i hi; exact_mod_cast hadjZ i hi
  have hval : ∀ k, k ≤ 6 →
      (Dsix (N : ℝ) (A1 : ℝ) (A2 : ℝ) (M0 : ℝ) κ).eval ((sixNodes N t1 t2 t3 k : ℤ) : ℝ)
        = (-1 : ℝ) ^ (6 + k) := by
    have hplus : ∀ w : ℝ,
        (2 * w - (N : ℝ)) ^ 2 = (A2 : ℝ) ^ 2 ∨ (2 * w - (N : ℝ)) ^ 2 = (N : ℝ) ^ 2 →
        (Dsix (N : ℝ) (A1 : ℝ) (A2 : ℝ) (M0 : ℝ) κ).eval w = 1 := by
      intro w hw
      rw [Dsix_eval]
      rcases hw with h | h <;> simp only [Ksix, h] <;> ring
    have hminus : ∀ w : ℝ,
        (2 * w - (N : ℝ)) ^ 2 = (M0 : ℝ) ^ 2 ∨ (2 * w - (N : ℝ)) ^ 2 = (A1 : ℝ) ^ 2 →
        (Dsix (N : ℝ) (A1 : ℝ) (A2 : ℝ) (M0 : ℝ) κ).eval w = -1 := by
      intro w hw
      rw [halt]
      rcases hw with h | h <;> simp only [Ktsix, h] <;> ring
    intro k hk
    interval_cases k
    · rw [sixNodes_zero, hplus _ (Or.inr (by push_cast; ring))]; norm_num
    · rw [sixNodes_one, hminus _ (Or.inr (by rw [hA1def]; push_cast; ring))]; norm_num
    · rw [sixNodes_two, hplus _ (Or.inl (by rw [hA2def]; push_cast; ring))]; norm_num
    · rw [sixNodes_three, hminus _ (Or.inl (by rw [hM0def]; push_cast; ring))]; norm_num
    · rw [sixNodes_four, hplus _ (Or.inl (by rw [hA2def]; push_cast; ring))]; norm_num
    · rw [sixNodes_five, hminus _ (Or.inr (by rw [hA1def]; push_cast; ring))]; norm_num
    · rw [sixNodes_six, hplus _ (Or.inr (by ring))]; norm_num
  have hDP : DP 6 (fun i => ((sixNodes N t1 t2 t3 i : ℤ) : ℝ))
      = Dsix (N : ℝ) (A1 : ℝ) (A2 : ℝ) (M0 : ℝ) κ :=
    DP_eq_of_natDegree_of_eval hadj (Dsix_natDegree_le _ _ _ _ _) hval
  -- the violating grid point `z = t₁ + 1`
  refine ⟨t1 + 1, by omega, by omega, ?_⟩
  have hu : (2 * ((t1 + 1 : ℤ) : ℝ) - (N : ℝ)) ^ 2 = (((A1 - 2) ^ 2 : ℤ) : ℝ) := by
    rw [hA1def]; push_cast; ring
  rw [hDP, halt, hu, ← hKtcast]
  -- `K̃((A₁−2)²) < 0`: positive × negative × positive
  have hfac1 : 0 < (A1 - 2) ^ 2 - M0 ^ 2 := by nlinarith [hA1M0, hM00]
  have hfac2 : (A1 - 2) ^ 2 - A1 ^ 2 < 0 := by nlinarith [hA1M0, hM00]
  have hKtneg : Ktsix N A1 A2 M0 ((A1 - 2) ^ 2) < 0 := by
    simp only [Ktsix]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hfac1 hfac2) hviol
  have hKtR : ((Ktsix N A1 A2 M0 ((A1 - 2) ^ 2) : ℤ) : ℝ) < 0 := by exact_mod_cast hKtneg
  have hneg : κ * ((Ktsix N A1 A2 M0 ((A1 - 2) ^ 2) : ℤ) : ℝ) < 0 :=
    mul_neg_of_pos_of_neg hκpos hKtR
  rw [abs_of_neg (by linarith : -1 + κ * ((Ktsix N A1 A2 M0 ((A1 - 2) ^ 2) : ℤ) : ℝ) < 0)]
  linarith

/-! ## The law, window form -/

set_option maxHeartbeats 3200000 in
-- Each direction dispatches three congruence classes.
/-- **`thm:dsixlaw`, window form.**  For `N ≥ 7` with `N ≢ 2 (mod 4)`, take
`t₂ = ⌊N/4⌉`, `t₃ = ⌈N/2⌉` and any `t₁` whose doubled offset
`A₁ = N − 2t₁ ≥ 0` lies in the nearest window `4(A₁−1)² < 3N² < 4(A₁+1)²`.
The rounding `{0, t₁, t₂, t₃, N−t₂, N−t₁, N}` certifies **iff**
`(2A₁−2)² − 3N² ∉ {−3, −11, −12}`. -/
theorem six_nearest_law_core {N t1 : ℤ} (hN : 7 ≤ N) (hmod : N % 4 ≠ 2)
    (hA1pos : 0 ≤ N - 2 * t1)
    (hlo : 4 * (N - 2 * t1 - 1) ^ 2 < 3 * N ^ 2)
    (hup : 3 * N ^ 2 < 4 * (N - 2 * t1 + 1) ^ 2) :
    (1 ≤ t1 ∧ ∀ z : ℤ, 0 ≤ z → z ≤ N →
        |(DP 6 (fun i => ((sixNodes N t1 ((N + 2) / 4) ((N + 1) / 2) i : ℤ) : ℝ))).eval
          ((z : ℤ) : ℝ)| ≤ 1)
      ↔ (2 * (N - 2 * t1) - 2) ^ 2 - 3 * N ^ 2 ≠ -3 ∧
        (2 * (N - 2 * t1) - 2) ^ 2 - 3 * N ^ 2 ≠ -11 ∧
        (2 * (N - 2 * t1) - 2) ^ 2 - 3 * N ^ 2 ≠ -12 := by
  obtain ⟨t2, ht2def⟩ : ∃ t2 : ℤ, t2 = (N + 2) / 4 := ⟨_, rfl⟩
  obtain ⟨t3, ht3def⟩ : ∃ t3 : ℤ, t3 = (N + 1) / 2 := ⟨_, rfl⟩
  rw [← ht2def, ← ht3def]
  have ht3M : 2 * t3 - N = 0 ∨ 2 * t3 - N = 1 := by omega
  have hA2cls : (2 * t3 - N = 0 ∧ 2 * (N - 2 * t2) = N) ∨
      (2 * t3 - N = 1 ∧ 2 * (N - 2 * t2) = N + 1) ∨
      (2 * t3 - N = 1 ∧ 2 * (N - 2 * t2) = N - 1) := by omega
  have hA1ge6 : 6 ≤ N - 2 * t1 := by nlinarith [hup, hN, hA1pos]
  have hA1gtA2 : N - 2 * t2 < N - 2 * t1 := by
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith [hup, hN, hA1ge6,
      mul_nonneg (by omega : (0 : ℤ) ≤ N + 1 - 2 * (N - 2 * t1))
        (by omega : (0 : ℤ) ≤ N + 5 + 2 * (N - 2 * t1))]
  have hA1leN : N - 2 * t1 ≤ N := by nlinarith [hlo, hA1ge6]
  constructor
  · -- certification ⟹ off the Pell set
    rintro ⟨ht1ge, hcert⟩
    have hfails : ¬ 0 < Ltsix N (N - 2 * t1) (N - 2 * t2) (2 * t3 - N)
        ((N - 2 * t1 - 2) ^ 2) := by
      intro hviol
      obtain ⟨z, hz0, hzN, hgt⟩ := six_fails_at ht1ge (by omega) ht3M (by omega)
        (by omega) (by omega) hviol
      exact absurd (hcert z hz0 hzN) (not_le.mpr hgt)
    refine ⟨?_, ?_, ?_⟩ <;> intro hpell
    · -- `v = 3` forces odd `N`
      have hodd : N % 2 = 1 := by
        by_contra hpar
        obtain ⟨k, hk⟩ : ∃ k : ℤ, N = 4 * k := ⟨N / 4, by omega⟩
        obtain ⟨j, hj⟩ : ∃ j : ℤ, N - 2 * t1 = 2 * j := ⟨(N - 2 * t1) / 2, by omega⟩
        obtain ⟨J1, hJ1⟩ : ∃ J1 : ℤ, J1 = j ^ 2 := ⟨_, rfl⟩
        obtain ⟨K1, hK1⟩ : ∃ K1 : ℤ, K1 = k ^ 2 := ⟨_, rfl⟩
        have hveq : (2 * (N - 2 * t1) - 2) ^ 2 - 3 * N ^ 2
            = 16 * J1 - 16 * j + 4 - 48 * K1 := by
          rw [hj, hk, hJ1, hK1]
          ring
        have hlin : 16 * J1 - 16 * j + 4 - 48 * K1 = -3 := by linarith [hpell, hveq]
        omega
      rcases hA2cls with ⟨hM0, hA2⟩ | ⟨hM0, hA2⟩ | ⟨hM0, hA2⟩
      · omega
      · exact hfails (six_law_in1_pos_odd (σ := 1) (Or.inl rfl) (by omega) hM0
          (by omega) hA1ge6 (by rw [show 2 * (N - 2 * t2) - 1 = N from by omega]; exact hup)
          (Or.inl (by rw [show 2 * (N - 2 * t2) - 1 = N from by omega]; linarith [hpell])))
      · exact hfails (six_law_in1_pos_odd (σ := -1) (Or.inr rfl) (by omega) hM0
          (by omega) hA1ge6
          (by rw [show 2 * (N - 2 * t2) - -1 = N from by omega]; exact hup)
          (Or.inl (by rw [show 2 * (N - 2 * t2) - -1 = N from by omega]; linarith [hpell])))
    · -- `v = 11` forces odd `N`
      have hodd : N % 2 = 1 := by
        by_contra hpar
        obtain ⟨k, hk⟩ : ∃ k : ℤ, N = 4 * k := ⟨N / 4, by omega⟩
        obtain ⟨j, hj⟩ : ∃ j : ℤ, N - 2 * t1 = 2 * j := ⟨(N - 2 * t1) / 2, by omega⟩
        obtain ⟨J1, hJ1⟩ : ∃ J1 : ℤ, J1 = j ^ 2 := ⟨_, rfl⟩
        obtain ⟨K1, hK1⟩ : ∃ K1 : ℤ, K1 = k ^ 2 := ⟨_, rfl⟩
        have hveq : (2 * (N - 2 * t1) - 2) ^ 2 - 3 * N ^ 2
            = 16 * J1 - 16 * j + 4 - 48 * K1 := by
          rw [hj, hk, hJ1, hK1]
          ring
        have hlin : 16 * J1 - 16 * j + 4 - 48 * K1 = -11 := by linarith [hpell, hveq]
        omega
      rcases hA2cls with ⟨hM0, hA2⟩ | ⟨hM0, hA2⟩ | ⟨hM0, hA2⟩
      · omega
      · exact hfails (six_law_in1_pos_odd (σ := 1) (Or.inl rfl) (by omega) hM0
          (by omega) hA1ge6 (by rw [show 2 * (N - 2 * t2) - 1 = N from by omega]; exact hup)
          (Or.inr (by rw [show 2 * (N - 2 * t2) - 1 = N from by omega]; linarith [hpell])))
      · exact hfails (six_law_in1_pos_odd (σ := -1) (Or.inr rfl) (by omega) hM0
          (by omega) hA1ge6
          (by rw [show 2 * (N - 2 * t2) - -1 = N from by omega]; exact hup)
          (Or.inr (by rw [show 2 * (N - 2 * t2) - -1 = N from by omega]; linarith [hpell])))
    · -- `v = 12` forces even `N`
      have hev : N % 2 = 0 := by
        by_contra hpar
        obtain ⟨i, hi⟩ : ∃ i : ℤ, N = 2 * i + 1 := ⟨N / 2, by omega⟩
        obtain ⟨j, hj⟩ : ∃ j : ℤ, N - 2 * t1 = 2 * j + 1 := ⟨(N - 2 * t1 - 1) / 2, by omega⟩
        obtain ⟨c, hc⟩ : ∃ c : ℤ, i * (i + 1) = 2 * c :=
          (Int.even_mul_succ_self i).exists_two_nsmul _
        obtain ⟨J1, hJ1⟩ : ∃ J1 : ℤ, J1 = j ^ 2 := ⟨_, rfl⟩
        have hveq : (2 * (N - 2 * t1) - 2) ^ 2 - 3 * N ^ 2 = 16 * J1 - 24 * c - 3 := by
          have h1 : N ^ 2 = 4 * (i * (i + 1)) + 1 := by rw [hi]; ring
          rw [hj, hJ1, h1, hc]
          ring
        have hlin : 16 * J1 - 24 * c - 3 = -12 := by linarith [hpell, hveq]
        omega
      rcases hA2cls with ⟨hM0, hA2⟩ | ⟨hM0, hA2⟩ | ⟨hM0, hA2⟩
      · exact hfails (six_law_in1_pos_even (k := (N - 2 * t2) / 2)
          (by omega) (by omega) hM0 (by omega) hA1ge6 (by linarith [hpell]))
      · omega
      · omega
  · -- off the Pell set ⟹ certification
    rintro ⟨h3, h11, h12⟩
    -- `N = 7` would force `A₁ = 7` and the Pell value `−3`
    have hN8 : 8 ≤ N := by
      by_contra hc
      have hN7 : N = 7 := by omega
      subst hN7
      have h7 : 7 - 2 * t1 ≤ 7 := by nlinarith [hlo, hA1ge6]
      have hA1eq : 7 - 2 * t1 = 7 := by omega
      refine h3 ?_
      rw [hA1eq]
      norm_num
    have hA1leN2 : N - 2 * t1 ≤ N - 2 := by
      by_contra hcon
      rw [not_le] at hcon
      have h1 : N - 2 * t1 ≤ N := hA1leN
      have heq : N - 2 * t1 = N := by omega
      nlinarith [hlo, heq, hN8,
        mul_nonneg (by omega : (0 : ℤ) ≤ N - 8) (by omega : (0 : ℤ) ≤ N)]
    have ht1ge : 1 ≤ t1 := by omega
    refine ⟨ht1ge, six_certifies ht1ge (by omega) ht3M (by omega) (by omega)
      (six_law_W_pos hN ?_ (by omega) (by omega) hlo (by omega)) ?_ ?_ ?_ ?_⟩
    · omega
    · -- the inner `A₂` condition
      refine six_law_in2 hN8 hA1ge6 ?_ hlo hup
      rcases hA2cls with ⟨hM0, hA2⟩ | ⟨hM0, hA2⟩ | ⟨hM0, hA2⟩
      · exact Or.inl ⟨hM0, by omega⟩
      · exact Or.inr (Or.inl ⟨hM0, by omega⟩)
      · exact Or.inr (Or.inr ⟨hM0, by omega⟩)
    · -- the outer `A₂` condition (`six_right`)
      rw [Lsix_right]
      exact six_right (by omega) (by omega) ⟨N - t3, by omega⟩ (by omega) (by omega)
        (by omega)
    · -- the inner `A₁` condition, off the Pell set
      rcases hA2cls with ⟨hM0, hA2⟩ | ⟨hM0, hA2⟩ | ⟨hM0, hA2⟩
      · refine six_law_in1_nonpos_even (k := (N - 2 * t2) / 2) (j := (N - 2 * t1) / 2)
          (by omega) (by omega) hM0 (by omega) hA1ge6 (by omega) hlo ?_
        intro heq
        exact h12 (by linarith [heq])
      · refine six_law_in1_nonpos_odd (σ := 1) (i := (N - 1) / 2)
          (j := (N - 2 * t1 - 1) / 2) (Or.inl rfl) (by omega) hM0 (by omega) hA1ge6
          (by omega) (by omega) ?_ ?_ ?_ ?_ <;>
          rw [show 2 * (N - 2 * t2) - 1 = N from by omega]
        · exact hlo
        · exact hup
        · intro heq
          exact h3 (by linarith [heq])
        · intro heq
          exact h11 (by linarith [heq])
      · refine six_law_in1_nonpos_odd (σ := -1) (i := (N - 1) / 2)
          (j := (N - 2 * t1 - 1) / 2) (Or.inr rfl) (by omega) hM0 (by omega) hA1ge6
          (by omega) (by omega) ?_ ?_ ?_ ?_ <;>
          rw [show 2 * (N - 2 * t2) - -1 = N from by omega]
        · exact hlo
        · exact hup
        · intro heq
          exact h3 (by linarith [heq])
        · intro heq
          exact h11 (by linarith [heq])
    · -- the outer `A₁` condition
      rcases hA2cls with ⟨hM0, hA2⟩ | ⟨hM0, hA2⟩ | ⟨hM0, hA2⟩
      · exact six_law_out1_even (k := (N - 2 * t2) / 2) (by omega) (by omega) hM0
          (by omega) hA1ge6 hup hlo
      · refine six_law_out1_odd (σ := 1) (Or.inl rfl) (by omega) hM0 (by omega) hA1ge6
          ?_ ?_ <;> rw [show 2 * (N - 2 * t2) - 1 = N from by omega]
        · exact hup
        · exact hlo
      · refine six_law_out1_odd (σ := -1) (Or.inr rfl) (by omega) hM0 (by omega) hA1ge6
          ?_ ?_ <;> rw [show 2 * (N - 2 * t2) - -1 = N from by omega]
        · exact hup
        · exact hlo

/-! ## The law, nearest-rounding form -/

/-- The `t₁`-target `N(2−√3)/4 = N·sin²(π/12)` is irrational for `N ≠ 0`. -/
lemma target3_irrational {N : ℤ} (hN : N ≠ 0) :
    Irrational ((N : ℝ) * (2 - Real.sqrt 3) / 4) := by
  have h1 : Irrational (Real.sqrt 3) := by
    simpa using (Nat.prime_three).irrational_sqrt
  have h2 : Irrational ((N : ℝ) * Real.sqrt 3) := h1.intCast_mul hN
  have h3 : Irrational ((N : ℝ) * Real.sqrt 3 / 4) :=
    h2.div_intCast (by norm_num : (4 : ℤ) ≠ 0)
  have h4 : Irrational (((N : ℚ) / 2 : ℚ) - (N : ℝ) * Real.sqrt 3 / 4) :=
    h3.ratCast_sub (q := ((N : ℚ) / 2))
  convert h4 using 1
  push_cast
  ring

/-- Hence the target is never a half-integer. -/
lemma target3_ne_half {N : ℤ} (hN : N ≠ 0) (k : ℤ) :
    (N : ℝ) * (2 - Real.sqrt 3) / 4 ≠ (k : ℝ) + 1 / 2 := by
  intro h
  have h2 := target3_irrational hN
  rw [h] at h2
  exact (Rat.not_irrational ((k : ℚ) + 1 / 2)) (by push_cast at h2 ⊢; exact h2)

/-- `round((a : ℝ)/4) = ⌊(a+2)/4⌋`. -/
lemma round_intCast_div_four (a : ℤ) : round ((a : ℝ) / 4) = (a + 2) / 4 := by
  rw [round_eq,
    show (a : ℝ) / 4 + 1 / 2 = ((a + 2 : ℤ) : ℝ) / 4 from by push_cast; ring,
    Int.floor_eq_iff]
  constructor
  · have h : 4 * ((a + 2) / 4) ≤ a + 2 := by omega
    have hR : 4 * (((a + 2) / 4 : ℤ) : ℝ) ≤ ((a + 2 : ℤ) : ℝ) := by exact_mod_cast h
    linarith
  · have h : a + 2 < 4 * ((a + 2) / 4) + 4 := by omega
    have hR : ((a + 2 : ℤ) : ℝ) < 4 * (((a + 2) / 4 : ℤ) : ℝ) + 4 := by exact_mod_cast h
    linarith

/-- `round((a : ℝ)/2) = ⌊(a+1)/2⌋`. -/
lemma round_intCast_div_two (a : ℤ) : round ((a : ℝ) / 2) = (a + 1) / 2 := by
  rw [round_eq,
    show (a : ℝ) / 2 + 1 / 2 = ((a + 1 : ℤ) : ℝ) / 2 from by push_cast; ring,
    Int.floor_eq_iff]
  constructor
  · have h : 2 * ((a + 1) / 2) ≤ a + 1 := by omega
    have hR : 2 * (((a + 1) / 2 : ℤ) : ℝ) ≤ ((a + 1 : ℤ) : ℝ) := by exact_mod_cast h
    linarith
  · have h : a + 1 < 2 * ((a + 1) / 2) + 2 := by omega
    have hR : ((a + 1 : ℤ) : ℝ) < 2 * (((a + 1) / 2 : ℤ) : ℝ) + 2 := by exact_mod_cast h
    linarith

set_option maxHeartbeats 3200000 in
-- Seven node conversions and two square-comparisons around `√3`.
/-- **`thm:dsixlaw`.**  For `n ≥ 8` with `n ≢ 3 (mod 4)`, let `t` be the
nearest rounding of the `d = 6` Chebyshev targets (`round` breaks the
immaterial central tie).  Then `t 1 ≥ 1` and `|D_P(z)| ≤ 1` at every integer
`z ∈ [0, n−1]` — nearest rounding certifies — **iff**

  `(2A₁ − 2)² − 3N² ∉ {−3, −11, −12}`,  `N = n−1`, `A₁ = N − 2·t 1`.

The failures form four orbits of `(2+√3)²` in `ℤ[√3]`: `n = 53, 725, …`
(`−12`); `n = 8, 98, …` (`−3`); `n = 38, 516, …` and `n = 68, 934, …`
(`−11`); in particular nearest rounding fails infinitely often at `d = 6`,
with logarithmic frequency. -/
theorem six_nearest_law {n : ℕ} (hn : 8 ≤ n) (hmod : n % 4 ≠ 3) {t : ℕ → ℤ}
    (ht : ∀ k, k ≤ 6 → t k = round (((n : ℝ) - 1) * Real.sin (k * Real.pi / 12) ^ 2)) :
    (1 ≤ t 1 ∧ ∀ z : ℤ, 0 ≤ z → z ≤ (n : ℤ) - 1 →
        |(DP 6 (fun i => (t i : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1)
      ↔ (2 * ((n : ℤ) - 1 - 2 * t 1) - 2) ^ 2 - 3 * ((n : ℤ) - 1) ^ 2 ≠ -3 ∧
        (2 * ((n : ℤ) - 1 - 2 * t 1) - 2) ^ 2 - 3 * ((n : ℤ) - 1) ^ 2 ≠ -11 ∧
        (2 * ((n : ℤ) - 1 - 2 * t 1) - 2) ^ 2 - 3 * ((n : ℤ) - 1) ^ 2 ≠ -12 := by
  have hN7 : (7 : ℤ) ≤ (n : ℤ) - 1 := by
    have : (8 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    omega
  have hNr : (((n : ℤ) - 1 : ℤ) : ℝ) = (n : ℝ) - 1 := by push_cast; ring
  have hmodZ : (n : ℤ) % 4 ≠ 3 := by omega
  have hNR7 : (7 : ℝ) ≤ (n : ℝ) - 1 := by rw [← hNr]; exact_mod_cast hN7
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3lo : (1.7 : ℝ) ≤ Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hs3hi : Real.sqrt 3 ≤ 1.8 := by nlinarith [Real.sqrt_nonneg 3]
  -- the seven node values
  have h0 : t 0 = 0 := by
    rw [ht 0 (by omega),
      show ((0 : ℕ) : ℝ) * Real.pi / 12 = 0 from by push_cast; ring]
    simp
  have h1t : t 1 = round (((n : ℝ) - 1) * (2 - Real.sqrt 3) / 4) := by
    rw [ht 1 (by omega),
      show ((1 : ℕ) : ℝ) * Real.pi / 12 = Real.pi / 12 from by push_cast; ring,
      sin_sq_six_one]
    ring_nf
  have h2t : t 2 = ((n : ℤ) + 1) / 4 := by
    rw [ht 2 (by omega),
      show ((2 : ℕ) : ℝ) * Real.pi / 12 = Real.pi / 6 from by push_cast; ring,
      sin_sq_six_two,
      show ((n : ℝ) - 1) * (1 / 4) = (((n : ℤ) - 1 : ℤ) : ℝ) / 4 from by push_cast; ring,
      round_intCast_div_four]
    omega
  have h3t : t 3 = ((n : ℤ) - 1 + 1) / 2 := by
    rw [ht 3 (by omega),
      show ((3 : ℕ) : ℝ) * Real.pi / 12 = Real.pi / 4 from by push_cast; ring,
      sin_sq_six_three,
      show ((n : ℝ) - 1) * (1 / 2) = (((n : ℤ) - 1 : ℤ) : ℝ) / 2 from by push_cast; ring,
      round_intCast_div_two]
  have h4t : t 4 = ((n : ℤ) - 1) - ((n : ℤ) + 1) / 4 := by
    rw [ht 4 (by omega),
      show ((4 : ℕ) : ℝ) * Real.pi / 12 = Real.pi / 3 from by push_cast; ring,
      sin_sq_six_four,
      show ((n : ℝ) - 1) * (3 / 4) = ((3 * ((n : ℤ) - 1) : ℤ) : ℝ) / 4 from by
        push_cast; ring,
      round_intCast_div_four]
    rcases (show (n : ℤ) % 4 = 0 ∨ (n : ℤ) % 4 = 1 ∨ (n : ℤ) % 4 = 2 from by omega)
      with h | h | h <;> omega
  have h5t : t 5 = ((n : ℤ) - 1) - t 1 := by
    rw [ht 5 (by omega),
      show ((5 : ℕ) : ℝ) * Real.pi / 12 = 5 * Real.pi / 12 from by push_cast; ring,
      sin_sq_six_five,
      show ((n : ℝ) - 1) * ((2 + Real.sqrt 3) / 4)
        = (((n : ℤ) - 1 : ℤ) : ℝ) - ((n : ℝ) - 1) * (2 - Real.sqrt 3) / 4 from by
        rw [hNr]; ring,
      round_sub_of_ne_half (fun k => by
        rw [show ((n : ℝ) - 1) = (((n : ℤ) - 1 : ℤ) : ℝ) from hNr.symm]
        exact target3_ne_half (by omega) k),
      h1t]
  have h6 : t 6 = (n : ℤ) - 1 := by
    rw [ht 6 (by omega),
      show ((6 : ℕ) : ℝ) * Real.pi / 12 = Real.pi / 2 from by push_cast; ring,
      Real.sin_pi_div_two]
    rw [show ((n : ℝ) - 1) * 1 ^ 2 = (((n : ℤ) - 1 : ℤ) : ℝ) from by rw [hNr]; ring]
    exact round_intCast (α := ℝ) _
  -- the nearest window for `A₁ = N − 2·t 1`
  have habs : |(t 1 : ℝ) - ((n : ℝ) - 1) * (2 - Real.sqrt 3) / 4| ≤ 1 / 2 := by
    rw [h1t, abs_sub_comm]
    exact abs_sub_round _
  have hstrict : |(t 1 : ℝ) - ((n : ℝ) - 1) * (2 - Real.sqrt 3) / 4| < 1 / 2 := by
    rcases lt_or_eq_of_le habs with h | h
    · exact h
    · exfalso
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp h with h' | h'
      · refine target3_ne_half (show (n : ℤ) - 1 ≠ 0 by omega) (t 1 - 1) ?_
        rw [hNr]
        push_cast
        linarith
      · refine target3_ne_half (show (n : ℤ) - 1 ≠ 0 by omega) (t 1) ?_
        rw [hNr]
        linarith
  have hAG : |((((n : ℤ) - 1) - 2 * t 1 : ℤ) : ℝ) - ((n : ℝ) - 1) * Real.sqrt 3 / 2| < 1 := by
    have hexp : ((((n : ℤ) - 1) - 2 * t 1 : ℤ) : ℝ) - ((n : ℝ) - 1) * Real.sqrt 3 / 2
        = -2 * ((t 1 : ℝ) - ((n : ℝ) - 1) * (2 - Real.sqrt 3) / 4) := by
      push_cast
      ring
    rw [hexp, abs_mul, abs_neg]
    rw [show |(2 : ℝ)| = 2 from abs_of_pos (by norm_num)]
    linarith [hstrict]
  have hA1ge : (5 : ℝ) < ((((n : ℤ) - 1) - 2 * t 1 : ℤ) : ℝ) := by
    rw [abs_lt] at hAG
    nlinarith [hAG.1, hNR7, hs3lo]
  have hA1pos : 0 ≤ ((n : ℤ) - 1) - 2 * t 1 := by
    have : (0 : ℝ) < ((((n : ℤ) - 1) - 2 * t 1 : ℤ) : ℝ) := by linarith
    exact_mod_cast this.le
  have hGsq : (((n : ℝ) - 1) * Real.sqrt 3 / 2) ^ 2 = 3 * ((n : ℝ) - 1) ^ 2 / 4 := by
    linear_combination (((n : ℝ) - 1) ^ 2 / 4) * hs3
  have hGpos : 0 < ((n : ℝ) - 1) * Real.sqrt 3 / 2 := by nlinarith [hNR7, hs3lo]
  have hw1 : 4 * (((n : ℤ) - 1) - 2 * t 1 - 1) ^ 2 < 3 * ((n : ℤ) - 1) ^ 2 := by
    have hup' : ((((n : ℤ) - 1) - 2 * t 1 : ℤ) : ℝ) - 1
        < ((n : ℝ) - 1) * Real.sqrt 3 / 2 := by
      rw [abs_lt] at hAG
      linarith [hAG.1]
    have hnn : (0 : ℝ) ≤ ((((n : ℤ) - 1) - 2 * t 1 : ℤ) : ℝ) - 1 := by linarith
    have hsq : (((((n : ℤ) - 1) - 2 * t 1 : ℤ) : ℝ) - 1) ^ 2
        < (((n : ℝ) - 1) * Real.sqrt 3 / 2) ^ 2 := by
      nlinarith [hup', hnn, hGpos]
    rw [hGsq] at hsq
    have hZ : 4 * ((((( (n : ℤ) - 1) - 2 * t 1 : ℤ)) : ℝ) - 1) ^ 2 < 3 * ((n : ℝ) - 1) ^ 2 := by
      linarith
    rw [← hNr] at hZ
    exact_mod_cast hZ
  have hw2 : 3 * ((n : ℤ) - 1) ^ 2 < 4 * (((n : ℤ) - 1) - 2 * t 1 + 1) ^ 2 := by
    have hlo' : ((n : ℝ) - 1) * Real.sqrt 3 / 2
        < ((((n : ℤ) - 1) - 2 * t 1 : ℤ) : ℝ) + 1 := by
      rw [abs_lt] at hAG
      linarith [hAG.2]
    have hsq : (((n : ℝ) - 1) * Real.sqrt 3 / 2) ^ 2
        < (((((n : ℤ) - 1) - 2 * t 1 : ℤ) : ℝ) + 1) ^ 2 := by
      nlinarith [hlo', hGpos]
    rw [hGsq] at hsq
    have hZ : 3 * ((n : ℝ) - 1) ^ 2
        < 4 * ((((((n : ℤ) - 1) - 2 * t 1 : ℤ)) : ℝ) + 1) ^ 2 := by
      linarith
    rw [← hNr] at hZ
    exact_mod_cast hZ
  -- transport to `sixNodes` and apply the window form
  have hcongr : DP 6 (fun i => (t i : ℝ))
      = DP 6 (fun i =>
          ((sixNodes ((n : ℤ) - 1) (t 1) ((((n : ℤ) - 1) + 2) / 4)
            ((((n : ℤ) - 1) + 1) / 2) i : ℤ) : ℝ)) := by
    refine DP_congr fun i hi => ?_
    have hi6 : i ≤ 6 := by have := Finset.mem_range.mp hi; omega
    interval_cases i
    · rw [h0, sixNodes_zero]
    · rw [sixNodes_one]
    · rw [h2t, sixNodes_two]
      norm_num
      congr 1
      omega
    · rw [h3t, sixNodes_three]
    · rw [h4t, sixNodes_four]
      norm_num
      congr 1
      omega
    · rw [h5t, sixNodes_five]
    · rw [h6, sixNodes_six]
  rw [show (∀ z : ℤ, 0 ≤ z → z ≤ (n : ℤ) - 1 →
      |(DP 6 (fun i => (t i : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1)
    = (∀ z : ℤ, 0 ≤ z → z ≤ (n : ℤ) - 1 →
      |(DP 6 (fun i =>
        ((sixNodes ((n : ℤ) - 1) (t 1) ((((n : ℤ) - 1) + 2) / 4)
          ((((n : ℤ) - 1) + 1) / 2) i : ℤ) : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1)
    from by rw [hcongr]]
  exact six_nearest_law_core hN7 (by omega) hA1pos hw1 hw2

/-- **Orbit bookkeeping**: solutions of the norm forms `X² − 3N² = c`
propagate along multiplication by the fundamental unit square
`(2+√3)² = 7 + 4√3`, which is what organises the failures of
`six_nearest_law` into the four orbits `n = 53, 725, 10085, …`;
`8, 98, 1352, …`; `38, 516, 7174, …`; `68, 934, 12996, …` (consecutive
failures in ratio `(2+√3)² ≈ 13.93`, hence logarithmic frequency). -/
lemma six_law_orbit_step {X N c : ℤ} (h : X ^ 2 - 3 * N ^ 2 = c) :
    (7 * X + 12 * N) ^ 2 - 3 * (4 * X + 7 * N) ^ 2 = c := by
  linear_combination h

end ApproxDegOr
