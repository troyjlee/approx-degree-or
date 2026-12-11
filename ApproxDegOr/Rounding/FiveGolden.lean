import ApproxDegOr.Rounding.FiveCase

set_option linter.style.header false

/-!
# The golden degeneracies at `d = 5` (`rem:dfive`): the Fibonacci–Lucas family

For `N ≡ 0 (mod 4)`, write `N = 4h`, `H = N/2 = 2h`.  On the solutions of
the Fibonacci–Lucas Pell equation

  `L² − 5H² = −4`  (here in halved form `L² = 20h² − 4`),

with `H` even — `H = F₃, F₉, F₁₅, … = 2, 34, 610, 10946, …`, i.e.
`N = 4, 68, 1220, 21892, …`, consecutive members in ratio `φ⁶`
(`five_golden_orbit_step`) — the `d = 5` trapping conditions degenerate:
setting `4X = H − 2 + L` (an integer by parity, `five_golden_sol`; it is
`⌊H(1+√5)/4⌋ = ⌊g₁⌋`, `five_golden_floor`), **all four symmetric roundings
certify simultaneously** (`five_golden_degeneracy`): for `a₁ ∈ {X, X+1}` and
`a₂ ∈ {X−h, X−h+1}`, the rounding `{0, H−a₁, H−a₂, H+a₂, H+a₁, N}` satisfies
`|D_P(z)| ≤ 1` at every grid integer.

The degeneracy is exact: at the low corner `(X, X−h)` both *outer* trapping
conditions vanish identically (`Q̃(−A₁−2) = Q̃(A₂+2) = 0` — the paper's
"both meeting their bounds"), at the high corner `(X+1, X−h+1)` both *inner*
ones vanish, and each off-diagonal corner has one of each.  Every one of the
twenty conditions reduces by `linear_combination (±h or 1±h)·pell` to an
explicit product such as `16h(2X−h)` or `−16(h+1)(2X−h+3)`, whose sign is
immediate from the window `6h−2 ≤ 4X ≤ 8h−8`.  (The head `N = 4` of the
family is degenerate — `n = 5 < d+1` — so the theorem takes `h ≥ 5`;
the first genuine member is `N = 68`, where the boundary sits at
`a₁ = X = 27`, matching the paper's computation.)
-/

namespace ApproxDegOr

open Real Finset Polynomial

/-- **Orbit step.**  Solutions of the halved Fibonacci–Lucas equation
propagate along multiplication by `φ⁶ = 9 + 4√5` (on `(L, H)`; here `H = 2h`):
`(L, h) ↦ (9L + 40h, 2L + 9h)`, which generates the family
`(4, 1) ↦ (76, 17) ↦ (1364, 305) ↦ …`, i.e. `N = 4, 68, 1220, 21892, …` with
recurrence `N_{k+1} = 18N_k − N_{k−1}`. -/
lemma five_golden_orbit_step {L h : ℤ} (hpell : L ^ 2 = 20 * h ^ 2 - 4) :
    (9 * L + 40 * h) ^ 2 = 20 * (2 * L + 9 * h) ^ 2 - 4 := by
  linear_combination hpell

/-- **Parity bookkeeping**: on the even-`H` family the quadratic-root integer
`X` with `4X = H − 2 + L` exists. -/
lemma five_golden_sol {h L : ℤ} (hL : 0 ≤ L) (hpell : L ^ 2 = 20 * h ^ 2 - 4) :
    ∃ X : ℤ, 4 * X = 2 * h - 2 + L := by
  -- `L` is even, `L = 2l` with `l² = 5h² − 1`; then `h` is odd and `l ≡ 2 (mod 4)`
  obtain ⟨l, rfl⟩ : ∃ l : ℤ, L = 2 * l := by
    rcases Int.even_or_odd L with ⟨l, hl⟩ | ⟨l, hl⟩
    · exact ⟨l, by omega⟩
    · exfalso
      obtain rfl : L = 2 * l + 1 := by omega
      obtain ⟨J, hJ⟩ : ∃ J : ℤ, J = l ^ 2 + l := ⟨_, rfl⟩
      obtain ⟨K, hK⟩ : ∃ K : ℤ, K = h ^ 2 := ⟨_, rfl⟩
      have h1 : 4 * J + 1 = 20 * K - 4 := by
        rw [hJ, hK]
        linear_combination hpell
      omega
  have hle : (0 : ℤ) ≤ l := by omega
  have hl2 : l ^ 2 = 5 * h ^ 2 - 1 := by nlinarith [hpell]
  -- `h` odd: otherwise `l² ≡ −1 (mod 4)`
  have hodd : h % 2 = 1 := by
    rcases Int.even_or_odd h with ⟨p, hp⟩ | ⟨p, hp⟩
    · exfalso
      obtain ⟨J, hJ⟩ : ∃ J : ℤ, J = l ^ 2 := ⟨_, rfl⟩
      obtain ⟨K, hK⟩ : ∃ K : ℤ, K = p ^ 2 := ⟨_, rfl⟩
      have hsq : h ^ 2 = 4 * p ^ 2 := by rw [hp]; ring
      have h1 : J = 20 * K - 1 := by
        rw [hJ, hK, hl2, hsq]
        ring
      -- `J = l²` is `≡ 0` or `1 (mod 4)`, but `20K − 1 ≡ 3`
      rcases Int.even_or_odd l with ⟨q, hq⟩ | ⟨q, hq⟩
      · obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = q ^ 2 := ⟨_, rfl⟩
        have h2 : J = 4 * Q := by rw [hJ, hQ, hq]; ring
        omega
      · obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = q ^ 2 + q := ⟨_, rfl⟩
        have h2 : J = 4 * Q + 1 := by rw [hJ, hQ, hq]; ring
        omega
    · omega
  -- `l` even: `l² = 5h² − 1 ≡ 0 (mod 4)` for odd `h`
  have hleven : l % 2 = 0 := by
    rcases Int.even_or_odd l with ⟨q, hq⟩ | ⟨q, hq⟩
    · omega
    · exfalso
      obtain ⟨p, hp⟩ : ∃ p : ℤ, h = 2 * p + 1 := ⟨(h - 1) / 2, by omega⟩
      obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = q ^ 2 + q := ⟨_, rfl⟩
      obtain ⟨P, hP⟩ : ∃ P : ℤ, P = p ^ 2 + p := ⟨_, rfl⟩
      have hsq : l ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hq]; ring
      have hsq2 : h ^ 2 = 4 * (p ^ 2 + p) + 1 := by rw [hp]; ring
      have h1 : 4 * Q + 1 = 20 * P + 4 := by
        rw [hQ, hP]
        linear_combination hl2 - hsq + 5 * hsq2
      omega
  exact ⟨(2 * h - 2 + 2 * l) / 4, by omega⟩

/-- The degeneracy point is the floor of the golden target
`g₁ = H(1+√5)/4`. -/
lemma five_golden_floor {h L X : ℤ} (hh : 1 ≤ h) (hL : 0 ≤ L)
    (hpell : L ^ 2 = 20 * h ^ 2 - 4) (hX : 4 * X = 2 * h - 2 + L) :
    X = ⌊(2 * h : ℤ) * (1 + Real.sqrt 5) / 4⌋ := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hLpos : 0 < L := by nlinarith [hpell, hh]
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  -- `L < 2√5·h < L + 2`
  have hG0 : (0 : ℝ) < 2 * Real.sqrt 5 * (h : ℝ) := by positivity
  have h2 : ((L : ℝ)) ^ 2 = 20 * (h : ℝ) ^ 2 - 4 := by exact_mod_cast hpell
  have hup : (L : ℝ) < 2 * Real.sqrt 5 * (h : ℝ) := by
    by_contra hcon
    rw [not_lt] at hcon
    have h1 : (0 : ℝ) ≤ ((L : ℝ) - 2 * Real.sqrt 5 * (h : ℝ))
        * ((L : ℝ) + 2 * Real.sqrt 5 * (h : ℝ)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [h1, h2, hs5, hhR]
  have hdn : 2 * Real.sqrt 5 * (h : ℝ) < (L : ℝ) + 2 := by
    by_contra hcon
    rw [not_lt] at hcon
    have h1 : (0 : ℝ) ≤ (2 * Real.sqrt 5 * (h : ℝ) - ((L : ℝ) + 2))
        * (2 * Real.sqrt 5 * (h : ℝ) + ((L : ℝ) + 2)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [h1, h2, hs5, hLR]
  symm
  rw [Int.floor_eq_iff]
  have hXR : ((X : ℤ) : ℝ) = ((2 * (h : ℝ) - 2 + (L : ℝ)) / 4) := by
    have : ((4 * X : ℤ) : ℝ) = ((2 * h - 2 + L : ℤ) : ℝ) := by exact_mod_cast hX
    push_cast at this
    linarith
  constructor
  · rw [hXR]
    push_cast
    nlinarith [hdn, hhR]
  · rw [hXR]
    push_cast
    nlinarith [hup, hhR]

set_option maxHeartbeats 3200000 in
-- Four corners, six certificate obligations each; every trapping value
-- reduces to an explicit product by one `linear_combination` of the Pell
-- relation.
/-- **`rem:dfive`: the golden degeneracies, exactly.**  On the Fibonacci–Lucas
family (`N = 4h`, `L² = 20h² − 4`, `4X = 2h − 2 + L`), **all four symmetric
roundings certify simultaneously**: for either choice `a₁ ∈ {X, X+1}` and
either choice `a₂ ∈ {X−h, X−h+1}`, the symmetric rounding
`{0, 2h−a₁, 2h−a₂, 2h+a₂, 2h+a₁, 4h}` satisfies `|D_P(z)| ≤ 1` at every
integer `z ∈ [0, 4h]` — four optimal alternation sets at once. -/
theorem five_golden_degeneracy {h L X : ℤ} (hh : 5 ≤ h) (hL : 0 ≤ L)
    (hpell : L ^ 2 = 20 * h ^ 2 - 4) (hX : 4 * X = 2 * h - 2 + L)
    {a1 a2 : ℤ} (ha1 : a1 = X ∨ a1 = X + 1) (ha2 : a2 = X - h ∨ a2 = X - h + 1) :
    ∀ z : ℤ, 0 ≤ z → z ≤ 4 * h →
      |(DP 5 (fun i => ((fiveNodes (4 * h) (2 * h - a1) (2 * h - a2) i : ℤ) : ℝ))).eval
        ((z : ℤ) : ℝ)| ≤ 1 := by
  obtain rfl : L = 4 * X - 2 * h + 2 := by omega
  -- the window `6h − 2 ≤ 4X ≤ 8h − 8`, from `2H ≤ L ≤ 3H − 6`
  have hXlo : 6 * h - 2 ≤ 4 * X := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [hpell, hh, hL,
      mul_nonneg (by omega : (0 : ℤ) ≤ 4 * h - 1 - (4 * X - 2 * h + 2))
        (by omega : (0 : ℤ) ≤ 4 * h - 1 + (4 * X - 2 * h + 2))]
  have hXhi : 4 * X ≤ 8 * h - 8 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [hpell, hh,
      mul_nonneg (by omega : (0 : ℤ) ≤ (4 * X - 2 * h + 2) - (6 * h - 5))
        (by omega : (0 : ℤ) ≤ (4 * X - 2 * h + 2) + (6 * h - 5))]
  have hA1eq0 : (4 * h : ℤ) - 2 * (2 * h - X) = 2 * X := by ring
  have hA1eq1 : (4 * h : ℤ) - 2 * (2 * h - (X + 1)) = 2 * (X + 1) := by ring
  have hA2eq0 : (4 * h : ℤ) - 2 * (2 * h - (X - h)) = 2 * (X - h) := by ring
  have hA2eq1 : (4 * h : ℤ) - 2 * (2 * h - (X - h + 1)) = 2 * (X - h + 1) := by ring
  rcases ha1 with ha | ha <;> rcases ha2 with hb | hb <;> rw [ha, hb]
  · -- corner `(X, X−h)`: both outer conditions vanish
    refine five_certifies (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      rw [hA1eq0, hA2eq0]
    · -- `Etil > 0`
      have hkey : 2 * Etil (4 * h) (2 * X) (2 * (X - h))
          = 8 * h * (1 + 2 * X - h + 2 * h ^ 2) := by
        simp only [Etil]
        linear_combination (-h) * hpell
      nlinarith [hkey, hh, hXlo]
    · omega
    · have hkey : Qtil (4 * h) (2 * X) (2 * (X - h)) (-(2 * X) + 2)
          = 16 * h * (2 * X - h) := by
        simp only [Qtil, Etil]
        linear_combination (-h) * hpell
      rw [hkey]
      exact mul_nonneg (by omega) (by omega)
    · have hkey : Qtil (4 * h) (2 * X) (2 * (X - h)) (2 * (X - h) - 2)
          = 16 * h * (2 * X - h) := by
        simp only [Qtil, Etil]
        linear_combination (-h) * hpell
      rw [hkey]
      exact mul_nonneg (by omega) (by omega)
    · have hkey : Qtil (4 * h) (2 * X) (2 * (X - h)) (-(2 * X) - 2) = 0 := by
        simp only [Qtil, Etil]
        linear_combination (-h) * hpell
      exact hkey.le
    · have hkey : Qtil (4 * h) (2 * X) (2 * (X - h)) (2 * (X - h) + 2) = 0 := by
        simp only [Qtil, Etil]
        linear_combination (-h) * hpell
      exact hkey.le
  · -- corner `(X, X−h+1)`
    refine five_certifies (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      rw [hA1eq0, hA2eq1]
    · have hkey : 2 * Etil (4 * h) (2 * X) (2 * (X - h + 1))
          = 8 * (2 * h + 1) * (h - 1) * (h + 1) := by
        simp only [Etil]
        linear_combination (1 - h) * hpell
      nlinarith [hkey, hh]
    · omega
    · have hkey : Qtil (4 * h) (2 * X) (2 * (X - h + 1)) (-(2 * X) + 2)
          = 16 * (h + 1) * (2 * X - h - 1) := by
        simp only [Qtil, Etil]
        linear_combination (-h) * hpell
      rw [hkey]
      exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    · have hkey : Qtil (4 * h) (2 * X) (2 * (X - h + 1)) (2 * (X - h + 1) - 2) = 0 := by
        simp only [Qtil, Etil]
        linear_combination (-h) * hpell
      exact hkey.ge
    · have hkey : Qtil (4 * h) (2 * X) (2 * (X - h + 1)) (-(2 * X) - 2) = 0 := by
        simp only [Qtil, Etil]
        linear_combination (-h) * hpell
      exact hkey.le
    · have hkey : Qtil (4 * h) (2 * X) (2 * (X - h + 1)) (2 * (X - h + 1) + 2)
          = -(16 * (h + 1) * (2 * X - h + 3)) := by
        simp only [Qtil, Etil]
        linear_combination (-h) * hpell
      rw [hkey]
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega))
  · -- corner `(X+1, X−h)`
    refine five_certifies (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      rw [hA1eq1, hA2eq0]
    · have hkey : 2 * Etil (4 * h) (2 * (X + 1)) (2 * (X - h))
          = 8 * (2 * h - 1) * (h - 1) * (h + 1) := by
        simp only [Etil]
        linear_combination (-(1 + h)) * hpell
      nlinarith [hkey, hh]
    · omega
    · have hkey : Qtil (4 * h) (2 * (X + 1)) (2 * (X - h)) (-(2 * (X + 1)) + 2) = 0 := by
        simp only [Qtil, Etil]
        linear_combination (-h) * hpell
      exact hkey.ge
    · have hkey : Qtil (4 * h) (2 * (X + 1)) (2 * (X - h)) (2 * (X - h) - 2)
          = 16 * (h - 1) * (2 * X - h - 1) := by
        simp only [Qtil, Etil]
        linear_combination (-h) * hpell
      rw [hkey]
      exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    · have hkey : Qtil (4 * h) (2 * (X + 1)) (2 * (X - h)) (-(2 * (X + 1)) - 2)
          = -(16 * (h - 1) * (2 * X - h + 3)) := by
        simp only [Qtil, Etil]
        linear_combination (-h) * hpell
      rw [hkey]
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega))
    · have hkey : Qtil (4 * h) (2 * (X + 1)) (2 * (X - h)) (2 * (X - h) + 2) = 0 := by
        simp only [Qtil, Etil]
        linear_combination (-h) * hpell
      exact hkey.le
  · -- corner `(X+1, X−h+1)`: both inner conditions vanish
    refine five_certifies (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      rw [hA1eq1, hA2eq1]
    · have hkey : 2 * Etil (4 * h) (2 * (X + 1)) (2 * (X - h + 1))
          = 8 * h * (2 * h ^ 2 + h - 2 * X - 1) := by
        simp only [Etil]
        linear_combination (-h) * hpell
      nlinarith [hkey, hh, hXhi]
    · omega
    · have hkey : Qtil (4 * h) (2 * (X + 1)) (2 * (X - h + 1)) (-(2 * (X + 1)) + 2) = 0 := by
        simp only [Qtil, Etil]
        linear_combination (-h) * hpell
      exact hkey.ge
    · have hkey : Qtil (4 * h) (2 * (X + 1)) (2 * (X - h + 1)) (2 * (X - h + 1) - 2) = 0 := by
        simp only [Qtil, Etil]
        linear_combination (-h) * hpell
      exact hkey.ge
    · have hkey : Qtil (4 * h) (2 * (X + 1)) (2 * (X - h + 1)) (-(2 * (X + 1)) - 2)
          = -(16 * h * (2 * X - h + 2)) := by
        simp only [Qtil, Etil]
        linear_combination (-h) * hpell
      rw [hkey]
      exact neg_nonpos.mpr (mul_nonneg (by omega) (by omega))
    · have hkey : Qtil (4 * h) (2 * (X + 1)) (2 * (X - h + 1)) (2 * (X - h + 1) + 2)
          = -(16 * h * (2 * X - h + 2)) := by
        simp only [Qtil, Etil]
        linear_combination (-h) * hpell
      rw [hkey]
      exact neg_nonpos.mpr (mul_nonneg (by omega) (by omega))

end ApproxDegOr
