import ApproxDegOr.Rounding.SixLaw
import ApproxDegOr.Rounding.FiveGolden

set_option linter.style.header false

/-!
# Orbit completeness for the Pell laws (`thm:dsixlaw`, `rem:dfive`)

`six_law_orbit_step` and `five_golden_orbit_step` show that the unit actions
*preserve* the norm forms; here we prove the converse bookkeeping claimed in
`thm:dsixlaw` ("the norm forms … each reduce to one or two orbits of the
fundamental unit"): the seeds *generate all* solutions.

For `d = 6`, with `sixStep = (2+√3)²` acting by `(X, N) ↦ (7X+12N, 4X+7N)`
and the parity classes of the law (`4 ∣ X` for `c = -3, -11`; `X ≡ 2 (mod 4)`
for `c = -12`):

* `X² − 3N² = -3`  : the single orbit of `(0, 1)` — failures `n = 8, 98, 1352, …`
* `X² − 3N² = -11` : the two orbits of `(4, 3)` and `(8, 5)` —
  failures `n = 38, 516, 7174, …` and `n = 68, 934, 12996, …`
* `X² − 3N² = -12` : the single orbit of `(6, 4)` — failures `n = 53, 725, 10085, …`

For `d = 5`, with `goldenStep = φ⁶` acting by `(L, h) ↦ (9L+40h, 2L+9h)` on
`L² = 20h² − 4`: the single orbit of `(4, 1)` — the golden degeneracy family
`(L, h) = (4, 1), (76, 17), (1364, 305), …` of `rem:dfive`.

Each proof is descent by the inverse unit: above an explicit threshold the
inverse step stays in the constrained solution set and strictly decreases the
second coordinate, and an exhaustive check of the finite base region leaves
only the seeds.
-/

namespace ApproxDegOr

/-- The `d = 6` orbit step: multiplication by `(2+√3)² = 7 + 4√3` on `ℤ[√3]`,
in coordinates `X + N√3 ↦ (7X+12N) + (4X+7N)√3`. -/
def sixStep (p : ℤ × ℤ) : ℤ × ℤ := (7 * p.1 + 12 * p.2, 4 * p.1 + 7 * p.2)

/-- The `d = 5` orbit step: multiplication by `φ⁶ = 9 + 4√5` on the halved
Fibonacci–Lucas form, `(L, h) ↦ (9L+40h, 2L+9h)`. -/
def goldenStep (p : ℤ × ℤ) : ℤ × ℤ := (9 * p.1 + 40 * p.2, 2 * p.1 + 9 * p.2)

/-- **Orbit completeness for `X² − 3N² = −3`** (`thm:dsixlaw`): every solution
with `4 ∣ X`, `X ≥ 0`, `N ≥ 1` lies on the `sixStep`-orbit of the seed
`(0, 1)` — the failure family `n = 8, 98, 1352, 18818, …`. -/
theorem six_orbit_complete_neg3 {X N : ℤ} (hX : 0 ≤ X) (hN : 1 ≤ N)
    (h4 : (4 : ℤ) ∣ X) (heq : X ^ 2 - 3 * N ^ 2 = -3) :
    ∃ m : ℕ, sixStep^[m] (0, 1) = (X, N) := by
  suffices hs : ∀ fuel : ℕ, ∀ X N : ℤ, N ≤ (fuel : ℤ) → 0 ≤ X → 1 ≤ N →
      (4 : ℤ) ∣ X → X ^ 2 - 3 * N ^ 2 = -3 →
      ∃ m : ℕ, sixStep^[m] (0, 1) = (X, N) by
    exact hs N.toNat X N (by omega) hX hN h4 heq
  intro fuel
  induction fuel with
  | zero =>
    intro X N h1 _ h2 _ _
    omega
  | succ f ihf =>
    intro X N hNf hX hN h4 heq
    by_cases hbase : N ≤ 6
    · -- base region `N ≤ 6`: only the seed survives the class constraint
      have hN2 : N * N ≤ 36 :=
        mul_le_mul hbase hbase (by linarith) (by norm_num)
      have h1 : 22 * X ≤ 226 := by nlinarith [sq_nonneg (X - 11)]
      have hXb : X ≤ 10 := by omega
      interval_cases N <;> interval_cases X <;>
        first
          | exact ⟨0, rfl⟩
          | omega
    · rw [not_le] at hbase
      have h7 : 7 ≤ N := by omega
      have hprod : (7 * X - 12 * N) * (7 * X + 12 * N) = 3 * N ^ 2 - 147 := by
        linear_combination 49 * heq
      have hpos : (0 : ℤ) < 7 * X + 12 * N := by linarith
      have h49 : 49 ≤ N ^ 2 := by
        nlinarith [mul_le_mul h7 h7 (by norm_num) (by linarith : (0 : ℤ) ≤ N)]
      have hge : (0 : ℤ) ≤ 3 * N ^ 2 - 147 := by linarith
      have hX' : 0 ≤ 7 * X - 12 * N := by
        by_contra hcon
        rw [not_le] at hcon
        have hneg := mul_neg_of_neg_of_pos hcon hpos
        linarith
      have hN'1 : 1 ≤ 7 * N - 4 * X := by
        by_contra hcon
        rw [not_le] at hcon
        have h1 : 7 * N ≤ 4 * X := by omega
        have h2 : 49 * N ^ 2 ≤ 16 * X ^ 2 := by
          nlinarith [mul_le_mul h1 h1 (by linarith : (0 : ℤ) ≤ 7 * N)
            (by linarith : (0 : ℤ) ≤ 4 * X)]
        have h3 : 16 * X ^ 2 = 48 * N ^ 2 - 48 := by linear_combination 16 * heq
        linarith [sq_nonneg N]
      have hlt : 7 * N - 4 * X < N := by
        by_contra hcon
        rw [not_lt] at hcon
        have h1 : 4 * X ≤ 6 * N := by omega
        have h2 : 16 * X ^ 2 ≤ 36 * N ^ 2 := by
          nlinarith [mul_le_mul h1 h1 (by linarith : (0 : ℤ) ≤ 4 * X)
            (by linarith : (0 : ℤ) ≤ 6 * N)]
        have h3 : 16 * X ^ 2 = 48 * N ^ 2 - 48 := by linear_combination 16 * heq
        linarith
      have h4' : (4 : ℤ) ∣ 7 * X - 12 * N := by omega
      have heq' : (7 * X - 12 * N) ^ 2 - 3 * (7 * N - 4 * X) ^ 2 = -3 := by
        linear_combination heq
      obtain ⟨m, hm⟩ := ihf (7 * X - 12 * N) (7 * N - 4 * X) (by omega) hX' hN'1 h4' heq'
      refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply', hm]
      simp only [sixStep, Prod.mk.injEq]
      exact ⟨by ring, by ring⟩

/-- **Orbit completeness for `X² − 3N² = −11`** (`thm:dsixlaw`): every solution
with `4 ∣ X`, `X ≥ 0`, `N ≥ 1` lies on the `sixStep`-orbit of `(4, 3)` or of
`(8, 5)` — the failure families `n = 38, 516, 7174, …` and
`n = 68, 934, 12996, …`. -/
theorem six_orbit_complete_neg11 {X N : ℤ} (hX : 0 ≤ X) (hN : 1 ≤ N)
    (h4 : (4 : ℤ) ∣ X) (heq : X ^ 2 - 3 * N ^ 2 = -11) :
    ∃ m : ℕ, sixStep^[m] (4, 3) = (X, N) ∨ sixStep^[m] (8, 5) = (X, N) := by
  suffices hs : ∀ fuel : ℕ, ∀ X N : ℤ, N ≤ (fuel : ℤ) → 0 ≤ X → 1 ≤ N →
      (4 : ℤ) ∣ X → X ^ 2 - 3 * N ^ 2 = -11 →
      ∃ m : ℕ, sixStep^[m] (4, 3) = (X, N) ∨ sixStep^[m] (8, 5) = (X, N) by
    exact hs N.toNat X N (by omega) hX hN h4 heq
  intro fuel
  induction fuel with
  | zero =>
    intro X N h1 _ h2 _ _
    omega
  | succ f ihf =>
    intro X N hNf hX hN h4 heq
    by_cases hbase : N ≤ 13
    · -- base region `N ≤ 13`: the two seeds
      have hN2 : N * N ≤ 169 :=
        mul_le_mul hbase hbase (by linarith) (by norm_num)
      have h1 : 46 * X ≤ 1025 := by nlinarith [sq_nonneg (X - 23)]
      have hXb : X ≤ 22 := by omega
      interval_cases N <;> interval_cases X <;>
        first
          | exact ⟨0, Or.inl rfl⟩
          | exact ⟨0, Or.inr rfl⟩
          | omega
    · rw [not_le] at hbase
      have h14 : 14 ≤ N := by omega
      have hprod : (7 * X - 12 * N) * (7 * X + 12 * N) = 3 * N ^ 2 - 539 := by
        linear_combination 49 * heq
      have hpos : (0 : ℤ) < 7 * X + 12 * N := by linarith
      have h196 : 196 ≤ N ^ 2 := by
        nlinarith [mul_le_mul h14 h14 (by norm_num) (by linarith : (0 : ℤ) ≤ N)]
      have hge : (0 : ℤ) ≤ 3 * N ^ 2 - 539 := by linarith
      have hX' : 0 ≤ 7 * X - 12 * N := by
        by_contra hcon
        rw [not_le] at hcon
        have hneg := mul_neg_of_neg_of_pos hcon hpos
        linarith
      have hN'1 : 1 ≤ 7 * N - 4 * X := by
        by_contra hcon
        rw [not_le] at hcon
        have h1 : 7 * N ≤ 4 * X := by omega
        have h2 : 49 * N ^ 2 ≤ 16 * X ^ 2 := by
          nlinarith [mul_le_mul h1 h1 (by linarith : (0 : ℤ) ≤ 7 * N)
            (by linarith : (0 : ℤ) ≤ 4 * X)]
        have h3 : 16 * X ^ 2 = 48 * N ^ 2 - 176 := by linear_combination 16 * heq
        linarith [sq_nonneg N]
      have hlt : 7 * N - 4 * X < N := by
        by_contra hcon
        rw [not_lt] at hcon
        have h1 : 4 * X ≤ 6 * N := by omega
        have h2 : 16 * X ^ 2 ≤ 36 * N ^ 2 := by
          nlinarith [mul_le_mul h1 h1 (by linarith : (0 : ℤ) ≤ 4 * X)
            (by linarith : (0 : ℤ) ≤ 6 * N)]
        have h3 : 16 * X ^ 2 = 48 * N ^ 2 - 176 := by linear_combination 16 * heq
        linarith
      have h4' : (4 : ℤ) ∣ 7 * X - 12 * N := by omega
      have heq' : (7 * X - 12 * N) ^ 2 - 3 * (7 * N - 4 * X) ^ 2 = -11 := by
        linear_combination heq
      obtain ⟨m, hm⟩ := ihf (7 * X - 12 * N) (7 * N - 4 * X) (by omega) hX' hN'1 h4' heq'
      refine ⟨m + 1, ?_⟩
      rcases hm with hm | hm
      · refine Or.inl ?_
        rw [Function.iterate_succ_apply', hm]
        simp only [sixStep, Prod.mk.injEq]
        exact ⟨by ring, by ring⟩
      · refine Or.inr ?_
        rw [Function.iterate_succ_apply', hm]
        simp only [sixStep, Prod.mk.injEq]
        exact ⟨by ring, by ring⟩

/-- **Orbit completeness for `X² − 3N² = −12`** (`thm:dsixlaw`): every solution
with `X ≡ 2 (mod 4)`, `X ≥ 0`, `N ≥ 1` lies on the `sixStep`-orbit of the seed
`(6, 4)` — the failure family `n = 53, 725, 10085, 140453, …`. -/
theorem six_orbit_complete_neg12 {X N : ℤ} (hX : 0 ≤ X) (hN : 1 ≤ N)
    (h4 : X % 4 = 2) (heq : X ^ 2 - 3 * N ^ 2 = -12) :
    ∃ m : ℕ, sixStep^[m] (6, 4) = (X, N) := by
  suffices hs : ∀ fuel : ℕ, ∀ X N : ℤ, N ≤ (fuel : ℤ) → 0 ≤ X → 1 ≤ N →
      X % 4 = 2 → X ^ 2 - 3 * N ^ 2 = -12 →
      ∃ m : ℕ, sixStep^[m] (6, 4) = (X, N) by
    exact hs N.toNat X N (by omega) hX hN h4 heq
  intro fuel
  induction fuel with
  | zero =>
    intro X N h1 _ h2 _ _
    omega
  | succ f ihf =>
    intro X N hNf hX hN h4 heq
    by_cases hbase : N ≤ 13
    · -- base region `N ≤ 13`: only the seed survives the class constraint
      have hN2 : N * N ≤ 169 :=
        mul_le_mul hbase hbase (by linarith) (by norm_num)
      have h1 : 46 * X ≤ 1024 := by nlinarith [sq_nonneg (X - 23)]
      have hXb : X ≤ 22 := by omega
      interval_cases N <;> interval_cases X <;>
        first
          | exact ⟨0, rfl⟩
          | omega
    · rw [not_le] at hbase
      have h14 : 14 ≤ N := by omega
      have hprod : (7 * X - 12 * N) * (7 * X + 12 * N) = 3 * N ^ 2 - 588 := by
        linear_combination 49 * heq
      have hpos : (0 : ℤ) < 7 * X + 12 * N := by linarith
      have h196 : 196 ≤ N ^ 2 := by
        nlinarith [mul_le_mul h14 h14 (by norm_num) (by linarith : (0 : ℤ) ≤ N)]
      have hge : (0 : ℤ) ≤ 3 * N ^ 2 - 588 := by linarith
      have hX' : 0 ≤ 7 * X - 12 * N := by
        by_contra hcon
        rw [not_le] at hcon
        have hneg := mul_neg_of_neg_of_pos hcon hpos
        linarith
      have hN'1 : 1 ≤ 7 * N - 4 * X := by
        by_contra hcon
        rw [not_le] at hcon
        have h1 : 7 * N ≤ 4 * X := by omega
        have h2 : 49 * N ^ 2 ≤ 16 * X ^ 2 := by
          nlinarith [mul_le_mul h1 h1 (by linarith : (0 : ℤ) ≤ 7 * N)
            (by linarith : (0 : ℤ) ≤ 4 * X)]
        have h3 : 16 * X ^ 2 = 48 * N ^ 2 - 192 := by linear_combination 16 * heq
        linarith [sq_nonneg N]
      have hlt : 7 * N - 4 * X < N := by
        by_contra hcon
        rw [not_lt] at hcon
        have h1 : 4 * X ≤ 6 * N := by omega
        have h2 : 16 * X ^ 2 ≤ 36 * N ^ 2 := by
          nlinarith [mul_le_mul h1 h1 (by linarith : (0 : ℤ) ≤ 4 * X)
            (by linarith : (0 : ℤ) ≤ 6 * N)]
        have h3 : 16 * X ^ 2 = 48 * N ^ 2 - 192 := by linear_combination 16 * heq
        linarith
      have h4' : (7 * X - 12 * N) % 4 = 2 := by omega
      have heq' : (7 * X - 12 * N) ^ 2 - 3 * (7 * N - 4 * X) ^ 2 = -12 := by
        linear_combination heq
      obtain ⟨m, hm⟩ := ihf (7 * X - 12 * N) (7 * N - 4 * X) (by omega) hX' hN'1 h4' heq'
      refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply', hm]
      simp only [sixStep, Prod.mk.injEq]
      exact ⟨by ring, by ring⟩

/-- **Orbit completeness for the golden family** (`rem:dfive`): every solution
of `L² = 20h² − 4` with `L ≥ 0`, `h ≥ 1` lies on the `goldenStep`-orbit of the
seed `(4, 1)` — the family `(4, 1), (76, 17), (1364, 305), …` of halved
Fibonacci–Lucas pairs. -/
theorem five_golden_orbit_complete {L h : ℤ} (hL : 0 ≤ L) (hh : 1 ≤ h)
    (hpell : L ^ 2 = 20 * h ^ 2 - 4) :
    ∃ m : ℕ, goldenStep^[m] (4, 1) = (L, h) := by
  suffices hs : ∀ fuel : ℕ, ∀ L h : ℤ, h ≤ (fuel : ℤ) → 0 ≤ L → 1 ≤ h →
      L ^ 2 = 20 * h ^ 2 - 4 → ∃ m : ℕ, goldenStep^[m] (4, 1) = (L, h) by
    exact hs h.toNat L h (by omega) hL hh hpell
  intro fuel
  induction fuel with
  | zero =>
    intro L h h1 _ h2 _
    omega
  | succ f ihf =>
    intro L h hhf hL hh hpell
    by_cases hbase : h ≤ 16
    · -- base region `h ≤ 16`: halve and only the seed survives
      have hLev : Even L := by
        have h1 : Even (L ^ 2) := ⟨10 * h ^ 2 - 2, by linarith⟩
        exact (Int.even_pow.mp h1).1
      obtain ⟨M, hM⟩ := hLev
      subst hM
      have h1 : 4 * M ^ 2 = 20 * h ^ 2 - 4 := by linear_combination hpell
      have hM2 : M ^ 2 = 5 * h ^ 2 - 1 := by linarith
      have hM0 : 0 ≤ M := by omega
      have hh2 : h * h ≤ 256 :=
        mul_le_mul hbase hbase (by linarith) (by norm_num)
      have h2 : 72 * M ≤ 2575 := by nlinarith [sq_nonneg (M - 36)]
      have hMb : M ≤ 35 := by omega
      interval_cases h <;> interval_cases M <;>
        first
          | exact ⟨0, rfl⟩
          | norm_num at hM2
    · rw [not_le] at hbase
      have h17 : 17 ≤ h := by omega
      have hprod : (9 * L - 40 * h) * (9 * L + 40 * h) = 20 * h ^ 2 - 324 := by
        linear_combination 81 * hpell
      have hpos : (0 : ℤ) < 9 * L + 40 * h := by linarith
      have h289 : 289 ≤ h ^ 2 := by
        nlinarith [mul_le_mul h17 h17 (by norm_num) (by linarith : (0 : ℤ) ≤ h)]
      have hge : (0 : ℤ) ≤ 20 * h ^ 2 - 324 := by linarith
      have hL' : 0 ≤ 9 * L - 40 * h := by
        by_contra hcon
        rw [not_le] at hcon
        have hneg := mul_neg_of_neg_of_pos hcon hpos
        linarith
      have hh'1 : 1 ≤ 9 * h - 2 * L := by
        by_contra hcon
        rw [not_le] at hcon
        have h1 : 9 * h ≤ 2 * L := by omega
        have h2 : 81 * h ^ 2 ≤ 4 * L ^ 2 := by
          nlinarith [mul_le_mul h1 h1 (by linarith : (0 : ℤ) ≤ 9 * h)
            (by linarith : (0 : ℤ) ≤ 2 * L)]
        have h3 : 4 * L ^ 2 = 80 * h ^ 2 - 16 := by linear_combination 4 * hpell
        linarith [sq_nonneg h]
      have hlt : 9 * h - 2 * L < h := by
        by_contra hcon
        rw [not_lt] at hcon
        have h1 : 2 * L ≤ 8 * h := by omega
        have h2 : 4 * L ^ 2 ≤ 64 * h ^ 2 := by
          nlinarith [mul_le_mul h1 h1 (by linarith : (0 : ℤ) ≤ 2 * L)
            (by linarith : (0 : ℤ) ≤ 8 * h)]
        have h3 : 4 * L ^ 2 = 80 * h ^ 2 - 16 := by linear_combination 4 * hpell
        linarith
      have hpell' : (9 * L - 40 * h) ^ 2 = 20 * (9 * h - 2 * L) ^ 2 - 4 := by
        linear_combination hpell
      obtain ⟨m, hm⟩ := ihf (9 * L - 40 * h) (9 * h - 2 * L) (by omega) hL' hh'1 hpell'
      refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply', hm]
      simp only [goldenStep, Prod.mk.injEq]
      exact ⟨by ring, by ring⟩

end ApproxDegOr
