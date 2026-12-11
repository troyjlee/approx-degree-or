import ApproxDegOr.Exact

set_option linter.style.header false

/-!
# The `(n, d) = (90, 5)` case: the rounding counterexample, repaired

The single exception in `thm:certified` of [Lee]
(`rem:counterexample`): at `(90, 5)` the extremal point
`s₁ = (89/2)(1 − cos(π/5)) = 8.4987…` sits a whisker below the rounding
boundary and its mirror `s₄ = 80.5012…` just above, so nearest-integer
rounding gives `{0, 8, 31, 58, 81, 89}` — whose oscillating quintic `D_bad`
**violates** the certificate condition: `D_bad(9) = 4334479/4333499 > 1`
(by `2.3 × 10⁻⁴`, as the paper reports); by mirror symmetry
`D_bad(80) = −4334479/4333499 < −1`.

Flipping the symmetric pair to second-nearest integers repairs it: on
`P = {0, 9, 31, 58, 80, 89}` the oscillating quintic

  `D(z) = (10z⁵ − 2225z⁴ + 173276z³ − 5508121z² + 61283280z − 108851094)
            / 108851094`

satisfies `|D(z)| ≤ 1` at all ninety integers `0 ≤ z ≤ 89` (checked in exact
rational arithmetic), with `B_P = D(90) = 3255889/2015761`, so by
`exact_value_of_certificate`

  `α₅(OR₉₀) = 2/(1 + B_P) = 2015761/2635825 = 0.76475…`  **exactly**.

Finally `D(90) < D_bad(90)`: the repaired set has the strictly smaller `B_P`,
hence the strictly stronger (indeed optimal) certificate.
-/

namespace ApproxDegOr

open Polynomial Finset

/-- The repaired alternation set `{0, 9, 31, 58, 80, 89}` for `(90, 5)`:
the rounded Chebyshev extremal points with the symmetric pair `s₁, s₄`
rounded to their second-nearest integers. -/
def tNinety : ℕ → ℕ
  | 0 => 0
  | 1 => 9
  | 2 => 31
  | 3 => 58
  | 4 => 80
  | _ => 89

/-- The oscillating quintic on `{0, 9, 31, 58, 80, 89}`. -/
noncomputable def DNinety : ℝ[X] :=
  C (1 / 108851094) *
    (C 10 * X ^ 5 - C 2225 * X ^ 4 + C 173276 * X ^ 3
      - C 5508121 * X ^ 2 + C 61283280 * X - C 108851094)

lemma DNinety_eval (x : ℝ) : DNinety.eval x
    = (10 * x ^ 5 - 2225 * x ^ 4 + 173276 * x ^ 3 - 5508121 * x ^ 2
        + 61283280 * x - 108851094) / 108851094 := by
  simp [DNinety]
  ring

lemma DNinety_val : ∀ k, k ≤ 5 → DNinety.eval ((tNinety k : ℕ) : ℝ) = (-1 : ℝ) ^ (5 - k) := by
  intro k hk
  interval_cases k <;>
    · simp only [tNinety]
      rw [DNinety_eval]
      norm_num

set_option maxHeartbeats 4000000 in
/-- The certificate condition, checked at all ninety grid points in exact
rational arithmetic. -/
lemma DNinety_osc : ∀ z : ℕ, z < 90 → |DNinety.eval ((z : ℕ) : ℝ)| ≤ 1 := by
  intro z hz
  rw [DNinety_eval, abs_le]
  interval_cases z <;> constructor <;> norm_num

/-- **`α₅(OR₉₀) = 2015761/2635825` exactly** — the repaired row of
`thm:certified`: every degree-5 polynomial misses `OR₉₀` by at least
`2015761/2635825 = 0.76475…` somewhere, and some degree-5 polynomial achieves
this error everywhere on `{0,…,90}`. -/
theorem alpha_five_or_ninety :
    (∀ q : ℝ[X], q.natDegree ≤ 5 →
        ∃ z ∈ range 91, (2015761 : ℝ) / 2635825 ≤ |ORu 90 z - q.eval (z : ℝ)|) ∧
    (∃ q : ℝ[X], q.natDegree ≤ 5 ∧
        ∀ z ∈ range 91, |ORu 90 z - q.eval (z : ℝ)| ≤ (2015761 : ℝ) / 2635825) := by
  have hdeg : DNinety.natDegree ≤ 5 := by
    rw [DNinety]
    compute_degree
  have h := exact_value_of_certificate (n := 90) (d := 5) (t := tNinety)
    (by decide) (by decide) hdeg DNinety_val DNinety_osc
  have heval : DNinety.eval ((90 : ℕ) : ℝ) = 3255889 / 2015761 := by
    rw [DNinety_eval]
    norm_num
  rw [heval, show (2 : ℝ) / (1 + 3255889 / 2015761) = 2015761 / 2635825 from by
    norm_num] at h
  exact h

/-! ## The counterexample: nearest-integer rounding fails at `(90, 5)` -/

/-- The nearest-integer rounding `{0, 8, 31, 58, 81, 89}` of the Chebyshev
extremal points at `(90, 5)`. -/
def tBad : ℕ → ℕ
  | 0 => 0
  | 1 => 8
  | 2 => 31
  | 3 => 58
  | 4 => 81
  | _ => 89

/-- The oscillating quintic on the nearest-rounded set `{0, 8, 31, 58, 81, 89}`. -/
noncomputable def DBad : ℝ[X] :=
  C (1 / 936035784) *
    (C 86 * X ^ 5 - C 19135 * X ^ 4 + C 1490176 * X ^ 3
      - C 47370161 * X ^ 2 + C 527043834 * X - C 936035784)

lemma DBad_eval (x : ℝ) : DBad.eval x
    = (86 * x ^ 5 - 19135 * x ^ 4 + 1490176 * x ^ 3 - 47370161 * x ^ 2
        + 527043834 * x - 936035784) / 936035784 := by
  simp [DBad]
  ring

/-- **`rem:counterexample`, formalized**: `DBad` is the oscillating
interpolant of the nearest-rounded set, yet it violates the certificate
condition at the integer `9`: `D_bad(9) = 4334479/4333499 > 1` (and by mirror
symmetry `D_bad(80) < −1`).  So nearest-integer rounding does not certify at
`(90, 5)`. -/
theorem nearest_rounding_fails :
    (∀ k, k ≤ 5 → DBad.eval ((tBad k : ℕ) : ℝ) = (-1 : ℝ) ^ (5 - k)) ∧
    1 < DBad.eval ((9 : ℕ) : ℝ) ∧ DBad.eval ((80 : ℕ) : ℝ) < -1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    interval_cases k <;>
      · simp only [tBad]
        rw [DBad_eval]
        norm_num
  · rw [DBad_eval]
    norm_num
  · rw [DBad_eval]
    norm_num

/-- The repair strictly improves the certificate: the repaired set has the
smaller value `B_P = D(90)`, hence the larger (and by
`alpha_five_or_ninety`, exactly optimal) bound `ε_P = 2/(1+B_P)`. -/
theorem repaired_beats_nearest :
    DNinety.eval ((90 : ℕ) : ℝ) < DBad.eval ((90 : ℕ) : ℝ) := by
  rw [DNinety_eval, DBad_eval]
  norm_num

end ApproxDegOr
