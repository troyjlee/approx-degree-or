import ApproxDegOr.Rounding.FiveCase
import ApproxDegOr.Rounding.MainTheorem

set_option linter.style.header false

/-!
# Degree five: existence of a certifying rounding (`thm:dfivecomplete`)

`FiveCase.lean` proved that a symmetric rounding meeting the trapping
criterion certifies.  Here we show that at every `N` *some* symmetric rounding
meets it, which completes `d = 5`.

Write `Φ` for the trapping quantity `ρ₋ + A₁` of the paper (`2φ` in its units).
Everything below stays **root-free**: `Φ ≤ v + A₁` is recorded as `0 ≤ Q̃(v)`
and `Φ ≥ v + A₁` as `Q̃(v) ≤ 0`, legitimate because `Q̃` is concave with
`Q̃(0) = Ẽ > 0`, so `{Q̃ ≥ 0}` is an interval around `0` and these conditions
are monotone in `v` (`Qtil_mono`, `Qtil_mono_strict`).

Three exact facts drive the argument.

* **Sum rule** (`lem:sumrule`): `Q̃(v) = Q̃(b₂ − v)`.  The paper's
  `φ + ψ = 2s` is just the symmetry of `Q̃` about its vertex — the two
  `A₂`-conditions are the two `A₁`-conditions shifted by `T := 2(A₁−A₂) − N`.

* **Hand-off** (`lem:handoff`): `Q̃_{A₁,A₂}(−A₁−2) = Q̃_{A₁+2,A₂}(−A₁)` and
  `Q̃_{A₁,A₂}(A₂+2) = Q̃_{A₁,A₂+2}(A₂)` — *exact* identities in `ℤ[N,A₁,A₂]`.
  In the `Q̃` form no sign translation is needed, so the paper's
  `prop:estfive`(iii) is not required.

* **Coarse localization** (`lem:coarse`): `Q̃(A₁ − 2G₁ + 1) ≥ 0` and
  `Q̃(A₁ − 2G₁ − 1) ≤ 0`, i.e. `|Φ − 2(A₁−G₁)| ≤ 1`.  The `N³` terms cancel
  *exactly* — that cancellation is the golden relation `cos π/5 − cos 2π/5 =
  ½` — leaving `±(√5/4)N² + O(N)`, so the bound holds from `N ≥ 20` on rather
  than the paper's `n ≥ 161`.

With these, the seven rows of the paper's table collapse to **two** cases on
the sign of `T₀`, each a three-step chain along the corners of the rounding
square (`chain_of_nonneg`, `chain_of_neg`).  The finite remainder is then only
`5 ≤ N ≤ 19`, handled by an explicit table (`five_small`).
-/

namespace ApproxDegOr

open Real Finset Polynomial

/-! ## The criterion as a predicate -/

/-- The four trapping inequalities at the corner `(A₁, A₂)`. -/
def FiveCrit (N A1 A2 : ℤ) : Prop :=
  0 ≤ Qtil N A1 A2 (-A1 + 2) ∧ Qtil N A1 A2 (-A1 - 2) ≤ 0 ∧
    0 ≤ Qtil N A1 A2 (A2 - 2) ∧ Qtil N A1 A2 (A2 + 2) ≤ 0

lemma Qtil_cast (N A1 A2 v : ℤ) :
    ((Qtil N A1 A2 v : ℤ) : ℝ) = Qtil (N : ℝ) (A1 : ℝ) (A2 : ℝ) (v : ℝ) := by
  simp only [Qtil, Etil]
  push_cast
  ring

/-! ## Exact identities: the sum rule and the hand-offs -/

variable {R : Type*} [CommRing R]

/-- **`lem:sumrule`.**  `Q̃` is symmetric about its vertex `b₂/2`; this is the
paper's `φ + ψ = 2s`. -/
lemma Qtil_symm (N A1 A2 v : R) :
    Qtil N A1 A2 (A1 - A2 - N - v) = Qtil N A1 A2 v := by
  simp only [Qtil]
  ring

/-- **`lem:handoff`(i)**, exactly: moving `A₁` up by one grid step turns the
outer `A₁`-condition into the inner one. -/
lemma handoff_one (N A1 A2 : R) :
    Qtil N A1 A2 (-A1 - 2) = Qtil N (A1 + 2) A2 (-A1) := by
  simp only [Qtil, Etil]
  ring

/-- **`lem:handoff`(ii)**, exactly: moving `A₂` up by one grid step turns the
outer `A₂`-condition into the inner one. -/
lemma handoff_two (N A1 A2 : R) :
    Qtil N A1 A2 (A2 + 2) = Qtil N A1 (A2 + 2) A2 := by
  simp only [Qtil, Etil]
  ring

/-! ## Monotonicity of the sign conditions -/

/-- `Q̃(0) = Ẽ`. -/
lemma Qtil_zero (N A1 A2 : R) : Qtil N A1 A2 0 = Etil N A1 A2 := by
  simp only [Qtil]
  ring

/-- Concavity: on `(−∞, 0]` the condition `0 ≤ Q̃(v)` is monotone in `v`. -/
lemma Qtil_mono {N A1 A2 v w : ℝ} (hb2 : A1 - A2 - N < 0) (hE : 0 < Etil N A1 A2)
    (hvw : v ≤ w) (hw : w ≤ 0) (h : 0 ≤ Qtil N A1 A2 v) : 0 ≤ Qtil N A1 A2 w := by
  rcases eq_or_lt_of_le hvw with rfl | hlt
  · exact h
  · have key : (0 - v) * Qtil N A1 A2 w
        = (0 - w) * Qtil N A1 A2 v + (w - v) * Qtil N A1 A2 0
          - (A1 - A2 - N) * ((0 - v) * ((w - v) * (0 - w))) := by
      simp only [Qtil]
      ring
    rw [Qtil_zero] at key
    have h1 : 0 ≤ (0 - w) * Qtil N A1 A2 v := mul_nonneg (by linarith) h
    have h2 : 0 ≤ (w - v) * Etil N A1 A2 := mul_nonneg (by linarith) hE.le
    have h3 : 0 ≤ -((A1 - A2 - N) * ((0 - v) * ((w - v) * (0 - w)))) := by
      have hp : 0 ≤ (0 - v) * ((w - v) * (0 - w)) :=
        mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
      nlinarith
    nlinarith [key]

/-- The strict form. -/
lemma Qtil_mono_strict {N A1 A2 v w : ℝ} (hb2 : A1 - A2 - N < 0) (hE : 0 < Etil N A1 A2)
    (hvw : v ≤ w) (hw : w ≤ 0) (h : 0 < Qtil N A1 A2 v) : 0 < Qtil N A1 A2 w := by
  rcases eq_or_lt_of_le hvw with rfl | hlt
  · exact h
  · have hv : v < 0 := by linarith
    have key : (0 - v) * Qtil N A1 A2 w
        = (0 - w) * Qtil N A1 A2 v + (w - v) * Qtil N A1 A2 0
          - (A1 - A2 - N) * ((0 - v) * ((w - v) * (0 - w))) := by
      simp only [Qtil]
      ring
    rw [Qtil_zero] at key
    have h1 : 0 ≤ (0 - w) * Qtil N A1 A2 v := mul_nonneg (by linarith) h.le
    have h2 : 0 < (w - v) * Etil N A1 A2 := mul_pos (by linarith) hE
    have h3 : 0 ≤ -((A1 - A2 - N) * ((0 - v) * ((w - v) * (0 - w)))) := by
      have hp : 0 ≤ (0 - v) * ((w - v) * (0 - w)) :=
        mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
      nlinarith
    nlinarith [key]

/-- The downward form: `Q̃(w) ≤ 0` propagates to the left. -/
lemma Qtil_antitone {N A1 A2 v w : ℝ} (hb2 : A1 - A2 - N < 0) (hE : 0 < Etil N A1 A2)
    (hvw : v ≤ w) (hw : w ≤ 0) (h : Qtil N A1 A2 w ≤ 0) : Qtil N A1 A2 v ≤ 0 := by
  by_contra hcon
  push_neg at hcon
  exact absurd (Qtil_mono_strict hb2 hE hvw hw hcon) (by linarith)

/-! ## Coarse localization -/

/-- The exact expansion at `A₁ − 2G₁ + 1`, with `G₁ = N(1+r)/4` and `r = √5`.
The `N³` terms cancel identically modulo `r² = 5` — the golden relation. -/
lemma coarse_id_up (N A1 A2 r : ℝ) (hr : r ^ 2 = 5) :
    Qtil N A1 A2 (A1 - 2 * (N * (1 + r) / 4) + 1)
      = r / 4 * N ^ 2
        - (1 + r) / 2 * N * ((A1 - N * (1 + r) / 4) ^ 2 + (A1 - N * (1 + r) / 4))
        + (r - 1) / 2 * N * ((A2 - N * (r - 1) / 4) ^ 2 + (A2 - N * (r - 1) / 4))
        - N / 2 + ((A1 - N * (1 + r) / 4) ^ 2 + (A1 - N * (1 + r) / 4))
        - ((A2 - N * (r - 1) / 4) ^ 2 + (A2 - N * (r - 1) / 4)) := by
  simp only [Qtil, Etil]
  linear_combination (-(N ^ 3) / 16) * hr

/-- The exact expansion at `A₁ − 2G₁ − 1`. -/
lemma coarse_id_dn (N A1 A2 r : ℝ) (hr : r ^ 2 = 5) :
    Qtil N A1 A2 (A1 - 2 * (N * (1 + r) / 4) - 1)
      = -(r / 4 * N ^ 2)
        - (1 + r) / 2 * N * ((A1 - N * (1 + r) / 4) ^ 2 - (A1 - N * (1 + r) / 4))
        + (r - 1) / 2 * N * ((A2 - N * (r - 1) / 4) ^ 2 - (A2 - N * (r - 1) / 4))
        - N / 2 - ((A1 - N * (1 + r) / 4) ^ 2 - (A1 - N * (1 + r) / 4))
        + ((A2 - N * (r - 1) / 4) ^ 2 - (A2 - N * (r - 1) / 4)) := by
  simp only [Qtil, Etil]
  linear_combination (-(N ^ 3) / 16) * hr

/-- **`lem:coarse`, upper half**: `Φ ≤ 2(A₁ − G₁) + 1`. -/
lemma coarse_up {N A1 A2 r : ℝ} (hr : r ^ 2 = 5) (hr1 : 2236 / 1000 ≤ r)
    (hr2 : r ≤ 22361 / 10000) (hN : 20 ≤ N)
    (he1 : |A1 - N * (1 + r) / 4| ≤ 2) (he2 : |A2 - N * (r - 1) / 4| ≤ 2) :
    0 ≤ Qtil N A1 A2 (A1 - 2 * (N * (1 + r) / 4) + 1) := by
  rw [coarse_id_up N A1 A2 r hr]
  rw [abs_le] at he1 he2
  set e1 : ℝ := A1 - N * (1 + r) / 4 with he1def
  set e2 : ℝ := A2 - N * (r - 1) / 4 with he2def
  have hu1 : e1 ^ 2 + e1 ≤ 6 := by nlinarith [he1.1, he1.2]
  have hu1' : -(1 / 4 : ℝ) ≤ e1 ^ 2 + e1 := by nlinarith [sq_nonneg (e1 + 1 / 2)]
  have hu2 : e2 ^ 2 + e2 ≤ 6 := by nlinarith [he2.1, he2.2]
  have hu2' : -(1 / 4 : ℝ) ≤ e2 ^ 2 + e2 := by nlinarith [sq_nonneg (e2 + 1 / 2)]
  have hN0 : (0 : ℝ) < N := by linarith
  have hNN : 20 * N ≤ N ^ 2 := by nlinarith
  have hp1 : (1 + r) / 2 * N * (e1 ^ 2 + e1) ≤ 971 / 100 * N := by
    have h6 : 0 ≤ (1 + r) / 2 * N * (6 - (e1 ^ 2 + e1)) :=
      mul_nonneg (by nlinarith) (by linarith)
    nlinarith [h6]
  have hp2 : -(16 / 100 * N) ≤ (r - 1) / 2 * N * (e2 ^ 2 + e2) := by
    have h6 : 0 ≤ (r - 1) / 2 * N * ((e2 ^ 2 + e2) + 1 / 4) :=
      mul_nonneg (by nlinarith) (by linarith)
    nlinarith [h6]
  have hp3 : 559 / 1000 * N ^ 2 ≤ r / 4 * N ^ 2 := by nlinarith [sq_nonneg N]
  linarith

/-- **`lem:coarse`, lower half**: `Φ ≥ 2(A₁ − G₁) − 1`. -/
lemma coarse_dn {N A1 A2 r : ℝ} (hr : r ^ 2 = 5) (hr1 : 2236 / 1000 ≤ r)
    (hr2 : r ≤ 22361 / 10000) (hN : 20 ≤ N)
    (he1 : |A1 - N * (1 + r) / 4| ≤ 2) (he2 : |A2 - N * (r - 1) / 4| ≤ 2) :
    Qtil N A1 A2 (A1 - 2 * (N * (1 + r) / 4) - 1) ≤ 0 := by
  rw [coarse_id_dn N A1 A2 r hr]
  rw [abs_le] at he1 he2
  set e1 : ℝ := A1 - N * (1 + r) / 4 with he1def
  set e2 : ℝ := A2 - N * (r - 1) / 4 with he2def
  have hv1 : e1 ^ 2 - e1 ≤ 6 := by nlinarith [he1.1, he1.2]
  have hv1' : -(1 / 4 : ℝ) ≤ e1 ^ 2 - e1 := by nlinarith [sq_nonneg (e1 - 1 / 2)]
  have hv2 : e2 ^ 2 - e2 ≤ 6 := by nlinarith [he2.1, he2.2]
  have hv2' : -(1 / 4 : ℝ) ≤ e2 ^ 2 - e2 := by nlinarith [sq_nonneg (e2 - 1 / 2)]
  have hN0 : (0 : ℝ) < N := by linarith
  have hNN : 20 * N ≤ N ^ 2 := by nlinarith
  have hp1 : -(41 / 100 * N) ≤ (1 + r) / 2 * N * (e1 ^ 2 - e1) := by
    have h6 : 0 ≤ (1 + r) / 2 * N * ((e1 ^ 2 - e1) + 1 / 4) :=
      mul_nonneg (by nlinarith) (by linarith)
    nlinarith [h6]
  have hp2 : (r - 1) / 2 * N * (e2 ^ 2 - e2) ≤ 371 / 100 * N := by
    have h6 : 0 ≤ (r - 1) / 2 * N * (6 - (e2 ^ 2 - e2)) :=
      mul_nonneg (by nlinarith) (by linarith)
    nlinarith [h6]
  have hp3 : 559 / 1000 * N ^ 2 ≤ r / 4 * N ^ 2 := by nlinarith [sq_nonneg N]
  linarith

lemma Etil_cast (N A1 A2 : ℤ) :
    ((Etil N A1 A2 : ℤ) : ℝ) = Etil (N : ℝ) (A1 : ℝ) (A2 : ℝ) := by
  simp only [Etil]
  push_cast
  ring

/-- Integer form of the monotonicity, strict. -/
lemma Qtil_int_mono {N A1 A2 v w : ℤ} (hb2 : A1 - A2 - N < 0) (hE : 0 < Etil N A1 A2)
    (hvw : v ≤ w) (hw : w ≤ 0) (h : 0 < Qtil N A1 A2 v) : 0 < Qtil N A1 A2 w := by
  have hb2R : (A1 : ℝ) - (A2 : ℝ) - (N : ℝ) < 0 := by exact_mod_cast hb2
  have hER : 0 < Etil (N : ℝ) (A1 : ℝ) (A2 : ℝ) := by
    rw [← Etil_cast]; exact_mod_cast hE
  have hR : (0 : ℝ) < Qtil (N : ℝ) (A1 : ℝ) (A2 : ℝ) ((v : ℤ) : ℝ) := by
    rw [← Qtil_cast]; exact_mod_cast h
  have hvwR : ((v : ℤ) : ℝ) ≤ ((w : ℤ) : ℝ) := by exact_mod_cast hvw
  have := Qtil_mono_strict hb2R hER hvwR (by exact_mod_cast hw) hR
  rw [← Qtil_cast] at this
  exact_mod_cast this

/-- Integer form of the monotonicity, non-strict. -/
lemma Qtil_mono_int {N A1 A2 v w : ℤ} (hb2 : A1 - A2 - N < 0) (hE : 0 < Etil N A1 A2)
    (hvw : v ≤ w) (hw : w ≤ 0) (h : 0 ≤ Qtil N A1 A2 v) : 0 ≤ Qtil N A1 A2 w := by
  have hb2R : (A1 : ℝ) - (A2 : ℝ) - (N : ℝ) < 0 := by exact_mod_cast hb2
  have hER : 0 < Etil (N : ℝ) (A1 : ℝ) (A2 : ℝ) := by
    rw [← Etil_cast]; exact_mod_cast hE
  have hR : (0 : ℝ) ≤ Qtil (N : ℝ) (A1 : ℝ) (A2 : ℝ) ((v : ℤ) : ℝ) := by
    rw [← Qtil_cast]; exact_mod_cast h
  have := Qtil_mono hb2R hER (by exact_mod_cast hvw : ((v : ℤ) : ℝ) ≤ ((w : ℤ) : ℝ))
    (by exact_mod_cast hw) hR
  rw [← Qtil_cast] at this
  exact_mod_cast this

/-- From a real sign to an integer point on its right. -/
lemma Qtil_int_of_real {N A1 A2 : ℤ} {v : ℝ} {w : ℤ} (hb2 : A1 - A2 - N < 0)
    (hE : 0 < Etil N A1 A2) (hvw : v ≤ (w : ℝ)) (hw : w ≤ 0)
    (h : 0 ≤ Qtil (N : ℝ) (A1 : ℝ) (A2 : ℝ) v) : 0 ≤ Qtil N A1 A2 w := by
  have hb2R : (A1 : ℝ) - (A2 : ℝ) - (N : ℝ) < 0 := by exact_mod_cast hb2
  have hER : 0 < Etil (N : ℝ) (A1 : ℝ) (A2 : ℝ) := by
    rw [← Etil_cast]; exact_mod_cast hE
  have := Qtil_mono hb2R hER hvw (by exact_mod_cast hw) h
  rw [← Qtil_cast] at this
  exact_mod_cast this

/-- From a real sign to an integer point on its left. -/
lemma Qtil_int_anti {N A1 A2 : ℤ} {v : ℤ} {w : ℝ} (hb2 : A1 - A2 - N < 0)
    (hE : 0 < Etil N A1 A2) (hvw : (v : ℝ) ≤ w) (hw : w ≤ 0)
    (h : Qtil (N : ℝ) (A1 : ℝ) (A2 : ℝ) w ≤ 0) : Qtil N A1 A2 v ≤ 0 := by
  have hb2R : (A1 : ℝ) - (A2 : ℝ) - (N : ℝ) < 0 := by exact_mod_cast hb2
  have hER : 0 < Etil (N : ℝ) (A1 : ℝ) (A2 : ℝ) := by
    rw [← Etil_cast]; exact_mod_cast hE
  have := Qtil_antitone hb2R hER hvw hw h
  rw [← Qtil_cast] at this
  exact_mod_cast this

/-! ## Irrationality of the ideal nodes -/

/-- `G₁ = N(1+√5)/4` is irrational for `N ≠ 0`, so no node sits exactly on the
window boundary. -/
lemma golden_irrational {N : ℤ} (hN : N ≠ 0) :
    Irrational ((N : ℝ) * (1 + Real.sqrt 5) / 4) := by
  have h5 : Irrational (Real.sqrt 5) := by
    simpa using Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
  have h1 : Irrational ((N : ℝ) * Real.sqrt 5) := h5.intCast_mul hN
  have h2 : Irrational ((N : ℝ) * Real.sqrt 5 / 4) :=
    h1.div_intCast (by norm_num : (4 : ℤ) ≠ 0)
  have h3 : Irrational (((N : ℚ) / 4 : ℚ) + (N : ℝ) * Real.sqrt 5 / 4) :=
    h2.ratCast_add (q := ((N : ℚ) / 4))
  convert h3 using 1
  push_cast
  ring

/-- Likewise `G₂ = N(√5−1)/4`. -/
lemma golden_irrational' {N : ℤ} (hN : N ≠ 0) :
    Irrational ((N : ℝ) * (Real.sqrt 5 - 1) / 4) := by
  have h5 : Irrational (Real.sqrt 5) := by
    simpa using Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
  have h1 : Irrational ((N : ℝ) * Real.sqrt 5) := h5.intCast_mul hN
  have h2 : Irrational ((N : ℝ) * Real.sqrt 5 / 4) :=
    h1.div_intCast (by norm_num : (4 : ℤ) ≠ 0)
  have h3 : Irrational ((-(N : ℚ) / 4 : ℚ) + (N : ℝ) * Real.sqrt 5 / 4) :=
    h2.ratCast_add (q := (-(N : ℚ) / 4))
  convert h3 using 1
  push_cast
  ring

/-! ## Soft bounds at a corner -/

/-- All the non-criterion hypotheses of `five_certifies`, for any corner
within one grid step of the ideal nodes.  The two exact golden relations
`G₁ − G₂ = N/2` and `G₁G₂ = N²/4` are what make these clean. -/
lemma five_soft {N A1 A2 : ℤ} {r : ℝ} (hr : r ^ 2 = 5) (hr1 : 2236 / 1000 ≤ r)
    (hr2 : r ≤ 22361 / 10000) (hN : 20 ≤ N)
    (h1 : |(A1 : ℝ) - (N : ℝ) * (1 + r) / 4| ≤ 2)
    (h2 : |(A2 : ℝ) - (N : ℝ) * (r - 1) / 4| ≤ 2) :
    0 < A2 ∧ A2 < A1 ∧ A1 < N ∧ 0 < Etil N A1 A2 ∧
      2 * (-A1 - 2) ≤ A1 - A2 - N := by
  have hNr : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [abs_le] at h1 h2
  set e1 : ℝ := (A1 : ℝ) - (N : ℝ) * (1 + r) / 4 with he1def
  set e2 : ℝ := (A2 : ℝ) - (N : ℝ) * (r - 1) / 4 with he2def
  have hA1 : (A1 : ℝ) = (N : ℝ) * (1 + r) / 4 + e1 := by rw [he1def]; ring
  have hA2 : (A2 : ℝ) = (N : ℝ) * (r - 1) / 4 + e2 := by rw [he2def]; ring
  -- `A₂ > 0`
  have hpos2 : (0 : ℝ) < (A2 : ℝ) := by rw [hA2]; nlinarith [h2.1, h2.2]
  have hZ2 : 0 < A2 := by exact_mod_cast hpos2
  -- `A₁ − A₂ = N/2 + e₁ − e₂`
  have hdiff : (A1 : ℝ) - (A2 : ℝ) = (N : ℝ) / 2 + e1 - e2 := by
    rw [hA1, hA2]; ring
  have hlt21 : (A2 : ℝ) < (A1 : ℝ) := by rw [hdiff] at *; nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hZ21 : A2 < A1 := by exact_mod_cast hlt21
  -- `A₁ < N`
  have hlt1N : (A1 : ℝ) < (N : ℝ) := by rw [hA1]; nlinarith [h1.1, h1.2]
  have hZ1N : A1 < N := by exact_mod_cast hlt1N
  refine ⟨hZ2, hZ21, hZ1N, ?_, ?_⟩
  · -- `Ẽ = (A₁−A₂)(N² − N(A₁−A₂) − A₁A₂) > 0`, via `G₁G₂ = N²/4`
    have hprod : (A1 : ℝ) * (A2 : ℝ)
        = (N : ℝ) ^ 2 / 4 + (N : ℝ) * (r - 1) / 4 * e1 + (N : ℝ) * (1 + r) / 4 * e2
          + e1 * e2 := by
      rw [hA1, hA2]
      linear_combination ((N : ℝ) ^ 2 / 16) * hr
    have hfac : Etil (N : ℝ) (A1 : ℝ) (A2 : ℝ)
        = ((A1 : ℝ) - (A2 : ℝ)) * ((N : ℝ) ^ 2 - (N : ℝ) * ((A1 : ℝ) - (A2 : ℝ))
            - (A1 : ℝ) * (A2 : ℝ)) := by
      simp only [Etil]; ring
    have hsecond : 0 < (N : ℝ) ^ 2 - (N : ℝ) * ((A1 : ℝ) - (A2 : ℝ))
        - (A1 : ℝ) * (A2 : ℝ) := by
      rw [hdiff, hprod]
      nlinarith [h1.1, h1.2, h2.1, h2.2, hr1, hr2]
    have hER : 0 < Etil (N : ℝ) (A1 : ℝ) (A2 : ℝ) := by
      rw [hfac]
      exact mul_pos (by linarith) hsecond
    have hcast : ((Etil N A1 A2 : ℤ) : ℝ) = Etil (N : ℝ) (A1 : ℝ) (A2 : ℝ) := by
      simp only [Etil]; push_cast; ring
    have : (0 : ℝ) < ((Etil N A1 A2 : ℤ) : ℝ) := by rw [hcast]; exact hER
    exact_mod_cast this
  · -- the vertex condition `N + A₂ − 4 ≤ 3A₁`
    have : (N : ℝ) + (A2 : ℝ) - 4 ≤ 3 * (A1 : ℝ) := by
      rw [hA1, hA2]; nlinarith [h1.1, h1.2, h2.1, h2.2, hr1, hr2]
    have hZ : (N : ℤ) + A2 - 4 ≤ 3 * A1 := by exact_mod_cast this
    omega

/-- The criterion in "`Φ`-point" form: by the sum rule the two `A₂`-conditions
are the two `A₁`-conditions shifted by `T = 2(A₁−A₂) − N`. -/
lemma FiveCrit_of_points {N A1 A2 : ℤ}
    (hP : 0 ≤ Qtil N A1 A2 (-A1 + 2)) (hM : Qtil N A1 A2 (-A1 - 2) ≤ 0)
    (hS : 0 ≤ Qtil N A1 A2 (-A1 + 2 + (2 * (A1 - A2) - N)))
    (hW : Qtil N A1 A2 (-A1 - 2 + (2 * (A1 - A2) - N)) ≤ 0) :
    FiveCrit N A1 A2 := by
  refine ⟨hP, hM, ?_, ?_⟩
  · rw [show A2 - 2 = A1 - A2 - N - (-A1 + 2 + (2 * (A1 - A2) - N)) from by ring, Qtil_symm]
    exact hS
  · rw [show A2 + 2 = A1 - A2 - N - (-A1 - 2 + (2 * (A1 - A2) - N)) from by ring, Qtil_symm]
    exact hW

/-! ## The chain -/

set_option maxHeartbeats 1000000 in
-- The three-step walk carries a lot of context; the arithmetic side goals are
-- many but individually linear.
/-- **The chain.**  At every `N ≥ 20` one of the corners of the rounding square
meets the criterion.  Two cases on the sign of `T₀ = 2(X−Y) − N`, each a
three-step walk: coarse localization forces the base corner to fail *low*, the
two hand-offs carry that failure across the square, and the coarse lower bound
contradicts it at the far corner. -/
theorem five_corner_exists {N : ℤ} (hN : 20 ≤ N) :
    ∃ t1 t2 : ℤ,
      |((N - 2 * t1 : ℤ) : ℝ) - (N : ℝ) * (1 + Real.sqrt 5) / 4| < 2 ∧
      |((N - 2 * t2 : ℤ) : ℝ) - (N : ℝ) * (Real.sqrt 5 - 1) / 4| < 2 ∧
      FiveCrit N (N - 2 * t1) (N - 2 * t2) := by
  have hNr : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set r : ℝ := Real.sqrt 5 with hrdef
  have hr : r ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg 5
  have hr1 : 2236 / 1000 ≤ r := by nlinarith
  have hr2 : r ≤ 22361 / 10000 := by nlinarith
  set G1 : ℝ := (N : ℝ) * (1 + r) / 4 with hG1def
  set G2 : ℝ := (N : ℝ) * (r - 1) / 4 with hG2def
  have hGdiff : G1 - G2 = (N : ℝ) / 2 := by rw [hG1def, hG2def]; ring
  -- the base corner
  set T1 : ℤ := ⌊((N : ℝ) - G1) / 2⌋ + 1 with hT1def
  set T2 : ℤ := ⌊((N : ℝ) - G2) / 2⌋ + 1 with hT2def
  set X : ℤ := N - 2 * T1 with hXdef
  set Y : ℤ := N - 2 * T2 with hYdef
  have hXr : (X : ℝ) = (N : ℝ) - 2 * (T1 : ℝ) := by rw [hXdef]; push_cast; ring
  have hYr : (Y : ℝ) = (N : ℝ) - 2 * (T2 : ℝ) := by rw [hYdef]; push_cast; ring
  have hX1 : (X : ℝ) < G1 := by
    have h := Int.lt_floor_add_one (((N : ℝ) - G1) / 2)
    rw [hXr, hT1def]
    push_cast
    linarith
  have hX2' : G1 ≤ (X : ℝ) + 2 := by
    have h := Int.floor_le (((N : ℝ) - G1) / 2)
    rw [hXr, hT1def]
    push_cast
    linarith
  have hG1irr : Irrational G1 := by rw [hG1def]; exact golden_irrational (by omega)
  have hX2 : G1 < (X : ℝ) + 2 := by
    refine lt_of_le_of_ne hX2' fun h => hG1irr.ne_int (X + 2) ?_
    push_cast
    exact h
  have hY1 : (Y : ℝ) < G2 := by
    have h := Int.lt_floor_add_one (((N : ℝ) - G2) / 2)
    rw [hYr, hT2def]
    push_cast
    linarith
  have hY2' : G2 ≤ (Y : ℝ) + 2 := by
    have h := Int.floor_le (((N : ℝ) - G2) / 2)
    rw [hYr, hT2def]
    push_cast
    linarith
  have hG2irr : Irrational G2 := by rw [hG2def]; exact golden_irrational' (by omega)
  have hY2 : G2 < (Y : ℝ) + 2 := by
    refine lt_of_le_of_ne hY2' fun h => hG2irr.ne_int (Y + 2) ?_
    push_cast
    exact h
  -- `X` is large
  have hG1lo : 809 / 1000 * (N : ℝ) ≤ G1 := by rw [hG1def]; nlinarith
  have hXbig : 15 ≤ X := by
    have h : (14 : ℝ) < (X : ℝ) := by nlinarith
    exact_mod_cast (by exact_mod_cast h : (14 : ℤ) < X)
  -- the corner windows
  have hbXs : |(X : ℝ) - G1| < 2 := by rw [abs_lt]; constructor <;> linarith
  have hbX2s : |((X + 2 : ℤ) : ℝ) - G1| < 2 := by
    rw [abs_lt]; push_cast; constructor <;> linarith
  have hbYs : |(Y : ℝ) - G2| < 2 := by rw [abs_lt]; constructor <;> linarith
  have hbY2s : |((Y + 2 : ℤ) : ℝ) - G2| < 2 := by
    rw [abs_lt]; push_cast; constructor <;> linarith
  have hbX : |(X : ℝ) - G1| ≤ 2 := hbXs.le
  have hbX2 : |((X + 2 : ℤ) : ℝ) - G1| ≤ 2 := hbX2s.le
  have hbY : |(Y : ℝ) - G2| ≤ 2 := hbYs.le
  have hbY2 : |((Y + 2 : ℤ) : ℝ) - G2| ≤ 2 := hbY2s.le
  -- the misalignment `T₀`
  set T0 : ℤ := 2 * (X - Y) - N with hT0def
  have hT0r : (T0 : ℝ) = 2 * ((X : ℝ) - G1) - 2 * ((Y : ℝ) - G2) := by
    rw [hT0def]; push_cast; linarith
  have hT0Z : (T0 : ℝ) = 2 * ((X : ℝ) - (Y : ℝ)) - (N : ℝ) := by
    rw [hT0def]; push_cast; ring
  have hT0hi : T0 ≤ 3 := by
    have h : (T0 : ℝ) < 4 := by rw [hT0r]; linarith
    have h' : T0 < 4 := by exact_mod_cast h
    omega
  have hT0lo : -3 ≤ T0 := by
    have h : (-4 : ℝ) < (T0 : ℝ) := by rw [hT0r]; linarith
    have h' : (-4 : ℤ) < T0 := by exact_mod_cast h
    omega
  -- the two arc bounds
  have harc : 2 * G1 ≤ 2 * (X : ℝ) + 4 - (T0 : ℝ) := by rw [hT0r]; linarith
  have harc2 : 2 * (X : ℝ) - (T0 : ℝ) ≤ 2 * G1 := by rw [hT0r]; linarith
  -- soft data at the corners
  obtain ⟨s00a, s00b, s00c, s00d, -⟩ :=
    five_soft (N := N) (A1 := X) (A2 := Y) hr hr1 hr2 hN hbX hbY
  obtain ⟨s01a, s01b, s01c, s01d, -⟩ :=
    five_soft (N := N) (A1 := X) (A2 := Y + 2) hr hr1 hr2 hN hbX hbY2
  obtain ⟨s10a, s10b, s10c, s10d, -⟩ :=
    five_soft (N := N) (A1 := X + 2) (A2 := Y) hr hr1 hr2 hN hbX2 hbY
  obtain ⟨s11a, s11b, s11c, s11d, -⟩ :=
    five_soft (N := N) (A1 := X + 2) (A2 := Y + 2) hr hr1 hr2 hN hbX2 hbY2
  have hb00 : X - Y - N < 0 := by omega
  have hb01 : X - (Y + 2) - N < 0 := by omega
  have hb10 : X + 2 - Y - N < 0 := by omega
  have hb11 : X + 2 - (Y + 2) - N < 0 := by omega
  -- coarse localization at the two extreme corners
  have hcu00 : 0 ≤ Qtil (N : ℝ) (X : ℝ) (Y : ℝ) ((X : ℝ) - 2 * G1 + 1) :=
    coarse_up hr hr1 hr2 hNr hbX hbY
  have hcd11 : Qtil (N : ℝ) ((X + 2 : ℤ) : ℝ) ((Y + 2 : ℤ) : ℝ)
      (((X + 2 : ℤ) : ℝ) - 2 * G1 - 1) ≤ 0 := coarse_dn hr hr1 hr2 hNr hbX2 hbY2
  -- the coarse lower bound, transported to the far corner's lower points
  have hfar : ∀ v : ℤ, (v : ℝ) ≤ ((X + 2 : ℤ) : ℝ) - 2 * G1 - 1 →
      Qtil N (X + 2) (Y + 2) v ≤ 0 := by
    intro v hv
    refine Qtil_int_anti hb11 s11d hv ?_ hcd11
    push_cast
    linarith
  -- the criterion at one of the corners
  have key : FiveCrit N X Y ∨ FiveCrit N X (Y + 2) ∨ FiveCrit N (X + 2) (Y + 2) ∨
      FiveCrit N (X + 2) Y := by
    rcases le_or_gt 0 T0 with hT0 | hT0
    · -- `T₀ ≥ 0`: walk `(0,0) → (0,1) → (1,1)`
      have hP00 : 0 ≤ Qtil N X Y (-X + 2) := by
        refine Qtil_int_of_real hb00 s00d ?_ (by omega) hcu00
        push_cast
        linarith
      have hS00 : 0 ≤ Qtil N X Y (-X + 2 + T0) :=
        Qtil_mono_int hb00 s00d (by omega) (by omega) hP00
      -- the walk, once the base corner has failed low
      have step : 0 < Qtil N X Y (-X - 2 + T0) →
          FiveCrit N X (Y + 2) ∨ FiveCrit N (X + 2) (Y + 2) := by
        intro hW00
        -- hand-off (ii) carries the failure to `(0,1)`
        have e1 : Qtil N X Y (Y + 2) = Qtil N X Y (-X - 2 + T0) := by
          rw [show (-X - 2 + T0 : ℤ) = X - Y - N - (Y + 2) from by omega, Qtil_symm]
        have hS01 : 0 < Qtil N X (Y + 2) (-X + 2 + (T0 - 4)) := by
          rw [show (-X + 2 + (T0 - 4) : ℤ) = X - (Y + 2) - N - Y from by omega, Qtil_symm,
            ← handoff_two, e1]
          exact hW00
        have hP01 : 0 < Qtil N X (Y + 2) (-X + 2) :=
          Qtil_int_mono hb01 s01d (by omega) (by omega) hS01
        by_cases hM01 : Qtil N X (Y + 2) (-X - 2) ≤ 0
        · refine Or.inl (FiveCrit_of_points hP01.le hM01 ?_ ?_)
          · rw [show (2 * (X - (Y + 2)) - N : ℤ) = T0 - 4 from by omega]
            exact hS01.le
          · rw [show (2 * (X - (Y + 2)) - N : ℤ) = T0 - 4 from by omega]
            by_contra hcon
            push_neg at hcon
            linarith [Qtil_int_mono hb01 s01d
              (show -X - 2 + (T0 - 4) ≤ -X - 2 from by omega) (by omega) hcon]
        · -- hand-off (i) carries it to `(1,1)`
          push_neg at hM01
          have hP11 : 0 < Qtil N (X + 2) (Y + 2) (-X) := by
            rw [← handoff_one]; exact hM01
          have hS11 : 0 < Qtil N (X + 2) (Y + 2) (-X + T0) :=
            Qtil_int_mono hb11 s11d (by omega) (by omega) hP11
          refine Or.inr (FiveCrit_of_points ?_ ?_ ?_ ?_)
          · rw [show (-(X + 2) + 2 : ℤ) = -X from by omega]; exact hP11.le
          · refine hfar _ ?_
            push_cast
            linarith
          · rw [show (-(X + 2) + 2 + (2 * (X + 2 - (Y + 2)) - N) : ℤ) = -X + T0 from by omega]
            exact hS11.le
          · refine hfar _ ?_
            push_cast
            linarith
      by_cases hM00 : Qtil N X Y (-X - 2) ≤ 0
      · by_cases hW00 : Qtil N X Y (-X - 2 + T0) ≤ 0
        · refine Or.inl (FiveCrit_of_points hP00 hM00 ?_ ?_)
          · rw [show (2 * (X - Y) - N : ℤ) = T0 from by omega]; exact hS00
          · rw [show (2 * (X - Y) - N : ℤ) = T0 from by omega]; exact hW00
        · push_neg at hW00
          exact (step hW00).elim (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr (Or.inl h))
      · push_neg at hM00
        have hW00 : 0 < Qtil N X Y (-X - 2 + T0) :=
          Qtil_int_mono hb00 s00d (by omega) (by omega) hM00
        exact (step hW00).elim (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr (Or.inl h))
    · -- `T₀ < 0`: walk `(0,0) → (1,0) → (1,1)`
      have hS00 : 0 ≤ Qtil N X Y (-X + 2 + T0) := by
        refine Qtil_int_of_real hb00 s00d ?_ (by omega) hcu00
        push_cast
        linarith
      have hP00 : 0 ≤ Qtil N X Y (-X + 2) :=
        Qtil_mono_int hb00 s00d (by omega) (by omega) hS00
      have step : 0 < Qtil N X Y (-X - 2) →
          FiveCrit N (X + 2) Y ∨ FiveCrit N (X + 2) (Y + 2) := by
        intro hM00
        -- hand-off (i) carries the failure to `(1,0)`
        have hP10 : 0 < Qtil N (X + 2) Y (-X) := by rw [← handoff_one]; exact hM00
        have hS10 : 0 < Qtil N (X + 2) Y (-X + (T0 + 4)) :=
          Qtil_int_mono hb10 s10d (by omega) (by omega) hP10
        by_cases hW10 : Qtil N (X + 2) Y (-X + T0) ≤ 0
        · refine Or.inl (FiveCrit_of_points ?_ ?_ ?_ ?_)
          · rw [show (-(X + 2) + 2 : ℤ) = -X from by omega]; exact hP10.le
          · rw [show (-(X + 2) - 2 : ℤ) = -X - 4 from by omega]
            by_contra hcon
            push_neg at hcon
            linarith [Qtil_int_mono hb10 s10d
              (show -X - 4 ≤ -X + T0 from by omega) (by omega) hcon]
          · rw [show (-(X + 2) + 2 + (2 * (X + 2 - Y) - N) : ℤ) = -X + (T0 + 4) from by omega]
            exact hS10.le
          · rw [show (-(X + 2) - 2 + (2 * (X + 2 - Y) - N) : ℤ) = -X + T0 from by omega]
            exact hW10
        · -- hand-off (ii) carries it to `(1,1)`
          push_neg at hW10
          have hS11 : 0 < Qtil N (X + 2) (Y + 2) (-X + T0) := by
            have e1 : Qtil N (X + 2) Y (Y + 2) = Qtil N (X + 2) Y (-X + T0) := by
              rw [show (-X + T0 : ℤ) = X + 2 - Y - N - (Y + 2) from by omega, Qtil_symm]
            have e2 : Qtil N (X + 2) (Y + 2) Y = Qtil N (X + 2) (Y + 2) (-X + T0) := by
              rw [show (-X + T0 : ℤ) = X + 2 - (Y + 2) - N - Y from by omega, Qtil_symm]
            rw [← e2, ← handoff_two, e1]
            exact hW10
          have hP11 : 0 < Qtil N (X + 2) (Y + 2) (-X) :=
            Qtil_int_mono hb11 s11d (by omega) (by omega) hS11
          refine Or.inr (FiveCrit_of_points ?_ ?_ ?_ ?_)
          · rw [show (-(X + 2) + 2 : ℤ) = -X from by omega]; exact hP11.le
          · refine hfar _ ?_
            push_cast
            linarith
          · rw [show (-(X + 2) + 2 + (2 * (X + 2 - (Y + 2)) - N) : ℤ) = -X + T0 from by omega]
            exact hS11.le
          · refine hfar _ ?_
            push_cast
            linarith
      by_cases hW00 : Qtil N X Y (-X - 2 + T0) ≤ 0
      · by_cases hM00 : Qtil N X Y (-X - 2) ≤ 0
        · refine Or.inl (FiveCrit_of_points hP00 hM00 ?_ ?_)
          · rw [show (2 * (X - Y) - N : ℤ) = T0 from by omega]; exact hS00
          · rw [show (2 * (X - Y) - N : ℤ) = T0 from by omega]; exact hW00
        · push_neg at hM00
          exact (step hM00).elim (fun h => Or.inr (Or.inr (Or.inr h)))
            fun h => Or.inr (Or.inr (Or.inl h))
      · push_neg at hW00
        have hM00 : 0 < Qtil N X Y (-X - 2) :=
          Qtil_int_mono hb00 s00d (by omega) (by omega) hW00
        exact (step hM00).elim (fun h => Or.inr (Or.inr (Or.inr h)))
          fun h => Or.inr (Or.inr (Or.inl h))
  -- read off the witness
  rcases key with h | h | h | h
  · exact ⟨T1, T2, by rw [← hXdef]; exact hbXs, by rw [← hYdef]; exact hbYs,
      by rw [← hXdef, ← hYdef]; exact h⟩
  · exact ⟨T1, T2 - 1, by rw [← hXdef]; exact hbXs,
      by rw [show N - 2 * (T2 - 1) = Y + 2 from by omega]; exact hbY2s,
      by rw [← hXdef, show N - 2 * (T2 - 1) = Y + 2 from by omega]; exact h⟩
  · exact ⟨T1 - 1, T2 - 1, by rw [show N - 2 * (T1 - 1) = X + 2 from by omega]; exact hbX2s,
      by rw [show N - 2 * (T2 - 1) = Y + 2 from by omega]; exact hbY2s,
      by rw [show N - 2 * (T1 - 1) = X + 2 from by omega,
        show N - 2 * (T2 - 1) = Y + 2 from by omega]; exact h⟩
  · exact ⟨T1 - 1, T2, by rw [show N - 2 * (T1 - 1) = X + 2 from by omega]; exact hbX2s,
      by rw [← hYdef]; exact hbYs,
      by rw [show N - 2 * (T1 - 1) = X + 2 from by omega, ← hYdef]; exact h⟩

/-! ## Small `N` -/

/-- The remaining range `5 ≤ N ≤ 19`, by explicit table. -/
theorem five_small {N : ℤ} (h5 : 5 ≤ N) (h19 : N ≤ 19) :
    ∃ t1 t2 : ℤ, 1 ≤ t1 ∧ t1 < t2 ∧ 2 * t2 < N ∧
      0 < Etil N (N - 2 * t1) (N - 2 * t2) ∧
      2 * (-(N - 2 * t1) - 2) ≤ (N - 2 * t1) - (N - 2 * t2) - N ∧
      |((N - 2 * t1 : ℤ) : ℝ) - (N : ℝ) * (1 + Real.sqrt 5) / 4| < 2 ∧
      |((N - 2 * t2 : ℤ) : ℝ) - (N : ℝ) * (Real.sqrt 5 - 1) / 4| < 2 ∧
      FiveCrit N (N - 2 * t1) (N - 2 * t2) := by
  have hr : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr0 : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hr1 : 2236 / 1000 ≤ Real.sqrt 5 := by nlinarith
  have hr2 : Real.sqrt 5 ≤ 22361 / 10000 := by nlinarith
  interval_cases N
  · exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num [Etil],
      by norm_num, by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by norm_num [FiveCrit, Qtil, Etil]⟩
  · exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num [Etil],
      by norm_num, by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by norm_num [FiveCrit, Qtil, Etil]⟩
  · exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num [Etil],
      by norm_num, by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by norm_num [FiveCrit, Qtil, Etil]⟩
  · exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num [Etil],
      by norm_num, by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by norm_num [FiveCrit, Qtil, Etil]⟩
  · exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num [Etil],
      by norm_num, by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by norm_num [FiveCrit, Qtil, Etil]⟩
  · exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num [Etil],
      by norm_num, by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by norm_num [FiveCrit, Qtil, Etil]⟩
  · exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num [Etil],
      by norm_num, by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by norm_num [FiveCrit, Qtil, Etil]⟩
  · exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num [Etil],
      by norm_num, by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by norm_num [FiveCrit, Qtil, Etil]⟩
  · exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num [Etil],
      by norm_num, by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by norm_num [FiveCrit, Qtil, Etil]⟩
  · exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num [Etil],
      by norm_num, by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by norm_num [FiveCrit, Qtil, Etil]⟩
  · exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num [Etil],
      by norm_num, by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by norm_num [FiveCrit, Qtil, Etil]⟩
  · exact ⟨2, 6, by norm_num, by norm_num, by norm_num, by norm_num [Etil],
      by norm_num, by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by norm_num [FiveCrit, Qtil, Etil]⟩
  · exact ⟨2, 6, by norm_num, by norm_num, by norm_num, by norm_num [Etil],
      by norm_num, by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by norm_num [FiveCrit, Qtil, Etil]⟩
  · exact ⟨2, 6, by norm_num, by norm_num, by norm_num, by norm_num [Etil],
      by norm_num, by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by norm_num [FiveCrit, Qtil, Etil]⟩
  · exact ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num [Etil],
      by norm_num, by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by push_cast; rw [abs_lt]; constructor <;> nlinarith,
      by norm_num [FiveCrit, Qtil, Etil]⟩

/-! ## Assembly -/

/-- **`thm:dfivecomplete`, certificate form.**  At every `N ≥ 5` some symmetric
rounding of the Chebyshev nodes certifies. -/
theorem five_exists {N : ℤ} (hN : 5 ≤ N) :
    ∃ t1 t2 : ℤ, 1 ≤ t1 ∧ t1 < t2 ∧ 2 * t2 < N ∧
      |((N - 2 * t1 : ℤ) : ℝ) - (N : ℝ) * (1 + Real.sqrt 5) / 4| < 2 ∧
      |((N - 2 * t2 : ℤ) : ℝ) - (N : ℝ) * (Real.sqrt 5 - 1) / 4| < 2 ∧
      ∀ z : ℤ, 0 ≤ z → z ≤ N →
        |(DP 5 (fun i => ((fiveNodes N t1 t2 i : ℤ) : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1 := by
  have hr : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr0 : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hr1 : 2236 / 1000 ≤ Real.sqrt 5 := by nlinarith
  have hr2 : Real.sqrt 5 ≤ 22361 / 10000 := by nlinarith
  rcases le_or_gt N 19 with h | h
  · obtain ⟨t1, t2, h1, h2, h3, hE, hv, hw1, hw2, hc⟩ := five_small hN h
    exact ⟨t1, t2, h1, h2, h3, hw1, hw2,
      five_certifies h1 h2 h3 hE hv hc.1 hc.2.2.1 hc.2.1 hc.2.2.2⟩
  · obtain ⟨t1, t2, hw1, hw2, hc⟩ := five_corner_exists (N := N) (by omega)
    obtain ⟨sa, sb, sc, sd, sv⟩ :=
      five_soft (N := N) (A1 := N - 2 * t1) (A2 := N - 2 * t2) hr hr1 hr2 (by omega) hw1.le hw2.le
    exact ⟨t1, t2, by omega, by omega, by omega, hw1, hw2,
      five_certifies (by omega) (by omega) (by omega) sd sv hc.1 hc.2.2.1 hc.2.1 hc.2.2.2⟩

/-! ## The Chebyshev targets at `d = 5` -/

lemma sin_sq_eq (x : ℝ) : Real.sin x ^ 2 = (1 - Real.cos (2 * x)) / 2 := by
  have h := Real.cos_two_mul x
  have h2 := Real.sin_sq_add_cos_sq x
  linarith

lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have hr : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [show (2 : ℝ) * Real.pi / 5 = 2 * (Real.pi / 5) from by ring, Real.cos_two_mul,
    Real.cos_pi_div_five]
  linear_combination (1 / 8 : ℝ) * hr

lemma sin_sq_target_one : Real.sin (Real.pi / 10) ^ 2 = (3 - Real.sqrt 5) / 8 := by
  rw [sin_sq_eq, show (2 : ℝ) * (Real.pi / 10) = Real.pi / 5 from by ring, Real.cos_pi_div_five]
  ring

lemma sin_sq_target_two : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := by
  rw [sin_sq_eq, show (2 : ℝ) * (Real.pi / 5) = 2 * Real.pi / 5 from by ring,
    cos_two_pi_div_five]
  ring

lemma sin_sq_target_three : Real.sin (3 * Real.pi / 10) ^ 2 = (3 + Real.sqrt 5) / 8 := by
  rw [sin_sq_eq, show (2 : ℝ) * (3 * Real.pi / 10) = Real.pi - 2 * Real.pi / 5 from by ring,
    Real.cos_pi_sub, cos_two_pi_div_five]
  ring

lemma sin_sq_target_four : Real.sin (2 * Real.pi / 5) ^ 2 = (5 + Real.sqrt 5) / 8 := by
  rw [sin_sq_eq, show (2 : ℝ) * (2 * Real.pi / 5) = Real.pi - Real.pi / 5 from by ring,
    Real.cos_pi_sub, Real.cos_pi_div_five]
  ring

/-! ## The main theorem -/

/-- **`thm:dfivecomplete`, full form.**  `conj:rounding` holds for `d = 5`:
for every `n ≥ 6` some symmetric floor/ceil rounding of the Chebyshev points
certifies, `g_P` is the unique best degree-`5` approximation of `OR_n`, and
`α₅(OR_n) = 2/(1 + B_P)` exactly. -/
theorem five_conjecture_full {n : ℕ} (hn : 6 ≤ n) : CertifiedOptimalRounding n 5 := by
  have hN5 : (5 : ℤ) ≤ (n : ℤ) - 1 := by
    have : (6 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    omega
  obtain ⟨t1, t2, h1, h2, h3, hw1, hw2, hcert⟩ := five_exists hN5
  set N : ℤ := (n : ℤ) - 1 with hNdef
  have hNr : ((N : ℤ) : ℝ) = (n : ℝ) - 1 := by rw [hNdef]; push_cast; ring
  refine full_of_certifying_rounding (d := 5) (tz := fiveNodes N t1 t2) ?_ rfl rfl ?_ hcert
  · intro i hi
    interval_cases i <;>
      simp only [Nat.reduceAdd, fiveNodes_zero, fiveNodes_one, fiveNodes_two,
        fiveNodes_three, fiveNodes_four, fiveNodes_five] <;> omega
  · -- the nodes are floor/ceil roundings of the targets
    have hpi : ∀ k : ℕ,
        ((k : ℝ) * Real.pi / (2 * ((5 : ℕ) : ℝ))) = (k : ℝ) * Real.pi / 10 := by
      intro k; push_cast; ring
    intro k hk0 hk5
    interval_cases k
    · rw [fiveNodes_one, hpi 1,
        show ((1 : ℕ) : ℝ) * Real.pi / 10 = Real.pi / 10 from by push_cast; ring,
        sin_sq_target_one]
      refine round_of_abs_lt_one ?_
      rw [show ((t1 : ℤ) : ℝ) - ((n : ℝ) - 1) * ((3 - Real.sqrt 5) / 8)
          = -(((N - 2 * t1 : ℤ) : ℝ) - (N : ℝ) * (1 + Real.sqrt 5) / 4) / 2 from by
        rw [← hNr]; push_cast; ring, abs_div, abs_neg]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    · rw [fiveNodes_two, hpi 2,
        show ((2 : ℕ) : ℝ) * Real.pi / 10 = Real.pi / 5 from by push_cast; ring,
        sin_sq_target_two]
      refine round_of_abs_lt_one ?_
      rw [show ((t2 : ℤ) : ℝ) - ((n : ℝ) - 1) * ((5 - Real.sqrt 5) / 8)
          = -(((N - 2 * t2 : ℤ) : ℝ) - (N : ℝ) * (Real.sqrt 5 - 1) / 4) / 2 from by
        rw [← hNr]; push_cast; ring, abs_div, abs_neg]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    · rw [fiveNodes_three, hpi 3,
        show ((3 : ℕ) : ℝ) * Real.pi / 10 = 3 * Real.pi / 10 from by push_cast; ring,
        sin_sq_target_three]
      refine round_of_abs_lt_one ?_
      rw [show (((N - t2 : ℤ)) : ℝ) - ((n : ℝ) - 1) * ((3 + Real.sqrt 5) / 8)
          = (((N - 2 * t2 : ℤ) : ℝ) - (N : ℝ) * (Real.sqrt 5 - 1) / 4) / 2 from by
        rw [← hNr]; push_cast; ring, abs_div]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    · rw [fiveNodes_four, hpi 4,
        show ((4 : ℕ) : ℝ) * Real.pi / 10 = 2 * Real.pi / 5 from by push_cast; ring,
        sin_sq_target_four]
      refine round_of_abs_lt_one ?_
      rw [show (((N - t1 : ℤ)) : ℝ) - ((n : ℝ) - 1) * ((5 + Real.sqrt 5) / 8)
          = (((N - 2 * t1 : ℤ) : ℝ) - (N : ℝ) * (1 + Real.sqrt 5) / 4) / 2 from by
        rw [← hNr]; push_cast; ring, abs_div]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith

/-- **`thm:dfivecomplete`, value form**: `RoundingConjectureValue n 5` for
every `n ≥ 6`. -/
theorem five_conjecture {n : ℕ} (hn : 6 ≤ n) : RoundingConjectureValue n 5 :=
  full_imp_value (five_conjecture_full hn)

end ApproxDegOr
