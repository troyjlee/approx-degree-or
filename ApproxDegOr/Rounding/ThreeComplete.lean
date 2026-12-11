import ApproxDegOr.Rounding.MainTheorem
import ApproxDegOr.Rounding.FourCase
import ApproxDegOr.Rounding.SixComplete

set_option linter.style.header false
-- `show` is used to reduce node evaluations by defeq.
set_option linter.style.show false

/-!
# Degree three, completely (`prop:dthree`), and the small-degree capstone

`conj:rounding` holds **in full** at `d = 3`, for every `n ≥ 4` with no
threshold — closing the last small-degree gap.

The route is simpler than the paper's `prop:dthree` (which traps one free
root of `D₃ − 1` and one of `D₃ + 1`): for a rounding **symmetric about the
centre**, `t₂ = N − t₁`, the cubic is odd in the doubled centred variable
`u = 2z − N` and factors *completely* over the rationals.  With
`A := N − 2t₁` and `κ := 1/(N·A·(N−A))`,

  `D₃ = κ·u(u² − M)`,  `M = N² − A(N−A)`,
  `D₃ − 1 = κ(u − N)(u + A)(u + (N−A))`,
  `D₃ + 1 = κ(u + N)(u − A)(u − (N−A))`,

so there are **no free roots at all** — the paper's `r, r̃` are exactly
`−(N−A)` and `N−A`.  Since `u ≤ N` and `u ≥ −N` on the grid, the certificate
reduces to `(u+A)(u+(N−A)) ≥ 0` and `(u−A)(u−(N−A)) ≥ 0` at every grid
integer.  Both pairs are separated by `|N − 4t₁|` and offset from `u` by an
even integer, so the parity trichotomy (`pair_nonneg_of_close`, the `d = 3`
analogue of the `d = 2` step) closes them as soon as `|4t₁ − N| ≤ 2` — that
is, for the **nearest** rounding of `N/4` (either choice at a tie).  No gap
hypothesis: at `n = 4` the nodes are the four consecutive integers.

Main results:
* `three_sym_certifies` — the certificate, for every `N ≥ 3`;
* `three_conjecture_full` — `prop:dthree`: `CertifiedOptimalRounding n 3`
  for every `n ≥ 4`; `three_conjecture` is the value form;
* `small_degrees_full` — **the small-degree capstone**: for every
  `1 ≤ d ≤ 6` and every `n > d`, a floor/ceil rounding of the Chebyshev
  targets certifies, `g_P` is the unique best degree-`d` approximation of
  `OR_n`, and `α_d(OR_n) = 2/(1+B_P)` exactly.
-/

namespace ApproxDegOr

open Real Finset Polynomial

/-! ## The symmetric cubic -/

/-- The `d = 3` nodes `{0, t₁, N − t₁, N}`. -/
def threeNodes (N t1 : ℤ) : ℕ → ℤ := fun i =>
  if i = 0 then 0 else if i = 1 then t1 else if i = 2 then N - t1 else N

@[simp] lemma threeNodes_zero (N t1 : ℤ) : threeNodes N t1 0 = 0 := rfl
@[simp] lemma threeNodes_one (N t1 : ℤ) : threeNodes N t1 1 = t1 := rfl
@[simp] lemma threeNodes_two (N t1 : ℤ) : threeNodes N t1 2 = N - t1 := rfl
@[simp] lemma threeNodes_three (N t1 : ℤ) : threeNodes N t1 3 = N := rfl

/-- The odd centred cubic `E(z) = κ(2z−N)((2z−N)² − M)`,
`M = N² − (N−2T)(2T)`, which is `D_P` for the symmetric nodes
`{0, T, N−T, N}` once `κ` is normalised by `κ·N(N−2T)(2T) = 1`. -/
noncomputable def Dthree (N T κ : ℝ) : ℝ[X] :=
  C κ * ((2 * X - C N) *
    ((2 * X - C N) ^ 2 - C (N ^ 2 - (N - 2 * T) * (2 * T))))

lemma Dthree_eval (N T κ z : ℝ) :
    (Dthree N T κ).eval z
      = κ * ((2 * z - N) *
          ((2 * z - N) ^ 2 - (N ^ 2 - (N - 2 * T) * (2 * T)))) := by
  simp [Dthree]

lemma Dthree_natDegree_le (N T κ : ℝ) : (Dthree N T κ).natDegree ≤ 3 := by
  unfold Dthree
  compute_degree

/-- `D_P = D₃` for symmetric nodes `0 < T < N − T < N`, with `κ` normalised
by `κ·N(N−2T)(2T) = 1`. -/
lemma DP_three_eq {t : ℕ → ℝ} {T N κ : ℝ} (h0 : t 0 = 0) (h1 : t 1 = T)
    (h2 : t 2 = N - T) (h3 : t 3 = N) (hT0 : 0 < T) (hTN : 2 * T < N)
    (hκ : κ * (N * ((N - 2 * T) * (2 * T))) = 1) :
    DP 3 t = Dthree N T κ := by
  have hadj : ∀ i, i < 3 → t i < t (i + 1) := by
    intro i hi
    interval_cases i
    · show t 0 < t 1
      rw [h0, h1]
      exact hT0
    · show t 1 < t 2
      rw [h1, h2]
      linarith
    · show t 2 < t 3
      rw [h2, h3]
      linarith
  refine DP_eq_of_natDegree_of_eval hadj (Dthree_natDegree_le N T κ) ?_
  intro k hk
  interval_cases k
  · rw [h0, Dthree_eval]
    norm_num
    linear_combination hκ
  · rw [h1, Dthree_eval]
    norm_num
    linear_combination hκ
  · rw [h2, Dthree_eval]
    norm_num
    linear_combination -hκ
  · rw [h3, Dthree_eval]
    norm_num
    linear_combination hκ

/-- **The parity step** (the `d = 3` analogue of the `d = 2` argument): an
integer at even offset from `a` cannot lie strictly between `a` and `b` when
`|a − b| ≤ 2`, so `(u − a)(u − b) ≥ 0`. -/
lemma pair_nonneg_of_close {a b u : ℤ} (hab : (a - b) ^ 2 ≤ 4) {j : ℤ}
    (hu : u = a + 2 * j) : 0 ≤ (u - a) * (u - b) := by
  have h1 : a - b ≤ 2 := by nlinarith [sq_nonneg (a - b - 2)]
  have h2 : -2 ≤ a - b := by nlinarith [sq_nonneg (a - b + 2)]
  subst hu
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have hf1 : a + 2 * j - a ≤ 0 := by omega
    have hf2 : a + 2 * j - b ≤ 0 := by omega
    nlinarith [hf1, hf2]
  · simp
  · have hf1 : 0 ≤ a + 2 * j - a := by omega
    have hf2 : 0 ≤ a + 2 * j - b := by omega
    exact mul_nonneg hf1 hf2

/-! ## The certificate -/

set_option maxHeartbeats 800000 in
-- Two quartic sign estimates from the explicit factorisations; the nlinarith
-- calls need the accumulated context.
/-- **`prop:dthree`, certificate half.**  For every `N ≥ 3`, the symmetric
nearest rounding — `t₂ = N − t₁` with `|4t₁ − N| ≤ 2` — certifies:
`|D_P(z)| ≤ 1` at every integer `z ∈ [0, N]`.  No gap hypothesis. -/
theorem three_sym_certifies {N t1 : ℤ} (ht10 : 0 < t1) (ht1N : 2 * t1 < N)
    (hs : (4 * t1 - N) ^ 2 ≤ 4) :
    ∀ z : ℤ, 0 ≤ z → z ≤ N →
      |(DP 3 (fun i => ((threeNodes N t1 i : ℤ) : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1 := by
  have ht10r : (0 : ℝ) < (t1 : ℝ) := by exact_mod_cast ht10
  have ht1Nr : 2 * (t1 : ℝ) < (N : ℝ) := by exact_mod_cast ht1N
  have hprod : (0 : ℝ) < (N : ℝ) * (((N : ℝ) - 2 * (t1 : ℝ)) * (2 * (t1 : ℝ))) := by
    have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
    exact mul_pos hN0 (mul_pos (by linarith) (by linarith))
  have hκpos : (0 : ℝ)
      < 1 / ((N : ℝ) * (((N : ℝ) - 2 * (t1 : ℝ)) * (2 * (t1 : ℝ)))) :=
    div_pos (by norm_num) hprod
  have hκ : 1 / ((N : ℝ) * (((N : ℝ) - 2 * (t1 : ℝ)) * (2 * (t1 : ℝ))))
      * ((N : ℝ) * (((N : ℝ) - 2 * (t1 : ℝ)) * (2 * (t1 : ℝ)))) = 1 :=
    div_mul_cancel₀ _ hprod.ne'
  have hDP : DP 3 (fun i => ((threeNodes N t1 i : ℤ) : ℝ))
      = Dthree ((N : ℤ) : ℝ) ((t1 : ℤ) : ℝ)
          (1 / ((N : ℝ) * (((N : ℝ) - 2 * (t1 : ℝ)) * (2 * (t1 : ℝ))))) :=
    DP_three_eq (by simp) (by simp)
      (by show ((N - t1 : ℤ) : ℝ) = (N : ℝ) - (t1 : ℝ); push_cast; ring)
      (by simp) ht10r ht1Nr hκ
  intro z hz0 hzN
  have hz0r : (0 : ℝ) ≤ ((z : ℤ) : ℝ) := by exact_mod_cast hz0
  have hzNr : ((z : ℤ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hzN
  -- the two parity sign facts, in `ℤ` then in `ℝ`
  have hpair₁ := pair_nonneg_of_close (a := 2 * t1 - N) (b := -(2 * t1))
    (u := 2 * z - N) (j := z - t1) (by nlinarith [hs]) (by ring)
  have hpair₂ := pair_nonneg_of_close (a := N - 2 * t1) (b := 2 * t1)
    (u := 2 * z - N) (j := z + t1 - N) (by nlinarith [hs]) (by ring)
  have hp1R : (0 : ℝ) ≤ (2 * ((z : ℤ) : ℝ) - (N : ℝ) - (2 * (t1 : ℝ) - (N : ℝ)))
      * (2 * ((z : ℤ) : ℝ) - (N : ℝ) - -(2 * (t1 : ℝ))) := by
    exact_mod_cast hpair₁
  have hp2R : (0 : ℝ) ≤ (2 * ((z : ℤ) : ℝ) - (N : ℝ) - ((N : ℝ) - 2 * (t1 : ℝ)))
      * (2 * ((z : ℤ) : ℝ) - (N : ℝ) - 2 * (t1 : ℝ)) := by
    exact_mod_cast hpair₂
  rw [hDP, Dthree_eval, abs_le]
  constructor
  · -- `D ≥ −1`: `D + 1 = κ(u+N)(u−A)(u−(N−A))`, all factors controlled
    have hY : (0 : ℝ)
        ≤ 1 / ((N : ℝ) * (((N : ℝ) - 2 * (t1 : ℝ)) * (2 * (t1 : ℝ))))
          * ((2 * ((z : ℤ) : ℝ))
            * ((2 * ((z : ℤ) : ℝ) - (N : ℝ) - ((N : ℝ) - 2 * (t1 : ℝ)))
              * (2 * ((z : ℤ) : ℝ) - (N : ℝ) - 2 * (t1 : ℝ)))) :=
      mul_nonneg hκpos.le (mul_nonneg (by linarith) hp2R)
    nlinarith [hY, hκ]
  · -- `D ≤ 1`: `D − 1 = κ(u−N)(u+A)(u+(N−A))`, the first factor nonpositive
    have h1 : (2 * ((z : ℤ) : ℝ) - 2 * (N : ℝ))
        * ((2 * ((z : ℤ) : ℝ) - (N : ℝ) - (2 * (t1 : ℝ) - (N : ℝ)))
          * (2 * ((z : ℤ) : ℝ) - (N : ℝ) - -(2 * (t1 : ℝ)))) ≤ 0 :=
      mul_nonpos_iff.mpr (Or.inr ⟨by linarith, hp1R⟩)
    have hX : 1 / ((N : ℝ) * (((N : ℝ) - 2 * (t1 : ℝ)) * (2 * (t1 : ℝ))))
        * ((2 * ((z : ℤ) : ℝ) - 2 * (N : ℝ))
          * ((2 * ((z : ℤ) : ℝ) - (N : ℝ) - (2 * (t1 : ℝ) - (N : ℝ)))
            * (2 * ((z : ℤ) : ℝ) - (N : ℝ) - -(2 * (t1 : ℝ))))) ≤ 0 :=
      mul_nonpos_iff.mpr (Or.inl ⟨hκpos.le, h1⟩)
    nlinarith [hX, hκ]

/-! ## The main theorem at `d = 3` -/

/-- **`prop:dthree`, full form.**  `conj:rounding` holds in full at `d = 3`:
for every `n ≥ 4` the symmetric nearest rounding of the Chebyshev targets
certifies, `g_P` is the unique best degree-`3` approximation of `OR_n`, and
`α₃(OR_n) = 2/(1 + B_P)` exactly — no threshold. -/
theorem three_conjecture_full {n : ℕ} (hn : 4 ≤ n) : CertifiedOptimalRounding n 3 := by
  have hn4 : (4 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hT0 : 0 < ((n : ℤ) + 1) / 4 := by omega
  have hTN : 2 * (((n : ℤ) + 1) / 4) < (n : ℤ) - 1 := by omega
  have hs : (4 * (((n : ℤ) + 1) / 4) - ((n : ℤ) - 1)) ^ 2 ≤ 4 := by
    have h4 : 4 * (((n : ℤ) + 1) / 4) - ((n : ℤ) - 1) = -1 ∨
        4 * (((n : ℤ) + 1) / 4) - ((n : ℤ) - 1) = 0 ∨
        4 * (((n : ℤ) + 1) / 4) - ((n : ℤ) - 1) = 1 ∨
        4 * (((n : ℤ) + 1) / 4) - ((n : ℤ) - 1) = 2 := by omega
    rcases h4 with h | h | h | h <;> rw [h] <;> norm_num
  have h1 : (-2 : ℤ) ≤ 4 * (((n : ℤ) + 1) / 4) - ((n : ℤ) - 1) := by omega
  have h2 : 4 * (((n : ℤ) + 1) / 4) - ((n : ℤ) - 1) ≤ 2 := by omega
  have hlo := (Int.cast_le (R := ℝ)).mpr h1
  have hhi := (Int.cast_le (R := ℝ)).mpr h2
  push_cast at hlo hhi
  refine full_of_certifying_rounding (d := 3)
    (tz := threeNodes ((n : ℤ) - 1) (((n : ℤ) + 1) / 4))
    (fun i hi => ?_) rfl rfl (fun k hk0 hk3 => ?_) ?_
  · interval_cases i
    · show (0 : ℤ) < ((n : ℤ) + 1) / 4
      omega
    · show ((n : ℤ) + 1) / 4 < ((n : ℤ) - 1) - ((n : ℤ) + 1) / 4
      omega
    · show ((n : ℤ) - 1) - ((n : ℤ) + 1) / 4 < (n : ℤ) - 1
      omega
  · -- the nodes round the targets `sin²(π/6) = 1/4`, `sin²(π/3) = 3/4`
    interval_cases k
    · rw [threeNodes_one]
      have hsin : Real.sin (((1 : ℕ) : ℝ) * Real.pi / (2 * ((3 : ℕ) : ℝ))) ^ 2
          = 1 / 4 := by
        rw [show ((1 : ℕ) : ℝ) * Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 6 from by
            push_cast; ring,
          Real.sin_pi_div_six]
        norm_num
      refine round_of_abs_lt_one ?_
      rw [hsin, abs_lt]
      constructor <;> linarith
    · rw [threeNodes_two]
      have hsin : Real.sin (((2 : ℕ) : ℝ) * Real.pi / (2 * ((3 : ℕ) : ℝ))) ^ 2
          = 3 / 4 := by
        rw [show ((2 : ℕ) : ℝ) * Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 3 from by
            push_cast; ring,
          Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      refine round_of_abs_lt_one ?_
      rw [hsin, abs_lt]
      have hc : ((((n : ℤ) - 1) - ((n : ℤ) + 1) / 4 : ℤ) : ℝ)
          = ((n : ℝ) - 1) - ((((n : ℤ) + 1) / 4 : ℤ) : ℝ) := by
        push_cast
        ring
      rw [hc]
      constructor <;> linarith
  · intro z hz0 hzN
    exact three_sym_certifies hT0 hTN hs z hz0 hzN

/-- **`prop:dthree`, value form**: `RoundingConjectureValue n 3` for every
`n ≥ 4`. -/
theorem three_conjecture {n : ℕ} (hn : 4 ≤ n) : RoundingConjectureValue n 3 :=
  full_imp_value (three_conjecture_full hn)

/-! ## The small-degree capstone -/

/-- **`conj:rounding` in full for every degree `d ≤ 6`**: for `1 ≤ d ≤ 6`
and every `n > d`, some floor/ceil rounding of the Chebyshev targets
certifies, `g_P = 2/(1+B_P)·D_P − 1` is the unique best degree-`d`
approximation of `OR_n`, and `α_d(OR_n) = 2/(1+B_P)` exactly — with no
size restriction beyond nondegeneracy. -/
theorem small_degrees_full {n d : ℕ} (hd1 : 1 ≤ d) (hd6 : d ≤ 6) (hdn : d < n) :
    CertifiedOptimalRounding n d := by
  interval_cases d
  · exact one_conjecture_full (by omega)
  · exact two_conjecture_full (by omega)
  · exact three_conjecture_full (by omega)
  · exact four_conjecture_full (by omega)
  · exact five_conjecture_full (by omega)
  · exact six_conjecture_full (by omega)

/-! ## Closed forms (`cor:closedforms`, `d = 3`)

Since the optimal nodes are known exactly, `α₃(OR_n)` collapses to closed
forms, by congruence class of `n` mod `4`:
`(n−1)³/(n(n+3)²)` for `n ≡ 1`, `(n−1)(n−3)/(n(n+5))` for `n ≡ 3`, and
`(n−1)(n−2)/((n+2)(n+4))` for even `n` (the two even classes coinciding).
The route mirrors the `d = 2` closed forms: `B_P = D_P(n)` evaluated on the
explicit cubic, with the division algebra kept multiplied-out
(`B_P·N·A(N−A) = D`-numerator) so that each class closes by a polynomial
identity. -/

/-- The `d = 3` nodes on `ℕ`: the symmetric nearest rounding
`{0, (n+1)/4, n−1−(n+1)/4, n−1}`. -/
def threeT (n : ℕ) : ℕ → ℕ := fun i =>
  if i = 0 then 0 else if i = 1 then (n + 1) / 4
  else if i = 2 then (n - 1) - (n + 1) / 4 else n - 1

@[simp] lemma threeT_zero (n : ℕ) : threeT n 0 = 0 := rfl
@[simp] lemma threeT_one (n : ℕ) : threeT n 1 = (n + 1) / 4 := rfl
@[simp] lemma threeT_two (n : ℕ) : threeT n 2 = (n - 1) - (n + 1) / 4 := rfl
@[simp] lemma threeT_three (n : ℕ) : threeT n 3 = n - 1 := rfl

/-- The two halves of the `d = 3` optimum at the symmetric nearest rounding,
together with `B_P` in multiplied-out closed form (shared by the congruence
classes of `cor:closedforms`). -/
lemma three_value_core {n : ℕ} (hn : 4 ≤ n) :
    ((∀ q : ℝ[X], q.natDegree ≤ 3 →
        ∃ z ∈ Finset.range (n + 1),
          2 / (1 + BP n (nodesP 3 (threeT n))) ≤ |ORu n z - q.eval (z : ℝ)|) ∧
      (∃ q : ℝ[X], q.natDegree ≤ 3 ∧
        ∀ z ∈ Finset.range (n + 1),
          |ORu n z - q.eval (z : ℝ)| ≤ 2 / (1 + BP n (nodesP 3 (threeT n))))) ∧
    BP n (nodesP 3 (threeT n))
        * (((n : ℝ) - 1) * ((((n : ℝ) - 1) - 2 * (((n + 1) / 4 : ℕ) : ℝ))
            * (2 * (((n + 1) / 4 : ℕ) : ℝ))))
      = (2 * (n : ℝ) - ((n : ℝ) - 1)) * ((2 * (n : ℝ) - ((n : ℝ) - 1)) ^ 2
          - (((n : ℝ) - 1) ^ 2 - (((n : ℝ) - 1) - 2 * (((n + 1) / 4 : ℕ) : ℝ))
              * (2 * (((n + 1) / 4 : ℕ) : ℝ)))) := by
  have hn4 : (4 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hT0 : 0 < ((n : ℤ) + 1) / 4 := by omega
  have hTN : 2 * (((n : ℤ) + 1) / 4) < (n : ℤ) - 1 := by omega
  have hs : (4 * (((n : ℤ) + 1) / 4) - ((n : ℤ) - 1)) ^ 2 ≤ 4 := by
    have h4 : 4 * (((n : ℤ) + 1) / 4) - ((n : ℤ) - 1) = -1 ∨
        4 * (((n : ℤ) + 1) / 4) - ((n : ℤ) - 1) = 0 ∨
        4 * (((n : ℤ) + 1) / 4) - ((n : ℤ) - 1) = 1 ∨
        4 * (((n : ℤ) + 1) / 4) - ((n : ℤ) - 1) = 2 := by omega
    rcases h4 with h | h | h | h <;> rw [h] <;> norm_num
  have hq_eq : (((n + 1) / 4 : ℕ) : ℝ) = ((((n : ℤ) + 1) / 4 : ℤ) : ℝ) := by norm_cast
  have hadj : ∀ k, k < 3 → threeT n k < threeT n (k + 1) := by
    intro k hk
    interval_cases k
    · show 0 < (n + 1) / 4
      omega
    · show (n + 1) / 4 < (n - 1) - (n + 1) / 4
      omega
    · show (n - 1) - (n + 1) / 4 < n - 1
      omega
  have htn : ∀ k, k ≤ 3 → threeT n k < n := by
    intro k hk
    interval_cases k
    · show 0 < n
      omega
    · show (n + 1) / 4 < n
      omega
    · show (n - 1) - (n + 1) / 4 < n
      omega
    · show n - 1 < n
      omega
  -- transport the `ℤ` certificate to the `ℕ` nodes
  have hcongr : DP 3 (fun i => ((threeT n i : ℕ) : ℝ))
      = DP 3 (fun i => ((threeNodes ((n : ℤ) - 1) (((n : ℤ) + 1) / 4) i : ℤ) : ℝ)) := by
    refine DP_congr fun i hi => ?_
    have hi3 : i ≤ 3 := by have := Finset.mem_range.mp hi; omega
    interval_cases i
    · show ((0 : ℕ) : ℝ) = ((0 : ℤ) : ℝ)
      norm_num
    · show (((n + 1) / 4 : ℕ) : ℝ) = ((((n : ℤ) + 1) / 4 : ℤ) : ℝ)
      exact hq_eq
    · show (((n - 1) - (n + 1) / 4 : ℕ) : ℝ) = ((((n : ℤ) - 1) - ((n : ℤ) + 1) / 4 : ℤ) : ℝ)
      have hv : ((n - 1) - (n + 1) / 4) + ((n + 1) / 4 + 1) = n := by omega
      have hvR := congrArg (fun x : ℕ => (x : ℝ)) hv
      push_cast at hvR
      push_cast
      linarith [hvR, hq_eq]
    · show ((n - 1 : ℕ) : ℝ) = (((n : ℤ) - 1 : ℤ) : ℝ)
      have h : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      exact_mod_cast h
  have hosc : ∀ z : ℕ, z < n →
      |(DP 3 (fun i => ((threeT n i : ℕ) : ℝ))).eval ((z : ℕ) : ℝ)| ≤ 1 := by
    intro z hz
    rw [hcongr]
    have h1 : (0 : ℤ) ≤ (z : ℤ) := Int.natCast_nonneg z
    have h2 : (z : ℤ) ≤ (n : ℤ) - 1 := by omega
    simpa using three_sym_certifies hT0 hTN hs (z : ℤ) h1 h2
  -- identify the interpolant with the explicit cubic
  have hT0R : (0 : ℝ) < (((n + 1) / 4 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < (n + 1) / 4 by omega)
  have hTNR : 2 * (((n + 1) / 4 : ℕ) : ℝ) < (n : ℝ) - 1 := by
    have h : 2 * ((n + 1) / 4) + 1 < n := by omega
    have hR : 2 * (((n + 1) / 4 : ℕ) : ℝ) + 1 < (n : ℝ) := by exact_mod_cast h
    linarith
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hprod : (0 : ℝ) < ((n : ℝ) - 1)
      * ((((n : ℝ) - 1) - 2 * (((n + 1) / 4 : ℕ) : ℝ))
        * (2 * (((n + 1) / 4 : ℕ) : ℝ))) :=
    mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have hκ : 1 / (((n : ℝ) - 1) * ((((n : ℝ) - 1) - 2 * (((n + 1) / 4 : ℕ) : ℝ))
        * (2 * (((n + 1) / 4 : ℕ) : ℝ))))
      * (((n : ℝ) - 1) * ((((n : ℝ) - 1) - 2 * (((n + 1) / 4 : ℕ) : ℝ))
        * (2 * (((n + 1) / 4 : ℕ) : ℝ)))) = 1 := div_mul_cancel₀ _ hprod.ne'
  have hDP : DP 3 (fun i => ((threeT n i : ℕ) : ℝ))
      = Dthree ((n : ℝ) - 1) (((n + 1) / 4 : ℕ) : ℝ)
          (1 / (((n : ℝ) - 1) * ((((n : ℝ) - 1) - 2 * (((n + 1) / 4 : ℕ) : ℝ))
            * (2 * (((n + 1) / 4 : ℕ) : ℝ))))) :=
    DP_three_eq (by simp) (by simp)
      (by
        show (((n - 1) - (n + 1) / 4 : ℕ) : ℝ) = ((n : ℝ) - 1) - (((n + 1) / 4 : ℕ) : ℝ)
        have hv : ((n - 1) - (n + 1) / 4) + ((n + 1) / 4 + 1) = n := by omega
        have hvR := congrArg (fun x : ℕ => (x : ℝ)) hv
        push_cast at hvR
        linarith [hvR])
      (by
        show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one])
      hT0R hTNR hκ
  refine ⟨value_halves_of_certified hadj htn hosc, ?_⟩
  have hBP := BP_eq_DP_eval hadj htn
  rw [hDP, Dthree_eval] at hBP
  rw [hBP, one_div, inv_mul_eq_div, div_mul_cancel₀ _ hprod.ne']

/-- **`cor:closedforms`, `d = 3`, `n ≡ 1 (mod 4)`**:
`α₃(OR_n) = (n−1)³/(n(n+3)²)`. -/
theorem three_closed_form_one {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 1) :
    (∀ q : ℝ[X], q.natDegree ≤ 3 →
        ∃ z ∈ Finset.range (n + 1),
          ((n : ℝ) - 1) ^ 3 / ((n : ℝ) * ((n : ℝ) + 3) ^ 2)
            ≤ |ORu n z - q.eval (z : ℝ)|) ∧
    (∃ q : ℝ[X], q.natDegree ≤ 3 ∧
        ∀ z ∈ Finset.range (n + 1),
          |ORu n z - q.eval (z : ℝ)|
            ≤ ((n : ℝ) - 1) ^ 3 / ((n : ℝ) * ((n : ℝ) + 3) ^ 2)) := by
  obtain ⟨⟨hlow, hup⟩, hBP⟩ := three_value_core hn
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 1 := ⟨n / 4, by omega⟩
  rw [show (4 * m + 1 + 1) / 4 = m from by omega] at hBP
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hb1 : (0 : ℝ) < 1 + BP (4 * m + 1) (nodesP 3 (threeT (4 * m + 1))) := by
    have := BP_nonneg (4 * m + 1) (nodesP 3 (threeT (4 * m + 1)))
    linarith
  have h1 : (0 : ℝ) < ((4 * m + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
  have h2 : (0 : ℝ) < ((4 * m + 1 : ℕ) : ℝ) - 1 - 2 * (m : ℝ) := by push_cast; linarith
  have h3 : (0 : ℝ) < 2 * (m : ℝ) := by linarith
  have hP := mul_pos h1 (mul_pos h2 h3)
  have h1B : (1 + BP (4 * m + 1) (nodesP 3 (threeT (4 * m + 1))))
        * ((((4 * m + 1 : ℕ) : ℝ) - 1) * ((((4 * m + 1 : ℕ) : ℝ) - 1 - 2 * (m : ℝ))
          * (2 * (m : ℝ))))
      = (((4 * m + 1 : ℕ) : ℝ) - 1) * ((((4 * m + 1 : ℕ) : ℝ) - 1 - 2 * (m : ℝ))
          * (2 * (m : ℝ)))
        + (2 * ((4 * m + 1 : ℕ) : ℝ) - (((4 * m + 1 : ℕ) : ℝ) - 1))
          * ((2 * ((4 * m + 1 : ℕ) : ℝ) - (((4 * m + 1 : ℕ) : ℝ) - 1)) ^ 2
            - ((((4 * m + 1 : ℕ) : ℝ) - 1) ^ 2
              - (((4 * m + 1 : ℕ) : ℝ) - 1 - 2 * (m : ℝ)) * (2 * (m : ℝ)))) := by
    linarith [hBP]
  have hq : (0 : ℝ) < ((4 * m + 1 : ℕ) : ℝ) * (((4 * m + 1 : ℕ) : ℝ) + 3) ^ 2 := by
    have hnp : (0 : ℝ) < ((4 * m + 1 : ℕ) : ℝ) := by linarith
    exact mul_pos hnp (pow_pos (by linarith) 2)
  have hvalue : 2 / (1 + BP (4 * m + 1) (nodesP 3 (threeT (4 * m + 1))))
      = (((4 * m + 1 : ℕ) : ℝ) - 1) ^ 3
        / (((4 * m + 1 : ℕ) : ℝ) * (((4 * m + 1 : ℕ) : ℝ) + 3) ^ 2) := by
    rw [div_eq_div_iff hb1.ne' hq.ne']
    refine mul_right_cancel₀ hP.ne' ?_
    calc 2 * (((4 * m + 1 : ℕ) : ℝ) * (((4 * m + 1 : ℕ) : ℝ) + 3) ^ 2)
          * ((((4 * m + 1 : ℕ) : ℝ) - 1) * ((((4 * m + 1 : ℕ) : ℝ) - 1 - 2 * (m : ℝ))
            * (2 * (m : ℝ))))
        = (((4 * m + 1 : ℕ) : ℝ) - 1) ^ 3
          * ((((4 * m + 1 : ℕ) : ℝ) - 1) * ((((4 * m + 1 : ℕ) : ℝ) - 1 - 2 * (m : ℝ))
              * (2 * (m : ℝ)))
            + (2 * ((4 * m + 1 : ℕ) : ℝ) - (((4 * m + 1 : ℕ) : ℝ) - 1))
              * ((2 * ((4 * m + 1 : ℕ) : ℝ) - (((4 * m + 1 : ℕ) : ℝ) - 1)) ^ 2
                - ((((4 * m + 1 : ℕ) : ℝ) - 1) ^ 2
                  - (((4 * m + 1 : ℕ) : ℝ) - 1 - 2 * (m : ℝ)) * (2 * (m : ℝ))))) := by
          push_cast
          ring
      _ = (((4 * m + 1 : ℕ) : ℝ) - 1) ^ 3
          * ((1 + BP (4 * m + 1) (nodesP 3 (threeT (4 * m + 1))))
            * ((((4 * m + 1 : ℕ) : ℝ) - 1) * ((((4 * m + 1 : ℕ) : ℝ) - 1 - 2 * (m : ℝ))
              * (2 * (m : ℝ))))) := by rw [h1B]
      _ = (((4 * m + 1 : ℕ) : ℝ) - 1) ^ 3
            * (1 + BP (4 * m + 1) (nodesP 3 (threeT (4 * m + 1))))
          * ((((4 * m + 1 : ℕ) : ℝ) - 1) * ((((4 * m + 1 : ℕ) : ℝ) - 1 - 2 * (m : ℝ))
            * (2 * (m : ℝ)))) := by ring
  rw [hvalue] at hlow hup
  exact ⟨hlow, hup⟩

/-- **`cor:closedforms`, `d = 3`, `n ≡ 3 (mod 4)`**:
`α₃(OR_n) = (n−1)(n−3)/(n(n+5))`. -/
theorem three_closed_form_three {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 3) :
    (∀ q : ℝ[X], q.natDegree ≤ 3 →
        ∃ z ∈ Finset.range (n + 1),
          ((n : ℝ) - 1) * ((n : ℝ) - 3) / ((n : ℝ) * ((n : ℝ) + 5))
            ≤ |ORu n z - q.eval (z : ℝ)|) ∧
    (∃ q : ℝ[X], q.natDegree ≤ 3 ∧
        ∀ z ∈ Finset.range (n + 1),
          |ORu n z - q.eval (z : ℝ)|
            ≤ ((n : ℝ) - 1) * ((n : ℝ) - 3) / ((n : ℝ) * ((n : ℝ) + 5))) := by
  obtain ⟨⟨hlow, hup⟩, hBP⟩ := three_value_core hn
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 3 := ⟨n / 4, by omega⟩
  rw [show (4 * m + 3 + 1) / 4 = m + 1 from by omega] at hBP
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hb1 : (0 : ℝ) < 1 + BP (4 * m + 3) (nodesP 3 (threeT (4 * m + 3))) := by
    have := BP_nonneg (4 * m + 3) (nodesP 3 (threeT (4 * m + 3)))
    linarith
  have h1 : (0 : ℝ) < ((4 * m + 3 : ℕ) : ℝ) - 1 := by push_cast; linarith
  have h2 : (0 : ℝ) < ((4 * m + 3 : ℕ) : ℝ) - 1 - 2 * ((m + 1 : ℕ) : ℝ) := by
    push_cast; linarith
  have h3 : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hP := mul_pos h1 (mul_pos h2 h3)
  have h1B : (1 + BP (4 * m + 3) (nodesP 3 (threeT (4 * m + 3))))
        * ((((4 * m + 3 : ℕ) : ℝ) - 1)
          * ((((4 * m + 3 : ℕ) : ℝ) - 1 - 2 * ((m + 1 : ℕ) : ℝ)) * (2 * ((m + 1 : ℕ) : ℝ))))
      = (((4 * m + 3 : ℕ) : ℝ) - 1)
          * ((((4 * m + 3 : ℕ) : ℝ) - 1 - 2 * ((m + 1 : ℕ) : ℝ)) * (2 * ((m + 1 : ℕ) : ℝ)))
        + (2 * ((4 * m + 3 : ℕ) : ℝ) - (((4 * m + 3 : ℕ) : ℝ) - 1))
          * ((2 * ((4 * m + 3 : ℕ) : ℝ) - (((4 * m + 3 : ℕ) : ℝ) - 1)) ^ 2
            - ((((4 * m + 3 : ℕ) : ℝ) - 1) ^ 2
              - (((4 * m + 3 : ℕ) : ℝ) - 1 - 2 * ((m + 1 : ℕ) : ℝ))
                * (2 * ((m + 1 : ℕ) : ℝ)))) := by
    linarith [hBP]
  have hq : (0 : ℝ) < ((4 * m + 3 : ℕ) : ℝ) * (((4 * m + 3 : ℕ) : ℝ) + 5) := by
    have hnp : (0 : ℝ) < ((4 * m + 3 : ℕ) : ℝ) := by linarith
    exact mul_pos hnp (by linarith)
  have hvalue : 2 / (1 + BP (4 * m + 3) (nodesP 3 (threeT (4 * m + 3))))
      = (((4 * m + 3 : ℕ) : ℝ) - 1) * (((4 * m + 3 : ℕ) : ℝ) - 3)
        / (((4 * m + 3 : ℕ) : ℝ) * (((4 * m + 3 : ℕ) : ℝ) + 5)) := by
    rw [div_eq_div_iff hb1.ne' hq.ne']
    refine mul_right_cancel₀ hP.ne' ?_
    calc 2 * (((4 * m + 3 : ℕ) : ℝ) * (((4 * m + 3 : ℕ) : ℝ) + 5))
          * ((((4 * m + 3 : ℕ) : ℝ) - 1)
            * ((((4 * m + 3 : ℕ) : ℝ) - 1 - 2 * ((m + 1 : ℕ) : ℝ))
              * (2 * ((m + 1 : ℕ) : ℝ))))
        = (((4 * m + 3 : ℕ) : ℝ) - 1) * (((4 * m + 3 : ℕ) : ℝ) - 3)
          * ((((4 * m + 3 : ℕ) : ℝ) - 1)
              * ((((4 * m + 3 : ℕ) : ℝ) - 1 - 2 * ((m + 1 : ℕ) : ℝ))
                * (2 * ((m + 1 : ℕ) : ℝ)))
            + (2 * ((4 * m + 3 : ℕ) : ℝ) - (((4 * m + 3 : ℕ) : ℝ) - 1))
              * ((2 * ((4 * m + 3 : ℕ) : ℝ) - (((4 * m + 3 : ℕ) : ℝ) - 1)) ^ 2
                - ((((4 * m + 3 : ℕ) : ℝ) - 1) ^ 2
                  - (((4 * m + 3 : ℕ) : ℝ) - 1 - 2 * ((m + 1 : ℕ) : ℝ))
                    * (2 * ((m + 1 : ℕ) : ℝ))))) := by
          push_cast
          ring
      _ = (((4 * m + 3 : ℕ) : ℝ) - 1) * (((4 * m + 3 : ℕ) : ℝ) - 3)
          * ((1 + BP (4 * m + 3) (nodesP 3 (threeT (4 * m + 3))))
            * ((((4 * m + 3 : ℕ) : ℝ) - 1)
              * ((((4 * m + 3 : ℕ) : ℝ) - 1 - 2 * ((m + 1 : ℕ) : ℝ))
                * (2 * ((m + 1 : ℕ) : ℝ))))) := by rw [h1B]
      _ = (((4 * m + 3 : ℕ) : ℝ) - 1) * (((4 * m + 3 : ℕ) : ℝ) - 3)
            * (1 + BP (4 * m + 3) (nodesP 3 (threeT (4 * m + 3))))
          * ((((4 * m + 3 : ℕ) : ℝ) - 1)
            * ((((4 * m + 3 : ℕ) : ℝ) - 1 - 2 * ((m + 1 : ℕ) : ℝ))
              * (2 * ((m + 1 : ℕ) : ℝ)))) := by ring
  rw [hvalue] at hlow hup
  exact ⟨hlow, hup⟩

/-- **`cor:closedforms`, `d = 3`, even `n`**:
`α₃(OR_n) = (n−1)(n−2)/((n+2)(n+4))` — the two even congruence classes
coincide. -/
theorem three_closed_form_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (∀ q : ℝ[X], q.natDegree ≤ 3 →
        ∃ z ∈ Finset.range (n + 1),
          ((n : ℝ) - 1) * ((n : ℝ) - 2) / (((n : ℝ) + 2) * ((n : ℝ) + 4))
            ≤ |ORu n z - q.eval (z : ℝ)|) ∧
    (∃ q : ℝ[X], q.natDegree ≤ 3 ∧
        ∀ z ∈ Finset.range (n + 1),
          |ORu n z - q.eval (z : ℝ)|
            ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) / (((n : ℝ) + 2) * ((n : ℝ) + 4))) := by
  obtain ⟨⟨hlow, hup⟩, hBP⟩ := three_value_core hn
  obtain ⟨r, hr⟩ := heven
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 2) with hmod | hmod
  · -- `n = 4m`
    obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
    rw [show (4 * m + 1) / 4 = m from by omega] at hBP
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hb1 : (0 : ℝ) < 1 + BP (4 * m) (nodesP 3 (threeT (4 * m))) := by
      have := BP_nonneg (4 * m) (nodesP 3 (threeT (4 * m)))
      linarith
    have h1 : (0 : ℝ) < ((4 * m : ℕ) : ℝ) - 1 := by push_cast; linarith
    have h2 : (0 : ℝ) < ((4 * m : ℕ) : ℝ) - 1 - 2 * (m : ℝ) := by push_cast; linarith
    have h3 : (0 : ℝ) < 2 * (m : ℝ) := by linarith
    have hP := mul_pos h1 (mul_pos h2 h3)
    have h1B : (1 + BP (4 * m) (nodesP 3 (threeT (4 * m))))
          * ((((4 * m : ℕ) : ℝ) - 1) * ((((4 * m : ℕ) : ℝ) - 1 - 2 * (m : ℝ))
            * (2 * (m : ℝ))))
        = (((4 * m : ℕ) : ℝ) - 1) * ((((4 * m : ℕ) : ℝ) - 1 - 2 * (m : ℝ))
            * (2 * (m : ℝ)))
          + (2 * ((4 * m : ℕ) : ℝ) - (((4 * m : ℕ) : ℝ) - 1))
            * ((2 * ((4 * m : ℕ) : ℝ) - (((4 * m : ℕ) : ℝ) - 1)) ^ 2
              - ((((4 * m : ℕ) : ℝ) - 1) ^ 2
                - (((4 * m : ℕ) : ℝ) - 1 - 2 * (m : ℝ)) * (2 * (m : ℝ)))) := by
      linarith [hBP]
    have hq : (0 : ℝ) < (((4 * m : ℕ) : ℝ) + 2) * (((4 * m : ℕ) : ℝ) + 4) := by
      have hnp : (0 : ℝ) < ((4 * m : ℕ) : ℝ) := by linarith
      exact mul_pos (by linarith) (by linarith)
    have hvalue : 2 / (1 + BP (4 * m) (nodesP 3 (threeT (4 * m))))
        = (((4 * m : ℕ) : ℝ) - 1) * (((4 * m : ℕ) : ℝ) - 2)
          / ((((4 * m : ℕ) : ℝ) + 2) * (((4 * m : ℕ) : ℝ) + 4)) := by
      rw [div_eq_div_iff hb1.ne' hq.ne']
      refine mul_right_cancel₀ hP.ne' ?_
      calc 2 * ((((4 * m : ℕ) : ℝ) + 2) * (((4 * m : ℕ) : ℝ) + 4))
            * ((((4 * m : ℕ) : ℝ) - 1) * ((((4 * m : ℕ) : ℝ) - 1 - 2 * (m : ℝ))
              * (2 * (m : ℝ))))
          = (((4 * m : ℕ) : ℝ) - 1) * (((4 * m : ℕ) : ℝ) - 2)
            * ((((4 * m : ℕ) : ℝ) - 1) * ((((4 * m : ℕ) : ℝ) - 1 - 2 * (m : ℝ))
                * (2 * (m : ℝ)))
              + (2 * ((4 * m : ℕ) : ℝ) - (((4 * m : ℕ) : ℝ) - 1))
                * ((2 * ((4 * m : ℕ) : ℝ) - (((4 * m : ℕ) : ℝ) - 1)) ^ 2
                  - ((((4 * m : ℕ) : ℝ) - 1) ^ 2
                    - (((4 * m : ℕ) : ℝ) - 1 - 2 * (m : ℝ)) * (2 * (m : ℝ))))) := by
            push_cast
            ring
        _ = (((4 * m : ℕ) : ℝ) - 1) * (((4 * m : ℕ) : ℝ) - 2)
            * ((1 + BP (4 * m) (nodesP 3 (threeT (4 * m))))
              * ((((4 * m : ℕ) : ℝ) - 1) * ((((4 * m : ℕ) : ℝ) - 1 - 2 * (m : ℝ))
                * (2 * (m : ℝ))))) := by rw [h1B]
        _ = (((4 * m : ℕ) : ℝ) - 1) * (((4 * m : ℕ) : ℝ) - 2)
              * (1 + BP (4 * m) (nodesP 3 (threeT (4 * m))))
            * ((((4 * m : ℕ) : ℝ) - 1) * ((((4 * m : ℕ) : ℝ) - 1 - 2 * (m : ℝ))
              * (2 * (m : ℝ)))) := by ring
    rw [hvalue] at hlow hup
    exact ⟨hlow, hup⟩
  · -- `n = 4m + 2`
    obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 2 := ⟨n / 4, by omega⟩
    rw [show (4 * m + 2 + 1) / 4 = m from by omega] at hBP
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hb1 : (0 : ℝ) < 1 + BP (4 * m + 2) (nodesP 3 (threeT (4 * m + 2))) := by
      have := BP_nonneg (4 * m + 2) (nodesP 3 (threeT (4 * m + 2)))
      linarith
    have h1 : (0 : ℝ) < ((4 * m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
    have h2 : (0 : ℝ) < ((4 * m + 2 : ℕ) : ℝ) - 1 - 2 * (m : ℝ) := by push_cast; linarith
    have h3 : (0 : ℝ) < 2 * (m : ℝ) := by linarith
    have hP := mul_pos h1 (mul_pos h2 h3)
    have h1B : (1 + BP (4 * m + 2) (nodesP 3 (threeT (4 * m + 2))))
          * ((((4 * m + 2 : ℕ) : ℝ) - 1) * ((((4 * m + 2 : ℕ) : ℝ) - 1 - 2 * (m : ℝ))
            * (2 * (m : ℝ))))
        = (((4 * m + 2 : ℕ) : ℝ) - 1) * ((((4 * m + 2 : ℕ) : ℝ) - 1 - 2 * (m : ℝ))
            * (2 * (m : ℝ)))
          + (2 * ((4 * m + 2 : ℕ) : ℝ) - (((4 * m + 2 : ℕ) : ℝ) - 1))
            * ((2 * ((4 * m + 2 : ℕ) : ℝ) - (((4 * m + 2 : ℕ) : ℝ) - 1)) ^ 2
              - ((((4 * m + 2 : ℕ) : ℝ) - 1) ^ 2
                - (((4 * m + 2 : ℕ) : ℝ) - 1 - 2 * (m : ℝ)) * (2 * (m : ℝ)))) := by
      linarith [hBP]
    have hq : (0 : ℝ) < (((4 * m + 2 : ℕ) : ℝ) + 2) * (((4 * m + 2 : ℕ) : ℝ) + 4) := by
      have hnp : (0 : ℝ) < ((4 * m + 2 : ℕ) : ℝ) := by linarith
      exact mul_pos (by linarith) (by linarith)
    have hvalue : 2 / (1 + BP (4 * m + 2) (nodesP 3 (threeT (4 * m + 2))))
        = (((4 * m + 2 : ℕ) : ℝ) - 1) * (((4 * m + 2 : ℕ) : ℝ) - 2)
          / ((((4 * m + 2 : ℕ) : ℝ) + 2) * (((4 * m + 2 : ℕ) : ℝ) + 4)) := by
      rw [div_eq_div_iff hb1.ne' hq.ne']
      refine mul_right_cancel₀ hP.ne' ?_
      calc 2 * ((((4 * m + 2 : ℕ) : ℝ) + 2) * (((4 * m + 2 : ℕ) : ℝ) + 4))
            * ((((4 * m + 2 : ℕ) : ℝ) - 1) * ((((4 * m + 2 : ℕ) : ℝ) - 1 - 2 * (m : ℝ))
              * (2 * (m : ℝ))))
          = (((4 * m + 2 : ℕ) : ℝ) - 1) * (((4 * m + 2 : ℕ) : ℝ) - 2)
            * ((((4 * m + 2 : ℕ) : ℝ) - 1) * ((((4 * m + 2 : ℕ) : ℝ) - 1 - 2 * (m : ℝ))
                * (2 * (m : ℝ)))
              + (2 * ((4 * m + 2 : ℕ) : ℝ) - (((4 * m + 2 : ℕ) : ℝ) - 1))
                * ((2 * ((4 * m + 2 : ℕ) : ℝ) - (((4 * m + 2 : ℕ) : ℝ) - 1)) ^ 2
                  - ((((4 * m + 2 : ℕ) : ℝ) - 1) ^ 2
                    - (((4 * m + 2 : ℕ) : ℝ) - 1 - 2 * (m : ℝ)) * (2 * (m : ℝ))))) := by
            push_cast
            ring
        _ = (((4 * m + 2 : ℕ) : ℝ) - 1) * (((4 * m + 2 : ℕ) : ℝ) - 2)
            * ((1 + BP (4 * m + 2) (nodesP 3 (threeT (4 * m + 2))))
              * ((((4 * m + 2 : ℕ) : ℝ) - 1) * ((((4 * m + 2 : ℕ) : ℝ) - 1 - 2 * (m : ℝ))
                * (2 * (m : ℝ))))) := by rw [h1B]
        _ = (((4 * m + 2 : ℕ) : ℝ) - 1) * (((4 * m + 2 : ℕ) : ℝ) - 2)
              * (1 + BP (4 * m + 2) (nodesP 3 (threeT (4 * m + 2))))
            * ((((4 * m + 2 : ℕ) : ℝ) - 1) * ((((4 * m + 2 : ℕ) : ℝ) - 1 - 2 * (m : ℝ))
              * (2 * (m : ℝ)))) := by ring
    rw [hvalue] at hlow hup
    exact ⟨hlow, hup⟩

end ApproxDegOr
