import ApproxDegOr.Rounding.Conjecture

set_option linter.style.header false

/-!
# Degree five: the trapping criterion (`lem:dfive` of [Lee])

At `d = 5` the symmetric ansatz still tames the algebra.  With `N = n−1` and
the doubled centred variable `u = 2z − N`, a symmetric rounding has nodes

  `u = −N, −A₁, −A₂, A₂, A₁, N`,   `A₁ = N − 2t₁`, `A₂ = N − 2t₂`,

and the interpolant `D₅` is *odd* in `u` (the data is antisymmetric).  Oddness
determines the free quadratic factor exactly: writing

  `C(u) = (u+A₁)(u−A₂)(u−N) = u³ + b₂u² + b₁u + b₀`,
  `Q̃(u) = b₂u² − b₂²u + Ẽ`,     `Ẽ = b₁b₂ − b₀`,

the quartic and quadratic coefficients of `K := C·Q̃` vanish identically, so
`K(u) + K(−u) = 2b₀Ẽ` (`Kfive_add_neg`) and

  `D₅ = 1 − K(u)/(b₀Ẽ)`

is the oscillating interpolant (`Dfive`).  This is `lem:dfive`(i) with the
denominators cleared: `Q̃ = b₂·(ζ² − pζ + e)` of the paper.

**The criterion, without roots.**  The paper states `lem:dfive`(ii) as
`|ρ₋ + a₁| ≤ 1` and `|ρ₊ − a₂| ≤ 1` — the two roots of the quadratic factor
must be trapped within one grid step of their neighbouring nodes.  Since `Q̃`
is a *concave* parabola (`b₂ < 0`), trapping is equivalent to four sign
conditions on `Q̃` at the four trapping window endpoints (`hin₁`, `hin₂`,
`hout₁`, `hout₂` below), and in that form the criterion is a quadruple of
*integer polynomial inequalities* — no roots, no discriminant, no `√5`.

**The certificate.**  Grouping `K = [(u+A₁)(u−A₂)Q̃]·(u−N)`, the trailing
factor is `≤ 0` on the grid and the bracket is `≤ 0` by three elementary
parabola facts: `Q̃ ≥ 0` between the inner endpoints (concavity), and `Q̃ ≤ 0`
beyond either outer endpoint (monotonicity off the vertex).  The grid parity
— `u ≡ A₁ ≡ A₂ ≡ N (mod 2)`, so `u + A₁` and `u − A₂` are *even* — is what
rules out the intermediate cases.  Hence `K ≥ 0`, i.e. `D₅ ≤ 1`, on the grid,
and `D₅ ≥ −1` follows by oddness at the reflected point.  Unlike the pairing
criterion this needs **no gap hypothesis**, so it covers small `n` too.

Main results:
* `five_certifies` — the criterion implies `|D_P(z)| ≤ 1` on `[0, N]`;
* `five_value` — hence `α₅(OR_n) = 2/(1 + B_P)` for that node set.
-/

namespace ApproxDegOr

open Real Finset Polynomial

variable {R : Type*} [CommRing R]

/-! ## The interpolant -/

/-- `Ẽ = b₁b₂ − b₀`, the cleared constant of the quadratic factor. -/
def Etil (N A1 A2 : R) : R :=
  (-(A1 * A2) - N * (A1 - A2)) * (A1 - A2 - N) - A1 * A2 * N

/-- `Q̃(u) = b₂u² − b₂²u + Ẽ`, the quadratic factor with its denominator
cleared (`b₂ = A₁ − A₂ − N < 0`, so `Q̃` is concave and its sign is opposite to
the paper's `ζ² − pζ + e`). -/
def Qtil (N A1 A2 u : R) : R :=
  (A1 - A2 - N) * u ^ 2 - (A1 - A2 - N) ^ 2 * u + Etil N A1 A2

/-- `K(u) = (u+A₁)(u−A₂)(u−N)·Q̃(u)`, so that `D₅ = 1 − K/(b₀Ẽ)`. -/
def Kfive (N A1 A2 u : R) : R := (u + A1) * (u - A2) * (u - N) * Qtil N A1 A2 u

/-- **Oddness.**  The quartic and quadratic coefficients of `K` vanish
identically, so `K(u) + K(−u)` is the constant `2b₀Ẽ`.  This is what makes
`D₅` odd about the centre, and it is the whole content of the coefficient
comparison in `lem:dfive`(i). -/
lemma Kfive_add_neg (N A1 A2 u : R) :
    Kfive N A1 A2 u + Kfive N A1 A2 (-u) = 2 * (A1 * A2 * N) * Etil N A1 A2 := by
  simp only [Kfive, Qtil, Etil]
  ring

/-- The centred quintic `D₅(z) = 1 − κ·K(2z − N)`. -/
noncomputable def Dfive (N A1 A2 κ : ℝ) : ℝ[X] :=
  1 - C κ * ((2 * X - C N + C A1) * (2 * X - C N - C A2) * (2 * X - C N - C N) *
    (C (A1 - A2 - N) * (2 * X - C N) ^ 2 - C ((A1 - A2 - N) ^ 2) * (2 * X - C N)
      + C (Etil N A1 A2)))

lemma Dfive_eval (N A1 A2 κ z : ℝ) :
    (Dfive N A1 A2 κ).eval z = 1 - κ * Kfive N A1 A2 (2 * z - N) := by
  simp only [Dfive, Kfive, Qtil, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    eval_one, eval_ofNat]
  try ring

lemma Dfive_natDegree_le (N A1 A2 κ : ℝ) : (Dfive N A1 A2 κ).natDegree ≤ 5 := by
  unfold Dfive
  compute_degree

/-! ## The parabola facts -/

/-- **Concavity.**  A concave quadratic that is nonnegative at both endpoints
is nonnegative in between: `(R−L)Q̃(u) − (R−u)Q̃(L) − (u−L)Q̃(R) =
−b₂(R−L)(u−L)(R−u) ≥ 0`. -/
lemma Qtil_nonneg_of_mem {N A1 A2 L Rt u : ℤ} (hb2 : A1 - A2 - N < 0)
    (hL : L ≤ u) (hR : u ≤ Rt) (hQL : 0 ≤ Qtil N A1 A2 L) (hQR : 0 ≤ Qtil N A1 A2 Rt) :
    0 ≤ Qtil N A1 A2 u := by
  rcases eq_or_lt_of_le (le_trans hL hR) with hLR | hLR
  · rw [show u = L from by omega]
    exact hQL
  · have key : (Rt - L) * Qtil N A1 A2 u
        = (Rt - u) * Qtil N A1 A2 L + (u - L) * Qtil N A1 A2 Rt
          - (A1 - A2 - N) * ((Rt - L) * ((u - L) * (Rt - u))) := by
      simp only [Qtil]
      ring
    have h1 : 0 ≤ (Rt - u) * Qtil N A1 A2 L := mul_nonneg (by omega) hQL
    have h2 : 0 ≤ (u - L) * Qtil N A1 A2 Rt := mul_nonneg (by omega) hQR
    have h3 : 0 ≤ -((A1 - A2 - N) * ((Rt - L) * ((u - L) * (Rt - u)))) := by
      have : 0 ≤ (Rt - L) * ((u - L) * (Rt - u)) :=
        mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
      nlinarith
    nlinarith [key]

/-- **Monotonicity to the right of the vertex.**  If `Q̃(Rt) ≤ 0` and
`0 ≤ Rt ≤ u` then `Q̃(u) ≤ 0`: the vertex `b₂/2` is negative. -/
lemma Qtil_nonpos_of_right {N A1 A2 Rt u : ℤ} (hb2 : A1 - A2 - N < 0)
    (hR0 : 0 ≤ Rt) (hRu : Rt ≤ u) (hQR : Qtil N A1 A2 Rt ≤ 0) :
    Qtil N A1 A2 u ≤ 0 := by
  have key : Qtil N A1 A2 u - Qtil N A1 A2 Rt
      = (u - Rt) * ((A1 - A2 - N) * (u + Rt) - (A1 - A2 - N) ^ 2) := by
    simp only [Qtil]
    ring
  have h1 : (A1 - A2 - N) * (u + Rt) - (A1 - A2 - N) ^ 2 ≤ 0 := by nlinarith
  have h2 : (0 : ℤ) ≤ -((A1 - A2 - N) * (u + Rt) - (A1 - A2 - N) ^ 2) := by linarith
  nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ u - Rt) h2]

/-- **Monotonicity to the left of the vertex.**  If `Q̃(L) ≤ 0`, `u ≤ L` and
`2L ≤ b₂` — the vertex condition — then `Q̃(u) ≤ 0`. -/
lemma Qtil_nonpos_of_left {N A1 A2 L u : ℤ} (hvert : 2 * L ≤ A1 - A2 - N)
    (hb2 : A1 - A2 - N < 0) (huL : u ≤ L) (hQL : Qtil N A1 A2 L ≤ 0) :
    Qtil N A1 A2 u ≤ 0 := by
  have key : Qtil N A1 A2 u - Qtil N A1 A2 L
      = (L - u) * ((A1 - A2 - N) ^ 2 - (A1 - A2 - N) * (u + L)) := by
    simp only [Qtil]
    ring
  have h1 : (A1 - A2 - N) ^ 2 - (A1 - A2 - N) * (u + L) ≤ 0 := by nlinarith
  have h2 : (0 : ℤ) ≤ -((A1 - A2 - N) ^ 2 - (A1 - A2 - N) * (u + L)) := by linarith
  nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ L - u) h2]

/-! ## The grid inequality -/

/-- **`lem:dfive`(ii), the direction we need.**  Under the trapping criterion,
`K ≥ 0` at every grid point — equivalently `D₅ ≤ 1` there.

The four criterion inequalities are the sign conditions at the trapping window
endpoints: `Q̃(−A₁+2) ≥ 0` and `Q̃(A₂−2) ≥ 0` say the roots do not intrude
*inwards* past the neighbouring grid point, `Q̃(−A₁−2) ≤ 0` and `Q̃(A₂+2) ≤ 0`
that they do not escape *outwards*. -/
lemma Kfive_nonneg {N A1 A2 u : ℤ} (hA2 : 0 < A2) (hA21 : A2 < A1) (hA1N : A1 < N)
    (c : ℤ) (hpar : u = N - 2 * c) (hpar1 : A1 = N - 2 * ((N - A1) / 2))
    (hpar2 : A2 = N - 2 * ((N - A2) / 2)) (huN : u ≤ N)
    (hvert : 2 * (-A1 - 2) ≤ A1 - A2 - N)
    (hin1 : 0 ≤ Qtil N A1 A2 (-A1 + 2)) (hin2 : 0 ≤ Qtil N A1 A2 (A2 - 2))
    (hout1 : Qtil N A1 A2 (-A1 - 2) ≤ 0) (hout2 : Qtil N A1 A2 (A2 + 2) ≤ 0) :
    0 ≤ Kfive N A1 A2 u := by
  have hb2 : A1 - A2 - N < 0 := by omega
  -- the two even quantities
  have hw : ∃ k : ℤ, u + A1 = 2 * k := ⟨(N - A1) / 2 * (-1) + N - c, by omega⟩
  have hv : ∃ k : ℤ, u - A2 = 2 * k := ⟨(N - A2) / 2 - c, by omega⟩
  obtain ⟨kw, hkw⟩ := hw
  obtain ⟨kv, hkv⟩ := hv
  -- the bracket `(u+A₁)(u−A₂)Q̃(u)` is nonpositive
  have hbracket : (u + A1) * (u - A2) * Qtil N A1 A2 u ≤ 0 := by
    rcases (by omega : u + A1 = 0 ∨ u - A2 = 0 ∨
        (2 ≤ u + A1 ∧ u - A2 ≤ -2) ∨ (2 ≤ u + A1 ∧ 2 ≤ u - A2) ∨
        (u + A1 ≤ -2 ∧ u - A2 ≤ -2)) with h | h | h | h | h
    · rw [h]; simp
    · rw [h]; simp
    · -- between the inner endpoints: `Q̃ ≥ 0` by concavity
      have hQ : 0 ≤ Qtil N A1 A2 u :=
        Qtil_nonneg_of_mem hb2 (by omega) (by omega) hin1 hin2
      have hprod : (u + A1) * (u - A2) ≤ 0 := by nlinarith [h.1, h.2]
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ -((u + A1) * (u - A2))) hQ]
    · -- beyond the right outer endpoint: `Q̃ ≤ 0`
      have hQ : Qtil N A1 A2 u ≤ 0 :=
        Qtil_nonpos_of_right hb2 (by omega) (by omega) hout2
      have hprod : 0 ≤ (u + A1) * (u - A2) := by nlinarith [h.1, h.2]
      nlinarith [mul_nonneg hprod (by linarith : (0 : ℤ) ≤ -(Qtil N A1 A2 u))]
    · -- beyond the left outer endpoint: `Q̃ ≤ 0`
      have hQ : Qtil N A1 A2 u ≤ 0 :=
        Qtil_nonpos_of_left hvert hb2 (by omega) hout1
      have hprod : 0 ≤ (u + A1) * (u - A2) := by nlinarith [h.1, h.2]
      nlinarith [mul_nonneg hprod (by linarith : (0 : ℤ) ≤ -(Qtil N A1 A2 u))]
  -- `K = [bracket]·(u−N)`, a product of two nonpositive factors
  have hfinal : 0 ≤ (-((u + A1) * (u - A2) * Qtil N A1 A2 u)) * (-(u - N)) :=
    mul_nonneg (by linarith) (by omega)
  simp only [Kfive]
  nlinarith [hfinal]

/-! ## The nodes -/

/-- The symmetric six-node rounding `{0, t₁, t₂, N − t₂, N − t₁, N}`. -/
def fiveNodes (N t1 t2 : ℤ) : ℕ → ℤ := fun i =>
  if i = 0 then 0 else if i = 1 then t1 else if i = 2 then t2
    else if i = 3 then N - t2 else if i = 4 then N - t1 else N

@[simp] lemma fiveNodes_zero (N t1 t2 : ℤ) : fiveNodes N t1 t2 0 = 0 := rfl
@[simp] lemma fiveNodes_one (N t1 t2 : ℤ) : fiveNodes N t1 t2 1 = t1 := rfl
@[simp] lemma fiveNodes_two (N t1 t2 : ℤ) : fiveNodes N t1 t2 2 = t2 := rfl
@[simp] lemma fiveNodes_three (N t1 t2 : ℤ) : fiveNodes N t1 t2 3 = N - t2 := rfl
@[simp] lemma fiveNodes_four (N t1 t2 : ℤ) : fiveNodes N t1 t2 4 = N - t1 := rfl
@[simp] lemma fiveNodes_five (N t1 t2 : ℤ) : fiveNodes N t1 t2 5 = N := rfl

/-! ## The certificate -/

/-- The alternating interpolant on a symmetric degree-five support, for any
normalization satisfying the oddness identity. -/
theorem five_interpolant {N t1 t2 : ℤ} (ht1 : 1 ≤ t1) (ht12 : t1 < t2)
    (ht2N : 2 * t2 < N) {κ : ℝ}
    (hκ : κ * (2 * (((N - 2*t1 : ℤ) : ℝ) * ((N - 2*t2 : ℤ) : ℝ) * (N : ℝ)) *
      Etil (N : ℝ) ((N - 2*t1 : ℤ) : ℝ) ((N - 2*t2 : ℤ) : ℝ)) = 2) :
    DP 5 (fun i => ((fiveNodes N t1 t2 i : ℤ) : ℝ)) =
      Dfive (N : ℝ) ((N - 2*t1 : ℤ) : ℝ) ((N - 2*t2 : ℤ) : ℝ) κ := by
  set A1 : ℤ := N - 2 * t1 with hA1def
  set A2 : ℤ := N - 2 * t2 with hA2def
  -- `K` vanishes at the `+1` nodes and equals `2b₀Ẽ` at the `−1` nodes
  have hK0 : ∀ u : ℝ, u = -(A1 : ℝ) ∨ u = (A2 : ℝ) ∨ u = (N : ℝ) →
      Kfive (N : ℝ) (A1 : ℝ) (A2 : ℝ) u = 0 := by
    rintro u (rfl | rfl | rfl) <;> simp only [Kfive] <;> ring
  have hK1 : ∀ u : ℝ, u = (A1 : ℝ) ∨ u = -(A2 : ℝ) ∨ u = -(N : ℝ) →
      Kfive (N : ℝ) (A1 : ℝ) (A2 : ℝ) u
        = 2 * ((A1 : ℝ) * (A2 : ℝ) * (N : ℝ)) * Etil (N : ℝ) (A1 : ℝ) (A2 : ℝ) := by
    intro u hu
    have h := Kfive_add_neg (N : ℝ) (A1 : ℝ) (A2 : ℝ) u
    have h0 : Kfive (N : ℝ) (A1 : ℝ) (A2 : ℝ) (-u) = 0 := by
      refine hK0 (-u) ?_
      rcases hu with rfl | rfl | rfl
      · exact Or.inl (by ring)
      · exact Or.inr (Or.inl (by ring))
      · exact Or.inr (Or.inr (by ring))
    rw [h0, add_zero] at h
    linarith [h]
  -- the interpolant is the centred quintic
  have hadjZ : ∀ i, i < 5 → fiveNodes N t1 t2 i < fiveNodes N t1 t2 (i + 1) := by
    intro i hi
    interval_cases i <;>
      simp only [Nat.reduceAdd, fiveNodes_zero, fiveNodes_one, fiveNodes_two,
        fiveNodes_three, fiveNodes_four, fiveNodes_five] <;> omega
  have hadj : ∀ i, i < 5 → ((fiveNodes N t1 t2 i : ℤ) : ℝ)
      < ((fiveNodes N t1 t2 (i + 1) : ℤ) : ℝ) := by
    intro i hi
    exact_mod_cast hadjZ i hi
  have hval : ∀ k, k ≤ 5 →
      (Dfive (N : ℝ) (A1 : ℝ) (A2 : ℝ) κ).eval ((fiveNodes N t1 t2 k : ℤ) : ℝ)
        = (-1 : ℝ) ^ (5 + k) := by
    intro k hk
    interval_cases k
    · rw [fiveNodes_zero, Dfive_eval,
        hK1 _ (Or.inr (Or.inr (by push_cast; ring)))]
      norm_num
      linarith [hκ]
    · rw [fiveNodes_one, Dfive_eval, hK0 _ (Or.inl (by rw [hA1def]; push_cast; ring))]
      norm_num
    · rw [fiveNodes_two, Dfive_eval,
        hK1 _ (Or.inr (Or.inl (by rw [hA2def]; push_cast; ring)))]
      norm_num
      linarith [hκ]
    · rw [fiveNodes_three, Dfive_eval, hK0 _ (Or.inr (Or.inl (by rw [hA2def]; push_cast; ring)))]
      norm_num
    · rw [fiveNodes_four, Dfive_eval, hK1 _ (Or.inl (by rw [hA1def]; push_cast; ring))]
      norm_num
      linarith [hκ]
    · rw [fiveNodes_five, Dfive_eval, hK0 _ (Or.inr (Or.inr (by ring)))]
      norm_num
  exact DP_eq_of_natDegree_of_eval hadj (Dfive_natDegree_le _ _ _ _) hval

/-- **`lem:dfive`, certificate half.**  A symmetric rounding whose trapping
criterion holds certifies: `|D_P(z)| ≤ 1` at every integer `z ∈ [0, N]`.  No
gap hypothesis is needed, so this covers every `n`. -/
theorem five_certifies {N t1 t2 : ℤ} (ht1 : 1 ≤ t1) (ht12 : t1 < t2) (ht2N : 2 * t2 < N)
    (hE : 0 < Etil N (N - 2 * t1) (N - 2 * t2))
    (hvert : 2 * (-(N - 2 * t1) - 2) ≤ (N - 2 * t1) - (N - 2 * t2) - N)
    (hin1 : 0 ≤ Qtil N (N - 2 * t1) (N - 2 * t2) (-(N - 2 * t1) + 2))
    (hin2 : 0 ≤ Qtil N (N - 2 * t1) (N - 2 * t2) ((N - 2 * t2) - 2))
    (hout1 : Qtil N (N - 2 * t1) (N - 2 * t2) (-(N - 2 * t1) - 2) ≤ 0)
    (hout2 : Qtil N (N - 2 * t1) (N - 2 * t2) ((N - 2 * t2) + 2) ≤ 0) :
    ∀ z : ℤ, 0 ≤ z → z ≤ N →
      |(DP 5 (fun i => ((fiveNodes N t1 t2 i : ℤ) : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1 := by
  set A1 : ℤ := N - 2 * t1 with hA1def
  set A2 : ℤ := N - 2 * t2 with hA2def
  have hA2pos : 0 < A2 := by omega
  have hA21 : A2 < A1 := by omega
  have hA1N : A1 < N := by omega
  have hb0 : 0 < A1 * A2 * N := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  -- the normalising constant
  have hden : (0 : ℤ) < A1 * A2 * N * Etil N A1 A2 := mul_pos hb0 hE
  have hdenR : (0 : ℝ) < ((A1 * A2 * N * Etil N A1 A2 : ℤ) : ℝ) := by exact_mod_cast hden
  have hXne : ((A1 * A2 * N * Etil N A1 A2 : ℤ) : ℝ) ≠ 0 := ne_of_gt hdenR
  have hXeq : ((A1 * A2 * N * Etil N A1 A2 : ℤ) : ℝ)
      = 2 * ((A1 : ℝ) * (A2 : ℝ) * (N : ℝ)) * Etil (N : ℝ) (A1 : ℝ) (A2 : ℝ) / 2 := by
    simp only [Etil]
    push_cast
    ring
  set κ : ℝ := 1 / ((A1 * A2 * N * Etil N A1 A2 : ℤ) : ℝ) with hκdef
  have hκpos : 0 < κ := by rw [hκdef]; positivity
  have hκ : κ * (2 * ((A1 : ℝ) * (A2 : ℝ) * (N : ℝ))
      * Etil (N : ℝ) (A1 : ℝ) (A2 : ℝ)) = 2 := by
    rw [hκdef]
    rw [show 2 * ((A1 : ℝ) * (A2 : ℝ) * (N : ℝ)) * Etil (N : ℝ) (A1 : ℝ) (A2 : ℝ)
        = 2 * ((A1 * A2 * N * Etil N A1 A2 : ℤ) : ℝ) from by rw [hXeq]; ring]
    field_simp
  have hDP := five_interpolant ht1 ht12 ht2N hκ
  -- the upper bound at every grid point, from `K ≥ 0`
  have hupper : ∀ z : ℤ, 0 ≤ z → z ≤ N →
      (Dfive (N : ℝ) (A1 : ℝ) (A2 : ℝ) κ).eval ((z : ℤ) : ℝ) ≤ 1 := by
    intro z hz0 hzN
    rw [Dfive_eval]
    have hKZ : 0 ≤ Kfive N A1 A2 (2 * z - N) :=
      Kfive_nonneg hA2pos hA21 hA1N (N - z) (by omega) (by omega) (by omega) (by omega)
        (by omega) hin1 hin2 hout1 hout2
    have hKR : 0 ≤ Kfive (N : ℝ) (A1 : ℝ) (A2 : ℝ) (2 * ((z : ℤ) : ℝ) - (N : ℝ)) := by
      have : ((Kfive N A1 A2 (2 * z - N) : ℤ) : ℝ)
          = Kfive (N : ℝ) (A1 : ℝ) (A2 : ℝ) (2 * ((z : ℤ) : ℝ) - (N : ℝ)) := by
        simp only [Kfive, Qtil, Etil]; push_cast; ring
      rw [← this]
      exact_mod_cast hKZ
    nlinarith [mul_nonneg hκpos.le hKR]
  -- the lower bound by oddness at the reflected grid point
  intro z hz0 hzN
  rw [hDP, abs_le]
  refine ⟨?_, hupper z hz0 hzN⟩
  have hrefl := hupper (N - z) (by omega) (by omega)
  rw [Dfive_eval] at hrefl ⊢
  have hodd : Kfive (N : ℝ) (A1 : ℝ) (A2 : ℝ) (2 * (((N - z : ℤ)) : ℝ) - (N : ℝ))
      = 2 * ((A1 : ℝ) * (A2 : ℝ) * (N : ℝ)) * Etil (N : ℝ) (A1 : ℝ) (A2 : ℝ)
        - Kfive (N : ℝ) (A1 : ℝ) (A2 : ℝ) (2 * ((z : ℤ) : ℝ) - (N : ℝ)) := by
    have h := Kfive_add_neg (N : ℝ) (A1 : ℝ) (A2 : ℝ) (2 * ((z : ℤ) : ℝ) - (N : ℝ))
    have hrw : 2 * (((N - z : ℤ)) : ℝ) - (N : ℝ) = -(2 * ((z : ℤ) : ℝ) - (N : ℝ)) := by
      push_cast; ring
    rw [hrw]
    linarith [h]
  rw [hodd] at hrefl
  nlinarith [hrefl, hκ]

/-- **`lem:dfive` + `lem:cert`.**  A certifying symmetric rounding at `d = 5`
pins the exact optimum: `α₅(OR_n) = 2/(1 + B_P)`. -/
theorem five_value {n : ℕ} {t : ℕ → ℕ} {t1 t2 : ℤ}
    (ht : ∀ k, k ≤ 5 → (t k : ℤ) = fiveNodes ((n : ℤ) - 1) t1 t2 k)
    (ht1 : 1 ≤ t1) (ht12 : t1 < t2) (ht2N : 2 * t2 < (n : ℤ) - 1)
    (hE : 0 < Etil ((n : ℤ) - 1) ((n : ℤ) - 1 - 2 * t1) ((n : ℤ) - 1 - 2 * t2))
    (hvert : 2 * (-((n : ℤ) - 1 - 2 * t1) - 2)
      ≤ ((n : ℤ) - 1 - 2 * t1) - ((n : ℤ) - 1 - 2 * t2) - ((n : ℤ) - 1))
    (hin1 : 0 ≤ Qtil ((n : ℤ) - 1) ((n : ℤ) - 1 - 2 * t1) ((n : ℤ) - 1 - 2 * t2)
      (-((n : ℤ) - 1 - 2 * t1) + 2))
    (hin2 : 0 ≤ Qtil ((n : ℤ) - 1) ((n : ℤ) - 1 - 2 * t1) ((n : ℤ) - 1 - 2 * t2)
      (((n : ℤ) - 1 - 2 * t2) - 2))
    (hout1 : Qtil ((n : ℤ) - 1) ((n : ℤ) - 1 - 2 * t1) ((n : ℤ) - 1 - 2 * t2)
      (-((n : ℤ) - 1 - 2 * t1) - 2) ≤ 0)
    (hout2 : Qtil ((n : ℤ) - 1) ((n : ℤ) - 1 - 2 * t1) ((n : ℤ) - 1 - 2 * t2)
      (((n : ℤ) - 1 - 2 * t2) + 2) ≤ 0) :
    (∀ q : ℝ[X], q.natDegree ≤ 5 →
        ∃ z ∈ Finset.range (n + 1),
          2 / (1 + BP n (nodesP 5 t)) ≤ |ORu n z - q.eval (z : ℝ)|) ∧
    (∃ q : ℝ[X], q.natDegree ≤ 5 ∧
        ∀ z ∈ Finset.range (n + 1),
          |ORu n z - q.eval (z : ℝ)| ≤ 2 / (1 + BP n (nodesP 5 t))) := by
  have e0 := ht 0 (by omega)
  have e1 := ht 1 (by omega)
  have e2 := ht 2 (by omega)
  have e3 := ht 3 (by omega)
  have e4 := ht 4 (by omega)
  have e5 := ht 5 (by omega)
  simp only [fiveNodes_zero, fiveNodes_one, fiveNodes_two, fiveNodes_three,
    fiveNodes_four, fiveNodes_five] at e0 e1 e2 e3 e4 e5
  have hadj : ∀ k, k < 5 → t k < t (k + 1) := by
    intro k hk
    interval_cases k <;> simp only [Nat.reduceAdd] <;> omega
  have htn : ∀ k, k ≤ 5 → t k < n := by
    intro k hk
    interval_cases k <;> omega
  have hcongr : DP 5 (fun i => ((t i : ℕ) : ℝ))
      = DP 5 (fun i => ((fiveNodes ((n : ℤ) - 1) t1 t2 i : ℤ) : ℝ)) := by
    refine DP_congr fun i hi => ?_
    have hi5 : i ≤ 5 := by have := Finset.mem_range.mp hi; omega
    exact_mod_cast congrArg (fun m : ℤ => (m : ℝ)) (ht i hi5)
  have hosc : ∀ z : ℕ, z < n →
      |(DP 5 (fun i => ((t i : ℕ) : ℝ))).eval ((z : ℕ) : ℝ)| ≤ 1 := by
    intro z hz
    rw [hcongr]
    have hz0 : (0 : ℤ) ≤ (z : ℤ) := Int.natCast_nonneg z
    have hzN : (z : ℤ) ≤ (n : ℤ) - 1 := by omega
    simpa using five_certifies ht1 ht12 ht2N hE hvert hin1 hin2 hout1 hout2 (z : ℤ) hz0 hzN
  exact value_halves_of_certified hadj htn hosc

end ApproxDegOr
