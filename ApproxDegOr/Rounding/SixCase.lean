import ApproxDegOr.Rounding.Conjecture

set_option linter.style.header false

/-!
# Degree six: halving (`prop:dsix` of [Lee])

Even degrees halve.  Under the symmetric rounding the interpolant `D₆` is an
*even* polynomial of the doubled centred variable `u = 2z − N`, hence a
**cubic** in `Ξ = u²`, interpolating alternating data at the four `Ξ`-nodes

  `M₀² , A₂² , A₁² , N²`      (values `−1, +1, −1, +1`),

where `A₁ = N − 2t₁`, `A₂ = N − 2t₂` and `M₀ = 2t₃ − N ∈ {0, 1}` is the doubled
centre offset.  The grid becomes the set of squares `{u² : u ≡ N (mod 2)}`,
whose neighbours of a node `a²` are exactly `(a ∓ 2)²`.

Both auxiliary roots are *rational* — no square roots enter anywhere.  With

  `W = A₂² + N² − M₀² − A₁²`,  `Num = M₀²A₁² − A₂²N²`,
  `L(Ξ) = WΞ − W(M₀² + A₁²) − Num`,  `L̃(Ξ) = WΞ − W(A₂² + N²) − Num`,

the two factorisations of `lem:bpos` type are

  `C − 1 = κ (Ξ − A₂²)(Ξ − N²) L(Ξ)`,   `C + 1 = κ (Ξ − M₀²)(Ξ − A₁²) L̃(Ξ)`,

and their difference is the *constant* `(A₂²−M₀²)(A₂²−A₁²)(N²−A₁²)(N²−M₀²)`
(`Ksix_sub`), which normalises `κ > 0`.

**The criterion.**  `L` and `L̃` are increasing (`W > 0`), so the paper's
conditions `(a₂−1)² ≤ r ≤ (a₂+1)²` and `(a₁−1)² ≤ r̃ ≤ (a₁+1)²` are the four
integer inequalities `L((A₂∓2)²) ⋚ 0`, `L̃((A₁∓2)²) ⋚ 0`.  Certification then
follows exactly as at `d = 4, 5`: group

  `C − 1 = κ [(Ξ − A₂²)L(Ξ)]·(Ξ − N²)`,
  `C + 1 = κ [(Ξ − A₁²)L̃(Ξ)]·(Ξ − M₀²)`,

whose trailing factors have fixed sign on the grid, and whose brackets are
`≥ 0` because grid parity leaves `|u|` no room strictly between a node and its
partner root (`pair_nonneg`).

Main result: `six_certifies` — the criterion gives `|D_P(z)| ≤ 1` on `[0, N]`.
-/

namespace ApproxDegOr

open Real Finset Polynomial

variable {R : Type*} [CommRing R]

/-! ## The cubic in `Ξ = u²` -/

/-- `W = A₂² + N² − M₀² − A₁²`, positive for legal roundings. -/
def Wsix (N A1 A2 M0 : R) : R := A2 ^ 2 + N ^ 2 - M0 ^ 2 - A1 ^ 2

/-- The common numerator `M₀²A₁² − A₂²N²` of the two auxiliary roots. -/
def Numsix (N A1 A2 M0 : R) : R := M0 ^ 2 * A1 ^ 2 - A2 ^ 2 * N ^ 2

/-- `L(Ξ) = W(Ξ − r)`, the cleared linear factor of `C − 1`. -/
def Lsix (N A1 A2 M0 X : R) : R :=
  Wsix N A1 A2 M0 * X - Wsix N A1 A2 M0 * (M0 ^ 2 + A1 ^ 2) - Numsix N A1 A2 M0

/-- `L̃(Ξ) = W(Ξ − r̃)`, the cleared linear factor of `C + 1`. -/
def Ltsix (N A1 A2 M0 X : R) : R :=
  Wsix N A1 A2 M0 * X - Wsix N A1 A2 M0 * (A2 ^ 2 + N ^ 2) - Numsix N A1 A2 M0

/-- `K = (Ξ − A₂²)(Ξ − N²)L(Ξ)`. -/
def Ksix (N A1 A2 M0 X : R) : R := (X - A2 ^ 2) * (X - N ^ 2) * Lsix N A1 A2 M0 X

/-- `K̃ = (Ξ − M₀²)(Ξ − A₁²)L̃(Ξ)`. -/
def Ktsix (N A1 A2 M0 X : R) : R := (X - M0 ^ 2) * (X - A1 ^ 2) * Ltsix N A1 A2 M0 X

/-- **The normalising identity.**  `K − K̃` is a constant: the `Ξ³`, `Ξ²` and
`Ξ¹` coefficients all cancel, which is exactly what determines the two
auxiliary roots. -/
lemma Ksix_sub (N A1 A2 M0 X : R) :
    Ksix N A1 A2 M0 X - Ktsix N A1 A2 M0 X
      = (A2 ^ 2 - M0 ^ 2) * (A2 ^ 2 - A1 ^ 2) * (N ^ 2 - A1 ^ 2) * (N ^ 2 - M0 ^ 2) := by
  simp only [Ksix, Ktsix, Lsix, Ltsix, Wsix, Numsix]
  ring

/-- The centred sextic `D₆(z) = 1 + κ·K((2z − N)²)`. -/
noncomputable def Dsix (N A1 A2 M0 κ : ℝ) : ℝ[X] :=
  1 + C κ * (((2 * X - C N) ^ 2 - C (A2 ^ 2)) * ((2 * X - C N) ^ 2 - C (N ^ 2)) *
    (C (Wsix N A1 A2 M0) * (2 * X - C N) ^ 2
      - C (Wsix N A1 A2 M0 * (M0 ^ 2 + A1 ^ 2) + Numsix N A1 A2 M0)))

lemma Dsix_eval (N A1 A2 M0 κ z : ℝ) :
    (Dsix N A1 A2 M0 κ).eval z = 1 + κ * Ksix N A1 A2 M0 ((2 * z - N) ^ 2) := by
  simp only [Dsix, Ksix, Lsix, Wsix, Numsix, eval_add, eval_sub, eval_mul, eval_pow,
    eval_C, eval_X, eval_one, eval_ofNat]
  ring

lemma Dsix_natDegree_le (N A1 A2 M0 κ : ℝ) : (Dsix N A1 A2 M0 κ).natDegree ≤ 6 := by
  unfold Dsix
  compute_degree

/-! ## The pairing inequality -/

/-- **No grid point separates a node from its partner root.**  If the linear
form `WΞ + c` (increasing, `W > 0`) is `≤ 0` at `(a−2)²` and `≥ 0` at `(a+2)²`,
then `(u² − a²)(Wu² + c) ≥ 0` at every grid point `u ≡ a (mod 2)`: parity
leaves `|u|` no room strictly between `a` and either neighbour. -/
lemma pair_nonneg {W c a u : ℤ} (hW : 0 < W) (ha : 0 ≤ a)
    (hlo : W * (a - 2) ^ 2 + c ≤ 0) (hhi : 0 ≤ W * (a + 2) ^ 2 + c)
    (j : ℤ) (hj : u = a + 2 * j) :
    0 ≤ (u ^ 2 - a ^ 2) * (W * u ^ 2 + c) := by
  obtain ⟨v, hv0, huv, hcase⟩ :
      ∃ v : ℤ, 0 ≤ v ∧ u ^ 2 = v ^ 2 ∧ (v ≤ a - 2 ∨ v = a ∨ a + 2 ≤ v) := by
    rcases le_or_gt 0 u with h | h
    · exact ⟨u, h, rfl, by omega⟩
    · exact ⟨-u, by omega, by ring, by omega⟩
  rw [huv]
  rcases hcase with h | h | h
  · have h1 : v ^ 2 ≤ (a - 2) ^ 2 := by nlinarith
    have h2 : v ^ 2 ≤ a ^ 2 := by nlinarith
    have h3 : W * v ^ 2 + c ≤ 0 := by nlinarith
    nlinarith
  · subst h
    simp
  · have h1 : (a + 2) ^ 2 ≤ v ^ 2 := by nlinarith
    have h2 : a ^ 2 ≤ v ^ 2 := by nlinarith
    have h3 : 0 ≤ W * v ^ 2 + c := by nlinarith
    nlinarith

/-! ## The nodes -/

/-- The symmetric seven-node rounding `{0, t₁, t₂, t₃, N − t₂, N − t₁, N}`. -/
def sixNodes (N t1 t2 t3 : ℤ) : ℕ → ℤ := fun i =>
  if i = 0 then 0 else if i = 1 then t1 else if i = 2 then t2
    else if i = 3 then t3 else if i = 4 then N - t2
    else if i = 5 then N - t1 else N

@[simp] lemma sixNodes_zero (N t1 t2 t3 : ℤ) : sixNodes N t1 t2 t3 0 = 0 := rfl
@[simp] lemma sixNodes_one (N t1 t2 t3 : ℤ) : sixNodes N t1 t2 t3 1 = t1 := rfl
@[simp] lemma sixNodes_two (N t1 t2 t3 : ℤ) : sixNodes N t1 t2 t3 2 = t2 := rfl
@[simp] lemma sixNodes_three (N t1 t2 t3 : ℤ) : sixNodes N t1 t2 t3 3 = t3 := rfl
@[simp] lemma sixNodes_four (N t1 t2 t3 : ℤ) : sixNodes N t1 t2 t3 4 = N - t2 := rfl
@[simp] lemma sixNodes_five (N t1 t2 t3 : ℤ) : sixNodes N t1 t2 t3 5 = N - t1 := rfl
@[simp] lemma sixNodes_six (N t1 t2 t3 : ℤ) : sixNodes N t1 t2 t3 6 = N := rfl

/-! ## The certificate -/

set_option maxHeartbeats 1600000 in
-- The sextic carries four parameters; the node-value and grid steps are many
-- but individually routine.
/-- **`prop:dsix`, certificate half.**  A symmetric rounding at `d = 6` whose
two trapping conditions hold certifies: `|D_P(z)| ≤ 1` at every integer
`z ∈ [0, N]`.  As at `d = 5` no gap hypothesis is needed. -/
theorem six_certifies {N t1 t2 t3 : ℤ} (ht1 : 1 ≤ t1) (ht12 : t1 < t2)
    (ht3 : 2 * t3 - N = 0 ∨ 2 * t3 - N = 1) (ht2N : 2 * t2 < N)
    (hM0A2 : 2 * t3 - N < N - 2 * t2)
    (hW : 0 < Wsix N (N - 2 * t1) (N - 2 * t2) (2 * t3 - N))
    (hin2 : Lsix N (N - 2 * t1) (N - 2 * t2) (2 * t3 - N) (((N - 2 * t2) - 2) ^ 2) ≤ 0)
    (hout2 : 0 ≤ Lsix N (N - 2 * t1) (N - 2 * t2) (2 * t3 - N) (((N - 2 * t2) + 2) ^ 2))
    (hin1 : Ltsix N (N - 2 * t1) (N - 2 * t2) (2 * t3 - N) (((N - 2 * t1) - 2) ^ 2) ≤ 0)
    (hout1 : 0 ≤ Ltsix N (N - 2 * t1) (N - 2 * t2) (2 * t3 - N) (((N - 2 * t1) + 2) ^ 2)) :
    ∀ z : ℤ, 0 ≤ z → z ≤ N →
      |(DP 6 (fun i => ((sixNodes N t1 t2 t3 i : ℤ) : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1 := by
  set A1 : ℤ := N - 2 * t1 with hA1def
  set A2 : ℤ := N - 2 * t2 with hA2def
  set M0 : ℤ := 2 * t3 - N with hM0def
  clear_value A1 A2 M0
  have hM00 : 0 ≤ M0 := by omega
  have hA2pos : M0 < A2 := hM0A2
  have hA21 : A2 < A1 := by omega
  have hA1N : A1 < N := by omega
  -- the normalising constant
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
  -- casting bridges
  have hKcast : ∀ v : ℤ, ((Ksix N A1 A2 M0 v : ℤ) : ℝ)
      = Ksix (N : ℝ) (A1 : ℝ) (A2 : ℝ) (M0 : ℝ) ((v : ℤ) : ℝ) := by
    intro v; simp only [Ksix, Lsix, Wsix, Numsix]; push_cast; ring
  have hKtcast : ∀ v : ℤ, ((Ktsix N A1 A2 M0 v : ℤ) : ℝ)
      = Ktsix (N : ℝ) (A1 : ℝ) (A2 : ℝ) (M0 : ℝ) ((v : ℤ) : ℝ) := by
    intro v; simp only [Ktsix, Ltsix, Wsix, Numsix]; push_cast; ring
  -- the two forms of the sextic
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
  -- node values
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
    have hplus : ∀ w : ℝ, (2 * w - (N : ℝ)) ^ 2 = (A2 : ℝ) ^ 2 ∨ (2 * w - (N : ℝ)) ^ 2 = (N : ℝ) ^ 2 →
        (Dsix (N : ℝ) (A1 : ℝ) (A2 : ℝ) (M0 : ℝ) κ).eval w = 1 := by
      intro w hw
      rw [Dsix_eval]
      rcases hw with h | h <;> simp only [Ksix, h] <;> ring
    have hminus : ∀ w : ℝ, (2 * w - (N : ℝ)) ^ 2 = (M0 : ℝ) ^ 2 ∨ (2 * w - (N : ℝ)) ^ 2 = (A1 : ℝ) ^ 2 →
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
  -- the grid bounds
  intro z hz0 hzN
  set u : ℤ := 2 * z - N with hudef
  have huN : u ^ 2 ≤ N ^ 2 := by nlinarith
  have huM0 : M0 ^ 2 ≤ u ^ 2 := by
    rcases ht3 with h | h
    · rw [show M0 = 0 from by omega]; positivity
    · have hodd : u ≠ 0 := by omega
      have : 1 ≤ u ^ 2 := by rcases lt_or_gt_of_ne hodd with h' | h' <;> nlinarith
      rw [show M0 = 1 from by omega]; nlinarith
  -- the two brackets, by parity
  have hbr2 : 0 ≤ (u ^ 2 - A2 ^ 2) * Lsix N A1 A2 M0 (u ^ 2) := by
    have hL : ∀ X : ℤ, Lsix N A1 A2 M0 X
        = Wsix N A1 A2 M0 * X
          + (-(Wsix N A1 A2 M0 * (M0 ^ 2 + A1 ^ 2) + Numsix N A1 A2 M0)) := by
      intro X; simp only [Lsix]; ring
    rw [hL]
    exact pair_nonneg hW (by omega) (by rw [← hL]; exact hin2) (by rw [← hL]; exact hout2)
      (z - N + t2) (by omega)
  have hbr1 : 0 ≤ (u ^ 2 - A1 ^ 2) * Ltsix N A1 A2 M0 (u ^ 2) := by
    have hL : ∀ X : ℤ, Ltsix N A1 A2 M0 X
        = Wsix N A1 A2 M0 * X
          + (-(Wsix N A1 A2 M0 * (A2 ^ 2 + N ^ 2) + Numsix N A1 A2 M0)) := by
      intro X; simp only [Ltsix]; ring
    rw [hL]
    exact pair_nonneg hW (by omega) (by rw [← hL]; exact hin1) (by rw [← hL]; exact hout1)
      (z - N + t1) (by omega)
  -- convert to the real sextic
  have hKZ : Ksix N A1 A2 M0 (u ^ 2) ≤ 0 := by
    have : Ksix N A1 A2 M0 (u ^ 2)
        = ((u ^ 2 - A2 ^ 2) * Lsix N A1 A2 M0 (u ^ 2)) * (u ^ 2 - N ^ 2) := by
      simp only [Ksix]; ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos hbr2 (by omega)
  have hKtZ : 0 ≤ Ktsix N A1 A2 M0 (u ^ 2) := by
    have : Ktsix N A1 A2 M0 (u ^ 2)
        = ((u ^ 2 - A1 ^ 2) * Ltsix N A1 A2 M0 (u ^ 2)) * (u ^ 2 - M0 ^ 2) := by
      simp only [Ktsix]; ring
    rw [this]
    exact mul_nonneg hbr1 (by omega)
  have hur : (2 * ((z : ℤ) : ℝ) - (N : ℝ)) ^ 2 = (((u ^ 2 : ℤ)) : ℝ) := by
    rw [hudef]; push_cast; ring
  rw [hDP, abs_le]
  constructor
  · rw [halt, hur, ← hKtcast]
    have : (0 : ℝ) ≤ ((Ktsix N A1 A2 M0 (u ^ 2) : ℤ) : ℝ) := by exact_mod_cast hKtZ
    nlinarith [mul_nonneg hκpos.le this]
  · rw [Dsix_eval, hur, ← hKcast]
    have : ((Ksix N A1 A2 M0 (u ^ 2) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hKZ
    nlinarith [mul_nonneg hκpos.le (neg_nonneg.mpr this)]

end ApproxDegOr
