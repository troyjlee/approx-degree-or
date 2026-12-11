import ApproxDegOr.Rounding.MainTheorem

set_option linter.style.header false

/-!
# Degree four: the interval tiling (`prop:dfour` of [Lee])

`conj:rounding` holds **in full** at `d = 4`: for every `n ≥ 5` there is a
floor/ceil rounding `P` of the Chebyshev targets with `|D_P(z)| ≤ 1` at every
integer `z ∈ [0, n−1]`, hence `α_4(OR_n) = 2/(1 + B_P)`.  No threshold, no
mirror machinery, no local-minimality hypothesis: the whole degree is closed
by an algebraic identity plus one counting argument.

The proof follows the paper.  Write `N = n−1`, work in the centred variable
`ζ = z − N/2` — doubled here to `u = 2z − N`, so that everything stays in `ℤ`
— and look for a rounding symmetric about the centre,
`P = {0, t₁, t₂, N − t₁, N}`, with `A := N − 2t₁` the doubled outer offset and
`M := 2t₂ − N ∈ {0, ±1}` the doubled central one.  Comparing coefficients in
the two ways of writing the oscillating interpolant collapses it to

  `D₄ − 1 = κ(u² − N²)(u² − M²)`,   `D₄ + 1 = κ(u² − A²)(u² − B)`,
  `B := N² + M² − A²`,

with `κ > 0` (`Dfour`, `Dfour_eval_alt`).  The first identity gives `D₄ ≤ 1`
at every grid point for free, since `M² ≤ u² ≤ N²` there.  The second gives
`D₄ ≥ −1` as soon as no grid point separates `A²` from `B`; as `u` and `A`
share a parity, that is exactly `(A−2)² ≤ B ≤ (A+2)²`
(`sq_prod_nonneg_of_parity`).

Rearranged, the condition reads `A² + (A−2)² ≤ N² + M² ≤ A² + (A+2)²`, and now
comes the pleasant part: consecutive intervals of this form *share an
endpoint*, so as `A` runs over its residue class they tile the half-line and a
valid `A` always exists (`exists_tiling`, by minimal counterexample).  A
two-line squeeze then puts `A` within `2` of `N/√2`, so the nodes really are
roundings of the Chebyshev targets (`abs_sub_sqrt_lt`), and
`value_of_certifying_rounding` converts the certificate into the exact value.

Main results:
* `four_certifies` — the certificate `|D_P(z)| ≤ 1` for any symmetric
  rounding satisfying the tiling condition;
* `four_conjecture_full` — `prop:dfour`: `CertifiedOptimalRounding n 4` for
  every `n ≥ 5` (certifying rounding, unique best `g_P`, exact error);
  `four_conjecture` is the value form.
-/

namespace ApproxDegOr

open Real Finset Polynomial

/-! ## The centred quartic -/

/-- The centred quartic `E(z) = 1 + κ((2z−N)² − N²)((2z−N)² − M²)`, which is
`D_P` for the symmetric rounding `{0, t₁, t₂, N − t₁, N}` once `κ` is
normalised. -/
noncomputable def Dfour (N M κ : ℝ) : ℝ[X] :=
  1 + C κ * ((2 * X - C N) ^ 2 - C (N ^ 2)) * ((2 * X - C N) ^ 2 - C (M ^ 2))

lemma Dfour_eval (N M κ z : ℝ) :
    (Dfour N M κ).eval z
      = 1 + κ * (((2 * z - N) ^ 2 - N ^ 2) * ((2 * z - N) ^ 2 - M ^ 2)) := by
  simp [Dfour]
  ring

lemma Dfour_natDegree_le (N M κ : ℝ) : (Dfour N M κ).natDegree ≤ 4 := by
  unfold Dfour
  compute_degree

/-- **The second factorisation.**  With `B = N² + M² − A²` and `κ` normalised
by `κ(N² − A²)(A² − M²) = 2`, the quartic `1 + κ(u²−N²)(u²−M²)` also equals
`−1 + κ(u²−A²)(u²−B)`: the `u⁴` and `u²` coefficients agree because
`A² + B = N² + M²`, and the constants because of `κ`'s normalisation. -/
lemma Dfour_eval_alt {N M A B κ u : ℝ} (hB : B = N ^ 2 + M ^ 2 - A ^ 2)
    (hκ : κ * ((N ^ 2 - A ^ 2) * (A ^ 2 - M ^ 2)) = 2) :
    1 + κ * ((u ^ 2 - N ^ 2) * (u ^ 2 - M ^ 2))
      = -1 + κ * ((u ^ 2 - A ^ 2) * (u ^ 2 - B)) := by
  subst hB
  linear_combination -hκ

/-! ## The two grid inequalities -/

/-- **No grid point separates `A²` from `B`.**  If `u ≡ A (mod 2)` and
`(A−2)² ≤ B ≤ (A+2)²`, then `(u² − A²)(u² − B) ≥ 0`: parity forces `|u|` to be
`A`, or at most `A−2`, or at least `A+2`, and in the outer two cases both
factors have the same sign. -/
lemma sq_prod_nonneg_of_parity {u A B : ℤ} (hA : 2 ≤ A) (j : ℤ) (hj : u = A + 2 * j)
    (hlo : (A - 2) ^ 2 ≤ B) (hhi : B ≤ (A + 2) ^ 2) :
    0 ≤ (u ^ 2 - A ^ 2) * (u ^ 2 - B) := by
  obtain ⟨v, hv0, huv, hcase⟩ :
      ∃ v : ℤ, 0 ≤ v ∧ u ^ 2 = v ^ 2 ∧ (v ≤ A - 2 ∨ v = A ∨ A + 2 ≤ v) := by
    rcases le_or_gt 0 u with h | h
    · exact ⟨u, h, rfl, by omega⟩
    · exact ⟨-u, by omega, by ring, by omega⟩
  rw [huv]
  rcases hcase with h | h | h
  · have h1 : v ^ 2 ≤ (A - 2) ^ 2 := by nlinarith
    have h2 : v ^ 2 ≤ A ^ 2 := by nlinarith
    nlinarith
  · subst h
    simp
  · have h1 : (A + 2) ^ 2 ≤ v ^ 2 := by nlinarith
    have h2 : A ^ 2 ≤ v ^ 2 := by nlinarith
    nlinarith

/-- **The centre is never separated either.**  `M² ≤ u²` at every grid point:
`u` and `M` share the parity of `N`, so `u = 0` forces `M = 0`. -/
lemma sq_le_sq_of_centre {u M : ℤ} (hM : M ^ 2 ≤ 1) (c : ℤ) (hc : u - M = 2 * c) :
    M ^ 2 ≤ u ^ 2 := by
  have hM1 : -1 ≤ M ∧ M ≤ 1 := by constructor <;> nlinarith
  rcases eq_or_ne u 0 with hu | hu
  · have : M = 0 := by omega
    rw [this]
    positivity
  · have h1 : 1 ≤ u ^ 2 := by rcases lt_or_gt_of_ne hu with h | h <;> nlinarith
    nlinarith

/-! ## The tiling -/

/-- **The intervals tile the half-line.**  For every `N ≥ 4` and every centre
offset `M` with `M² ≤ 1` there is an outer node `t₁ ≥ 1` whose doubled offset
`A = N − 2t₁ ≥ 2` satisfies `A² + (A−2)² ≤ N² + M² ≤ A² + (A+2)²`.

Consecutive intervals `[A² + (A−2)², A² + (A+2)²]` share an endpoint as `A`
runs over `N`'s residue class mod `2`, so the least `t₁` whose interval has
already started is the one that works. -/
lemma exists_tiling {N M : ℤ} (hN : 4 ≤ N) (hM : M ^ 2 ≤ 1) :
    ∃ t1 : ℤ, 1 ≤ t1 ∧ 2 * t1 + 2 ≤ N ∧
      (N - 2 * t1 - 2) ^ 2 ≤ N ^ 2 + M ^ 2 - (N - 2 * t1) ^ 2 ∧
      N ^ 2 + M ^ 2 - (N - 2 * t1) ^ 2 ≤ (N - 2 * t1 + 2) ^ 2 := by
  classical
  have hS : 16 ≤ N ^ 2 + M ^ 2 := by nlinarith
  -- the predicate "the interval of `A = N − 2j` has already started"
  have hex : ∃ j : ℕ, 2 * (N - 2 * (j : ℤ)) ^ 2 - 4 * (N - 2 * (j : ℤ)) + 4
      ≤ N ^ 2 + M ^ 2 := by
    refine ⟨(N / 2).toNat, ?_⟩
    have h : (((N / 2).toNat : ℕ) : ℤ) = N / 2 := Int.toNat_of_nonneg (by omega)
    rw [h]
    have h2 : N - 2 * (N / 2) = 0 ∨ N - 2 * (N / 2) = 1 := by omega
    rcases h2 with h2 | h2 <;> rw [h2] <;> nlinarith
  set j0 := Nat.find hex with hj0def
  have hspec : 2 * (N - 2 * (j0 : ℤ)) ^ 2 - 4 * (N - 2 * (j0 : ℤ)) + 4 ≤ N ^ 2 + M ^ 2 :=
    Nat.find_spec hex
  -- `j0 ≥ 1`: at `A = N` the interval has not started, since `(N−2)² > 1 ≥ M²`
  have hj0pos : 1 ≤ j0 := by
    rcases Nat.eq_zero_or_pos j0 with h | h
    · rw [h] at hspec
      norm_num at hspec
      nlinarith
    · omega
  -- minimality: at `A + 2` the interval has not started yet
  have hprev : ¬ (2 * (N - 2 * ((j0 - 1 : ℕ) : ℤ)) ^ 2
      - 4 * (N - 2 * ((j0 - 1 : ℕ) : ℤ)) + 4 ≤ N ^ 2 + M ^ 2) :=
    Nat.find_min hex (by omega)
  have hcast : (((j0 - 1 : ℕ) : ℕ) : ℤ) = (j0 : ℤ) - 1 := by
    have : (1 : ℕ) ≤ j0 := hj0pos
    push_cast [Nat.cast_sub this]
    ring
  rw [hcast] at hprev
  -- the interval of `A + 2` has not started: `N² + M² ≤ A² + (A+2)²`
  have hSle : N ^ 2 + M ^ 2 ≤ (N - 2 * (j0 : ℤ)) ^ 2 + (N - 2 * (j0 : ℤ) + 2) ^ 2 := by
    have h := not_le.mp hprev
    nlinarith [h]
  -- `A ≥ 0` from minimality, hence `A ≥ 2` since the interval reaches past `16`
  have hle : j0 ≤ (N / 2).toNat := Nat.find_min' hex (by
    have h : (((N / 2).toNat : ℕ) : ℤ) = N / 2 := Int.toNat_of_nonneg (by omega)
    rw [h]
    have h2 : N - 2 * (N / 2) = 0 ∨ N - 2 * (N / 2) = 1 := by omega
    rcases h2 with h2 | h2 <;> rw [h2] <;> nlinarith)
  have hAnn : 0 ≤ N - 2 * (j0 : ℤ) := by
    have h : (((N / 2).toNat : ℕ) : ℤ) = N / 2 := Int.toNat_of_nonneg (by omega)
    have : (j0 : ℤ) ≤ N / 2 := by
      rw [← h]
      exact_mod_cast hle
    omega
  -- `A ≥ 2`: `A ≤ 1` would cap the interval below `16 ≤ N² + M²`
  have hA2 : 2 ≤ N - 2 * (j0 : ℤ) := by
    rcases (by omega : N - 2 * (j0 : ℤ) ≤ 1 ∨ 2 ≤ N - 2 * (j0 : ℤ)) with h | h
    · exfalso
      have hA01 : N - 2 * (j0 : ℤ) = 0 ∨ N - 2 * (j0 : ℤ) = 1 := by omega
      rcases hA01 with h' | h' <;> rw [h'] at hSle <;> nlinarith [hS]
    · exact h
  exact ⟨(j0 : ℤ), by exact_mod_cast hj0pos, by omega, by nlinarith, by nlinarith⟩

/-! ## The certificate -/

/-- The symmetric five-node rounding `{0, t₁, t₂, N − t₁, N}`. -/
def fourNodes (N t1 t2 : ℤ) : ℕ → ℤ := fun i =>
  if i = 0 then 0 else if i = 1 then t1 else if i = 2 then t2
    else if i = 3 then N - t1 else N

@[simp] lemma fourNodes_zero (N t1 t2 : ℤ) : fourNodes N t1 t2 0 = 0 := rfl
@[simp] lemma fourNodes_one (N t1 t2 : ℤ) : fourNodes N t1 t2 1 = t1 := rfl
@[simp] lemma fourNodes_two (N t1 t2 : ℤ) : fourNodes N t1 t2 2 = t2 := rfl
@[simp] lemma fourNodes_three (N t1 t2 : ℤ) : fourNodes N t1 t2 3 = N - t1 := rfl
@[simp] lemma fourNodes_four (N t1 t2 : ℤ) : fourNodes N t1 t2 4 = N := rfl

/-- **`prop:dfour`, certificate half.**  A symmetric rounding whose doubled
outer offset `A = N − 2t₁` satisfies the tiling condition certifies:
`|D_P(z)| ≤ 1` at every integer `z ∈ [0, N]`. -/
theorem four_certifies {N t1 t2 : ℤ} (ht1 : 1 ≤ t1) (hA2 : 2 * t1 + 2 ≤ N)
    (ht12 : t1 < t2) (ht23 : t2 < N - t1) (hM : (2 * t2 - N) ^ 2 ≤ 1)
    (hlo : (N - 2 * t1 - 2) ^ 2 ≤ N ^ 2 + (2 * t2 - N) ^ 2 - (N - 2 * t1) ^ 2)
    (hhi : N ^ 2 + (2 * t2 - N) ^ 2 - (N - 2 * t1) ^ 2 ≤ (N - 2 * t1 + 2) ^ 2) :
    ∀ z : ℤ, 0 ≤ z → z ≤ N →
      |(DP 4 (fun i => ((fourNodes N t1 t2 i : ℤ) : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1 := by
  -- the doubled offsets, as integers and as reals
  set A : ℤ := N - 2 * t1 with hAdef
  set M : ℤ := 2 * t2 - N with hMdef
  set B : ℤ := N ^ 2 + M ^ 2 - A ^ 2 with hBdef
  have hA2' : 2 ≤ A := by omega
  have hAN : A ≤ N - 2 := by omega
  have hM1 : -1 ≤ M ∧ M ≤ 1 := by constructor <;> nlinarith
  -- the normalising constant `κ > 0`
  have hNA : (0 : ℝ) < ((N : ℝ) ^ 2 - (A : ℝ) ^ 2) := by
    have h1 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2'
    have h2 : (A : ℝ) ≤ (N : ℝ) - 2 := by exact_mod_cast hAN
    nlinarith
  have hAM : (0 : ℝ) < ((A : ℝ) ^ 2 - (M : ℝ) ^ 2) := by
    have h1 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2'
    have h2 : (-1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1.1
    have h3 : (M : ℝ) ≤ 1 := by exact_mod_cast hM1.2
    nlinarith
  set κ : ℝ :=
    2 / (((N : ℝ) ^ 2 - (A : ℝ) ^ 2) * ((A : ℝ) ^ 2 - (M : ℝ) ^ 2)) with hκdef
  have hκpos : 0 < κ := by
    rw [hκdef]
    positivity
  have hκ : κ * (((N : ℝ) ^ 2 - (A : ℝ) ^ 2) * ((A : ℝ) ^ 2 - (M : ℝ) ^ 2)) = 2 := by
    rw [hκdef]
    field_simp
  -- the interpolant is the centred quartic
  have hadj : ∀ i, i < 4 → ((fourNodes N t1 t2 i : ℤ) : ℝ)
      < ((fourNodes N t1 t2 (i + 1) : ℤ) : ℝ) := by
    have hZ : ∀ i, i < 4 → fourNodes N t1 t2 i < fourNodes N t1 t2 (i + 1) := by
      intro i hi
      interval_cases i <;>
        simp only [Nat.reduceAdd, fourNodes_zero, fourNodes_one, fourNodes_two,
          fourNodes_three, fourNodes_four] <;> omega
    intro i hi
    exact_mod_cast hZ i hi
  have hval : ∀ k, k ≤ 4 →
      (Dfour (N : ℝ) (M : ℝ) κ).eval ((fourNodes N t1 t2 k : ℤ) : ℝ)
        = (-1 : ℝ) ^ (4 + k) := by
    intro k hk
    interval_cases k
    · rw [fourNodes_zero, Dfour_eval]
      have h : (2 * (((0 : ℤ) : ℤ) : ℝ) - (N : ℝ)) ^ 2 - (N : ℝ) ^ 2 = 0 := by
        push_cast; ring
      rw [h]
      norm_num
    · rw [fourNodes_one, Dfour_eval]
      have hu : 2 * ((t1 : ℤ) : ℝ) - (N : ℝ) = -(A : ℝ) := by
        rw [hAdef]; push_cast; ring
      rw [hu]
      norm_num
      linear_combination -hκ
    · rw [fourNodes_two, Dfour_eval]
      have hu : 2 * ((t2 : ℤ) : ℝ) - (N : ℝ) = (M : ℝ) := by
        rw [hMdef]; push_cast; ring
      rw [hu]
      norm_num
    · rw [fourNodes_three, Dfour_eval]
      have hu : 2 * (((N - t1 : ℤ)) : ℝ) - (N : ℝ) = (A : ℝ) := by
        rw [hAdef]; push_cast; ring
      rw [hu]
      norm_num
      linear_combination -hκ
    · rw [fourNodes_four, Dfour_eval]
      have h : (2 * ((N : ℤ) : ℝ) - (N : ℝ)) ^ 2 - (N : ℝ) ^ 2 = 0 := by ring
      rw [h]
      norm_num
  have hDP : DP 4 (fun i => ((fourNodes N t1 t2 i : ℤ) : ℝ)) = Dfour (N : ℝ) (M : ℝ) κ :=
    DP_eq_of_natDegree_of_eval hadj (Dfour_natDegree_le _ _ _) hval
  -- the grid bounds
  intro z hz0 hzN
  rw [hDP, Dfour_eval]
  have hu : 2 * ((z : ℤ) : ℝ) - (N : ℝ) = ((2 * z - N : ℤ) : ℝ) := by push_cast; ring
  rw [hu]
  set u : ℤ := 2 * z - N with hudef
  -- `M² ≤ u² ≤ N²` gives the upper bound
  have hupZ : u ^ 2 ≤ N ^ 2 := by nlinarith
  have hcentZ : M ^ 2 ≤ u ^ 2 := sq_le_sq_of_centre hM (z - t2) (by omega)
  have hup : ((u : ℤ) : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by exact_mod_cast hupZ
  have hcent : (M : ℝ) ^ 2 ≤ ((u : ℤ) : ℝ) ^ 2 := by exact_mod_cast hcentZ
  -- the tiling condition gives the lower bound
  have hsepZ : 0 ≤ (u ^ 2 - A ^ 2) * (u ^ 2 - B) :=
    sq_prod_nonneg_of_parity hA2' (z + t1 - N) (by omega) (by omega) (by omega)
  have hsep : 0 ≤ (((u : ℤ) : ℝ) ^ 2 - (A : ℝ) ^ 2)
      * (((u : ℤ) : ℝ) ^ 2 - (B : ℝ)) := by
    exact_mod_cast hsepZ
  have hBr : (B : ℝ) = (N : ℝ) ^ 2 + (M : ℝ) ^ 2 - (A : ℝ) ^ 2 := by
    rw [hBdef]; push_cast; ring
  rw [abs_le]
  constructor
  · rw [Dfour_eval_alt hBr hκ]
    nlinarith [mul_nonneg hκpos.le hsep]
  · have hnn : (0 : ℝ) ≤ -((((u : ℤ) : ℝ) ^ 2 - (N : ℝ) ^ 2)
        * (((u : ℤ) : ℝ) ^ 2 - (M : ℝ) ^ 2)) := by
      nlinarith
    nlinarith [mul_nonneg hκpos.le hnn]

/-! ## The Chebyshev targets -/

/-- **The tiling puts `A` within `2` of `N/√2`.**  Both halves of the tiling
condition are quadratic squeezes: `(A−1)² < R²` on one side and
`R² ≤ (A+1)² + 1` on the other, with `R = N√2/2`. -/
lemma abs_sub_sqrt_lt {N M A : ℤ} (hN : 4 ≤ N) (hM : M ^ 2 ≤ 1) (hA : 2 ≤ A)
    (hlo : (A - 2) ^ 2 ≤ N ^ 2 + M ^ 2 - A ^ 2)
    (hhi : N ^ 2 + M ^ 2 - A ^ 2 ≤ (A + 2) ^ 2) :
    |(A : ℝ) - Real.sqrt 2 * (N : ℝ) / 2| < 2 := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt h2
  have hs0 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith
  set R : ℝ := Real.sqrt 2 * (N : ℝ) / 2 with hRdef
  have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hAr : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hMr : (M : ℝ) ^ 2 ≤ 1 := by exact_mod_cast hM
  have hR2 : R ^ 2 = (N : ℝ) ^ 2 / 2 := by
    rw [hRdef, div_pow, mul_pow, hs]
    ring
  have hRpos : 2 < R := by
    rw [hRdef]
    nlinarith
  have hlor : ((A : ℝ) - 2) ^ 2 ≤ (N : ℝ) ^ 2 + (M : ℝ) ^ 2 - (A : ℝ) ^ 2 := by
    exact_mod_cast hlo
  have hhir : (N : ℝ) ^ 2 + (M : ℝ) ^ 2 - (A : ℝ) ^ 2 ≤ ((A : ℝ) + 2) ^ 2 := by
    exact_mod_cast hhi
  rw [abs_lt]
  constructor
  · -- `R − 2 < A`: otherwise `(A+1)² ≤ (R−1)²` forces `R ≤ 1`
    rcases le_or_gt ((A : ℝ) + 1) (R - 1) with hle | hlt
    · exfalso
      have h1 : ((A : ℝ) + 1) ^ 2 ≤ (R - 1) ^ 2 := by nlinarith
      nlinarith
    · linarith
  · -- `A < R + 2`: in fact `A − 1 < R`, since `(A−1)² < R²`
    have h1 : ((A : ℝ) - 1) ^ 2 < R ^ 2 := by nlinarith
    nlinarith

/-! ## The main theorem -/

/-- **`prop:dfour`, full form.**  `conj:rounding` holds in full at `d = 4`:
for every `n ≥ 5` some floor/ceil rounding of the Chebyshev targets
certifies, `g_P` is the unique best degree-`4` approximation of `OR_n`, and
`α_4(OR_n) = 2/(1 + B_P)` exactly. -/
theorem four_conjecture_full {n : ℕ} (hn : 5 ≤ n) : CertifiedOptimalRounding n 4 := by
  have hN4 : (4 : ℤ) ≤ (n : ℤ) - 1 := by
    have : (5 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    omega
  set N : ℤ := (n : ℤ) - 1 with hNdef
  -- the central node and its doubled offset `M ∈ {0, 1}`
  set t2 : ℤ := (N + 1) / 2 with ht2def
  have hM01 : 2 * t2 - N = 0 ∨ 2 * t2 - N = 1 := by omega
  have hM : (2 * t2 - N) ^ 2 ≤ 1 := by rcases hM01 with h | h <;> rw [h] <;> norm_num
  -- the outer node from the tiling
  obtain ⟨t1, ht1, hA2, hlo, hhi⟩ := exists_tiling hN4 hM
  have ht12 : t1 < t2 := by omega
  have ht23 : t2 < N - t1 := by omega
  -- the nodes are roundings of the Chebyshev targets
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2 : Real.sqrt 2 ≤ 2 := by nlinarith
  have hNr : ((N : ℤ) : ℝ) = (n : ℝ) - 1 := by rw [hNdef]; push_cast; ring
  -- `sin²(π/8) = (2−√2)/4`, `sin²(π/4) = 1/2`, `sin²(3π/8) = (2+√2)/4`
  have hsin1 : Real.sin (Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 := by
    rw [Real.sin_pi_div_eight, div_pow, Real.sq_sqrt (by nlinarith)]
    norm_num
  have hsin2 : Real.sin (2 * Real.pi / 8) ^ 2 = 1 / 2 := by
    rw [show 2 * Real.pi / 8 = Real.pi / 4 from by ring, Real.sin_pi_div_four, div_pow, hsqrt2]
    norm_num
  have hsin3 : Real.sin (3 * Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
    rw [show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 from by ring, Real.sin_pi_div_two_sub,
      Real.cos_pi_div_eight, div_pow, Real.sq_sqrt (by nlinarith)]
    norm_num
  -- the outer squeeze
  have hAsq := abs_sub_sqrt_lt hN4 hM (by omega : (2 : ℤ) ≤ N - 2 * t1)
    (by omega) (by omega)
  have ht1r : |((t1 : ℤ) : ℝ) - ((N : ℤ) : ℝ) * ((2 - Real.sqrt 2) / 4)| < 1 := by
    rw [abs_lt] at hAsq ⊢
    have hcast : (((N - 2 * t1 : ℤ)) : ℝ) = ((N : ℤ) : ℝ) - 2 * ((t1 : ℤ) : ℝ) := by
      push_cast; ring
    rw [hcast] at hAsq
    constructor <;> nlinarith [hAsq.1, hAsq.2]
  refine full_of_certifying_rounding (d := 4) (tz := fourNodes N t1 t2)
    (fun i hi => ?_) rfl ?_ (fun k hk0 hk4 => ?_) ?_
  · -- strictly increasing
    interval_cases i <;> simp <;> omega
  · -- right endpoint
    simp [hNdef]
  · -- floor/ceil roundings of the Chebyshev targets
    have hpi : ∀ k : ℕ,
        ((k : ℝ) * Real.pi / (2 * ((4 : ℕ) : ℝ))) = (k : ℝ) * Real.pi / 8 := by
      intro k; push_cast; ring
    have harg1 : ((1 : ℕ) : ℝ) * Real.pi / 8 = Real.pi / 8 := by push_cast; ring
    have harg2 : ((2 : ℕ) : ℝ) * Real.pi / 8 = 2 * Real.pi / 8 := by push_cast; ring
    have harg3 : ((3 : ℕ) : ℝ) * Real.pi / 8 = 3 * Real.pi / 8 := by push_cast; ring
    interval_cases k
    · rw [fourNodes_one, hpi 1]
      refine round_of_abs_lt_one ?_
      rw [harg1, hsin1, ← hNr]
      exact ht1r
    · rw [fourNodes_two, hpi 2]
      refine round_of_abs_lt_one ?_
      rw [harg2, hsin2, ← hNr]
      rw [abs_lt]
      constructor <;> [skip; skip] <;>
        · have h : ((t2 : ℤ) : ℝ) * 2 - ((N : ℤ) : ℝ) = (((2 * t2 - N : ℤ)) : ℝ) := by
            push_cast; ring
          rcases hM01 with hc | hc <;>
            · have := congrArg (fun x : ℤ => ((x : ℤ) : ℝ)) hc
              push_cast at this
              linarith
    · rw [fourNodes_three, hpi 3]
      refine round_of_abs_lt_one ?_
      rw [harg3, hsin3, ← hNr]
      have hcast : (((N - t1 : ℤ)) : ℝ) = ((N : ℤ) : ℝ) - ((t1 : ℤ) : ℝ) := by
        push_cast; ring
      rw [hcast, abs_lt] at *
      constructor <;> nlinarith [ht1r.1, ht1r.2]
  · -- the certificate
    intro z hz0 hzN
    exact four_certifies ht1 hA2 ht12 ht23 hM (by omega) (by omega) z hz0 (by omega)

/-- **`prop:dfour`, value form**: `RoundingConjectureValue n 4` for every
`n ≥ 5`. -/
theorem four_conjecture {n : ℕ} (hn : 5 ≤ n) : RoundingConjectureValue n 4 :=
  full_imp_value (four_conjecture_full hn)

/-! ## The nearest rounding (`cor:dfournearest`) -/

/-- The outer target `N(2−√2)/4 = N sin²(π/8)` is irrational for `N ≠ 0`. -/
lemma target_irrational {N : ℤ} (hN : N ≠ 0) :
    Irrational ((N : ℝ) * (2 - Real.sqrt 2) / 4) := by
  have h1 : Irrational ((N : ℝ) * Real.sqrt 2) := irrational_sqrt_two.intCast_mul hN
  have h2 : Irrational ((N : ℝ) * Real.sqrt 2 / 4) :=
    h1.div_intCast (by norm_num : (4 : ℤ) ≠ 0)
  have h3 : Irrational (((N : ℚ) / 2 : ℚ) - (N : ℝ) * Real.sqrt 2 / 4) :=
    h2.ratCast_sub (q := ((N : ℚ) / 2))
  convert h3 using 1
  push_cast
  ring

/-- Hence the outer target is never a half-integer: the nearest rounding is
unambiguous, and — since the targets are symmetric about `N/2` — symmetric. -/
lemma target_ne_half {N : ℤ} (hN : N ≠ 0) (k : ℤ) :
    (N : ℝ) * (2 - Real.sqrt 2) / 4 ≠ (k : ℝ) + 1 / 2 := by
  intro hk
  have h := target_irrational hN
  rw [hk] at h
  exact (Rat.not_irrational ((k : ℚ) + 1 / 2)) (by convert h using 1; push_cast; ring)

/-- **`cor:dfournearest`, the arithmetic core.**  If the doubled outer offset
`A` is within `1` of `R = N/√2` — which is what nearest rounding gives — then
the tiling condition holds.  The certifying window for `A` is `[C*−1, C*+1]`
with `C*² = (N²+M²)/2 − 1 < R²`, so only its upper end can fail, and failure
would put `2(A−1)²` strictly between two consecutive integers: strictly above
`N²+M²−2` and strictly below `N²`.  For `M² = 1` that window is empty
outright; for `M = 0` (so `N` even) it would need an odd value `N²−1` for the
even number `2(A−1)²`. -/
lemma nearest_tiling {N M A : ℤ} (hN : 4 ≤ N) (hM : M ^ 2 ≤ 1) (c : ℤ) (hc : N - M = 2 * c)
    (hnear : |(A : ℝ) - Real.sqrt 2 * (N : ℝ) / 2| < 1) :
    2 ≤ A ∧ (A - 2) ^ 2 ≤ N ^ 2 + M ^ 2 - A ^ 2 ∧
      N ^ 2 + M ^ 2 - A ^ 2 ≤ (A + 2) ^ 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith
  have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set R : ℝ := Real.sqrt 2 * (N : ℝ) / 2 with hRdef
  have hR2 : R ^ 2 = (N : ℝ) ^ 2 / 2 := by rw [hRdef, div_pow, mul_pow, hs]; ring
  have hRpos : 2 < R := by rw [hRdef]; nlinarith
  rw [abs_lt] at hnear
  -- `A ≥ 2`, since `A > R − 1 > 1`
  have hA2 : 2 ≤ A := by
    have h : (1 : ℝ) < (A : ℝ) := by linarith [hnear.1]
    have : (1 : ℤ) < A := by exact_mod_cast h
    omega
  have hAr : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
  refine ⟨hA2, ?_, ?_⟩
  · -- the delicate half: `2(A−1)² ≤ N² + M² − 2`
    have hltR : ((A : ℝ) - 1) ^ 2 < R ^ 2 := by nlinarith [hnear.2]
    have hZ : 2 * (A - 1) ^ 2 ≤ N ^ 2 - 1 := by
      have h : 2 * ((A : ℝ) - 1) ^ 2 < (N : ℝ) ^ 2 := by rw [hR2] at hltR; linarith
      have h' : 2 * (A - 1) ^ 2 < N ^ 2 := by exact_mod_cast h
      omega
    have hMc : M = -1 ∨ M = 0 ∨ M = 1 := by
      have h1 : -1 ≤ M := by nlinarith
      have h2 : M ≤ 1 := by nlinarith
      omega
    -- `M² = 1` closes immediately; `M = 0` forces `N` even, and parity does it
    rcases hMc with h | h | h
    · subst h; nlinarith
    · subst h
      -- `N` is even, so the odd value `N² − 1` is out of reach for `2(A−1)²`
      have key : 2 * (A - 1) ^ 2 ≤ N ^ 2 - 2 := by
        obtain ⟨X, hX⟩ : ∃ X : ℤ, (A - 1) ^ 2 = X := ⟨_, rfl⟩
        obtain ⟨Y, hY⟩ : ∃ Y : ℤ, N ^ 2 = 4 * Y :=
          ⟨c ^ 2, by rw [show N = 2 * c from by omega]; ring⟩
        rw [hX, hY] at hZ ⊢
        omega
      nlinarith [key]
    · subst h; nlinarith
  · -- the easy half: `A + 1 > R` gives `N² + M² ≤ 2(A+1)² + 2`
    have hgtR : R ^ 2 < ((A : ℝ) + 1) ^ 2 := by nlinarith [hnear.1]
    have hZ : N ^ 2 ≤ 2 * (A + 1) ^ 2 := by
      have h : (N : ℝ) ^ 2 < 2 * ((A : ℝ) + 1) ^ 2 := by rw [hR2] at hgtR; linarith
      have h' : N ^ 2 < 2 * (A + 1) ^ 2 := by exact_mod_cast h
      omega
    nlinarith

/-- `round` of the reflected target is the reflection of `round`: this is why
the nearest rounding is symmetric (`t₃ = N − t₁`). -/
lemma round_sub_of_ne_half {N : ℤ} {x : ℝ} (hx : ∀ k : ℤ, x ≠ (k : ℝ) + 1 / 2) :
    round ((N : ℝ) - x) = N - round x := by
  have hlt : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hle : ((⌊x + 1 / 2⌋ : ℤ) : ℝ) ≤ x + 1 / 2 := Int.floor_le _
  have hne : ((⌊x + 1 / 2⌋ : ℤ) : ℝ) ≠ x + 1 / 2 := by
    intro h
    exact hx (⌊x + 1 / 2⌋ - 1) (by push_cast; linarith)
  have hlt' : ((⌊x + 1 / 2⌋ : ℤ) : ℝ) < x + 1 / 2 := lt_of_le_of_ne hle hne
  rw [round_eq, round_eq]
  rw [Int.floor_eq_iff]
  constructor
  · push_cast
    linarith
  · push_cast
    linarith

/-- **The nearest rounding at `d = 4` is the symmetric rounding satisfying the
tiling condition.**  Its nodes are `{0, t₁, t₂, N − t₁, N}` with
`t₁ = round(N(2−√2)/4)` and `t₂ = ⌊(N+1)/2⌋`; symmetry of the outer pair is
the irrationality of the target, and the tiling condition is
`nearest_tiling`. -/
lemma nearest_rounding_data {N : ℤ} (hN : 4 ≤ N) :
    ∃ t1 t2 : ℤ, (1 ≤ t1 ∧ 2 * t1 + 2 ≤ N ∧ t1 < t2 ∧ t2 < N - t1) ∧
      (2 * t2 - N) ^ 2 ≤ 1 ∧
      (N - 2 * t1 - 2) ^ 2 ≤ N ^ 2 + (2 * t2 - N) ^ 2 - (N - 2 * t1) ^ 2 ∧
      N ^ 2 + (2 * t2 - N) ^ 2 - (N - 2 * t1) ^ 2 ≤ (N - 2 * t1 + 2) ^ 2 ∧
      ∀ i : ℕ, i ≤ 4 →
        round ((N : ℝ) * Real.sin ((i : ℝ) * Real.pi / 8) ^ 2) = fourNodes N t1 t2 i := by
  have hN0 : N ≠ 0 := by omega
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2 : Real.sqrt 2 ≤ 2 := by nlinarith
  -- the five targets
  have hsin0 : Real.sin (((0 : ℕ) : ℝ) * Real.pi / 8) ^ 2 = 0 := by norm_num
  have hsin1 : Real.sin (((1 : ℕ) : ℝ) * Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 := by
    rw [show ((1 : ℕ) : ℝ) * Real.pi / 8 = Real.pi / 8 from by push_cast; ring,
      Real.sin_pi_div_eight, div_pow, Real.sq_sqrt (by nlinarith)]
    norm_num
  have hsin2 : Real.sin (((2 : ℕ) : ℝ) * Real.pi / 8) ^ 2 = 1 / 2 := by
    rw [show ((2 : ℕ) : ℝ) * Real.pi / 8 = Real.pi / 4 from by push_cast; ring,
      Real.sin_pi_div_four, div_pow, hsqrt2]
    norm_num
  have hsin3 : Real.sin (((3 : ℕ) : ℝ) * Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
    rw [show ((3 : ℕ) : ℝ) * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 from by push_cast; ring,
      Real.sin_pi_div_two_sub, Real.cos_pi_div_eight, div_pow, Real.sq_sqrt (by nlinarith)]
    norm_num
  have hsin4 : Real.sin (((4 : ℕ) : ℝ) * Real.pi / 8) ^ 2 = 1 := by
    rw [show ((4 : ℕ) : ℝ) * Real.pi / 8 = Real.pi / 2 from by push_cast; ring]
    norm_num
  -- the nearest nodes
  set t1 : ℤ := round ((N : ℝ) * (2 - Real.sqrt 2) / 4) with ht1def
  set t2 : ℤ := (N + 1) / 2 with ht2def
  have hround1 : round ((N : ℝ) * ((2 - Real.sqrt 2) / 4)) = t1 := by
    rw [ht1def, show (N : ℝ) * ((2 - Real.sqrt 2) / 4) = (N : ℝ) * (2 - Real.sqrt 2) / 4
      from by ring]
  have hround2 : round ((N : ℝ) * (1 / 2)) = t2 := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, N = 2 * m ∨ N = 2 * m + 1 := ⟨N / 2, by omega⟩
    rcases hm with hm | hm
    · rw [show (N : ℝ) * (1 / 2) = ((m : ℤ) : ℝ) from by rw [hm]; push_cast; ring,
        round_intCast, ht2def]
      omega
    · rw [show (N : ℝ) * (1 / 2) = ((m : ℤ) : ℝ) + 1 / 2 from by rw [hm]; push_cast; ring,
        round_eq,
        show ((m : ℤ) : ℝ) + 1 / 2 + 1 / 2 = ((m + 1 : ℤ) : ℝ) from by push_cast; ring,
        Int.floor_intCast, ht2def]
      omega
  have hround3 : round ((N : ℝ) * ((2 + Real.sqrt 2) / 4)) = N - t1 := by
    rw [show (N : ℝ) * ((2 + Real.sqrt 2) / 4)
      = (N : ℝ) - (N : ℝ) * (2 - Real.sqrt 2) / 4 from by ring]
    exact round_sub_of_ne_half (target_ne_half hN0)
  have hround4 : round ((N : ℝ) * 1) = N := by rw [mul_one, round_intCast]
  have hround0 : round ((N : ℝ) * 0) = 0 := by rw [mul_zero, round_zero]
  -- the nearest rounding is the symmetric rounding `{0, t₁, t₂, N − t₁, N}`
  have hnodes : ∀ i : ℕ, i ≤ 4 →
      round ((N : ℝ) * Real.sin ((i : ℝ) * Real.pi / 8) ^ 2) = fourNodes N t1 t2 i := by
    intro i hi4
    interval_cases i
    · rw [hsin0, hround0, fourNodes_zero]
    · rw [hsin1, hround1, fourNodes_one]
    · rw [hsin2, hround2, fourNodes_two]
    · rw [hsin3, hround3, fourNodes_three]
    · rw [hsin4, hround4, fourNodes_four]
  -- nearest rounding lands within `1/2` of its target, strictly
  have habs : |(N : ℝ) * (2 - Real.sqrt 2) / 4 - (t1 : ℝ)| < 1 / 2 := by
    have hle : |(N : ℝ) * (2 - Real.sqrt 2) / 4 - (t1 : ℝ)| ≤ 1 / 2 := by
      rw [ht1def]; exact abs_sub_round _
    refine lt_of_le_of_ne hle ?_
    intro heq
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp heq with h | h
    · exact target_ne_half hN0 t1 (by linarith)
    · exact target_ne_half hN0 (t1 - 1) (by push_cast; linarith)
  -- so the doubled offset is within `1` of `R`, and the tiling condition holds
  have hnear : |((N - 2 * t1 : ℤ) : ℝ) - Real.sqrt 2 * (N : ℝ) / 2| < 1 := by
    have hrw : ((N - 2 * t1 : ℤ) : ℝ) - Real.sqrt 2 * (N : ℝ) / 2
        = 2 * ((N : ℝ) * (2 - Real.sqrt 2) / 4 - (t1 : ℝ)) := by push_cast; ring
    rw [hrw, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hM01 : 2 * t2 - N = 0 ∨ 2 * t2 - N = 1 := by omega
  have hM : (2 * t2 - N) ^ 2 ≤ 1 := by rcases hM01 with h | h <;> rw [h] <;> norm_num
  obtain ⟨hA2, hlo, hhi⟩ := nearest_tiling hN hM (N - t2) (by omega) hnear
  -- the outer node is positive: `2t₁ > N − R − 1 ≥ N/4 − 1 ≥ 0`
  have ht1pos : 1 ≤ t1 := by
    have hs15 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
    have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [abs_lt] at hnear
    have h : (0 : ℝ) < (t1 : ℝ) := by
      have h2 := hnear.2
      push_cast at h2
      nlinarith
    have : (0 : ℤ) < t1 := by exact_mod_cast h
    omega
  exact ⟨t1, t2, ⟨ht1pos, by omega, by omega, by omega⟩, hM, hlo, hhi, hnodes⟩

/-- **`cor:dfournearest`.**  At `d = 4` the *nearest* rounding of the Chebyshev
targets certifies, at every `N ≥ 4`: no repair is ever needed — in contrast
with `d = 5`, where nearest already fails at `(n, d) = (90, 5)`
(`nearest_rounding_fails` in `Example90.lean`). -/
theorem four_nearest_certifies {N : ℤ} (hN : 4 ≤ N) :
    ∀ z : ℤ, 0 ≤ z → z ≤ N →
      |(DP 4 (fun i =>
        ((round ((N : ℝ) * Real.sin (i * Real.pi / 8) ^ 2) : ℤ) : ℝ))).eval
          ((z : ℤ) : ℝ)| ≤ 1 := by
  obtain ⟨t1, t2, ⟨h1, h2, h3, h4⟩, hM, hlo, hhi, hnodes⟩ := nearest_rounding_data hN
  have hcongr : DP 4 (fun i => ((round ((N : ℝ) * Real.sin (i * Real.pi / 8) ^ 2) : ℤ) : ℝ))
      = DP 4 (fun i => ((fourNodes N t1 t2 i : ℤ) : ℝ)) := by
    refine DP_congr fun i hi => ?_
    have hi4 : i ≤ 4 := by have := Finset.mem_range.mp hi; omega
    rw [hnodes i hi4]
  rw [hcongr]
  exact four_certifies h1 h2 h3 h4 hM hlo hhi

/-- **`cor:dfournearest`, value form: nearest-integer rounding is exactly
optimal at `d = 4` for all `n`.**  For every `n ≥ 5`, the nearest rounding `P`
of the Chebyshev targets is an alternation set realising the optimum: no
degree-`4` polynomial approximates `OR_n` better than `2/(1 + B_P)`, and one
achieves it. -/
theorem four_nearest_optimal {n : ℕ} (hn : 5 ≤ n) {t : ℕ → ℕ}
    (ht : ∀ k, k ≤ 4 →
      (t k : ℤ) = round (((n : ℝ) - 1) * Real.sin (k * Real.pi / 8) ^ 2)) :
    (∀ q : ℝ[X], q.natDegree ≤ 4 →
        ∃ z ∈ Finset.range (n + 1),
          2 / (1 + BP n (nodesP 4 t)) ≤ |ORu n z - q.eval (z : ℝ)|) ∧
    (∃ q : ℝ[X], q.natDegree ≤ 4 ∧
        ∀ z ∈ Finset.range (n + 1),
          |ORu n z - q.eval (z : ℝ)| ≤ 2 / (1 + BP n (nodesP 4 t))) := by
  have hN4 : (4 : ℤ) ≤ (n : ℤ) - 1 := by
    have : (5 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    omega
  have hNr : (((n : ℤ) - 1 : ℤ) : ℝ) = (n : ℝ) - 1 := by push_cast; ring
  obtain ⟨t1, t2, ⟨h1, h2, h3, h4⟩, hM, hlo, hhi, hnodes⟩ := nearest_rounding_data hN4
  -- the given nodes are the symmetric rounding
  have hteq : ∀ k, k ≤ 4 → (t k : ℤ) = fourNodes ((n : ℤ) - 1) t1 t2 k := by
    intro k hk
    rw [ht k hk, ← hNr, hnodes k hk]
  -- the five node values, with the indices already reduced
  have e0 := hteq 0 (by omega)
  have e1 := hteq 1 (by omega)
  have e2 := hteq 2 (by omega)
  have e3 := hteq 3 (by omega)
  have e4 := hteq 4 (by omega)
  simp only [fourNodes_zero, fourNodes_one, fourNodes_two, fourNodes_three,
    fourNodes_four] at e0 e1 e2 e3 e4
  have hadj : ∀ k, k < 4 → t k < t (k + 1) := by
    intro k hk
    interval_cases k <;> simp only [Nat.reduceAdd] <;> omega
  have htn : ∀ k, k ≤ 4 → t k < n := by
    intro k hk
    interval_cases k <;> omega
  -- the nodes certify
  have hcongr : DP 4 (fun i => ((t i : ℕ) : ℝ))
      = DP 4 (fun i => ((fourNodes ((n : ℤ) - 1) t1 t2 i : ℤ) : ℝ)) := by
    refine DP_congr fun i hi => ?_
    have hi4 : i ≤ 4 := by have := Finset.mem_range.mp hi; omega
    exact_mod_cast congrArg (fun m : ℤ => (m : ℝ)) (hteq i hi4)
  have hosc : ∀ z : ℕ, z < n →
      |(DP 4 (fun i => ((t i : ℕ) : ℝ))).eval ((z : ℕ) : ℝ)| ≤ 1 := by
    intro z hz
    rw [hcongr]
    have hz0 : (0 : ℤ) ≤ (z : ℤ) := Int.natCast_nonneg z
    have hzN : (z : ℤ) ≤ (n : ℤ) - 1 := by omega
    simpa using four_certifies h1 h2 h3 h4 hM hlo hhi (z : ℤ) hz0 hzN
  exact value_halves_of_certified hadj htn hosc

end ApproxDegOr
