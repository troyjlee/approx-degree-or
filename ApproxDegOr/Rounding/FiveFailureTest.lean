import ApproxDegOr.Rounding.FiveExistence
import ApproxDegOr.Rounding.FiveFailureOrbits

set_option linter.style.header false

/-! # The integer sign tests for the degree-five failure law -/

namespace ApproxDegOr.FiveFailure

private def lo (r : ℤ) := -2 + max 0 r
private def hi (r : ℤ) := 2 + min 0 r
private def ca (r : ℤ) := if r = 0 then (16 : ℤ) else if |r| = 2 then 8 else 10
private def cb (r : ℤ) := if r = 0 then (0 : ℤ) else if |r| = 2 then 8 else 6
private def sg (r : ℤ) := if 0 < r then (1 : ℤ) else if r < 0 then -1 else 0

private lemma sign_table {N A B r : ℤ} (hr : r = 2 * (A - B) - N) (hr0 : -3 ≤ r) (hr1 : r ≤ 3) :
    let xl := 4 * A - N - 2 * lo r
    let xu := 4 * A - N - 2 * hi r
    16 * Qtil N A B (-A + lo r) = -N * (xl ^ 2 - 5 * N ^ 2 + ca r) + sg r * cb r * xl ∧
    16 * Qtil N A B (-A + hi r) = -N * (xu ^ 2 - 5 * N ^ 2 + ca r) - sg r * cb r * xu := by
  dsimp only
  have he : N = 2 * (A - B) - r := by omega
  rw [he]
  interval_cases r <;> norm_num [lo, hi, ca, cb, sg, Qtil, Etil] <;> constructor <;> ring

private def Residue (N M : ℤ) : Prop :=
  (N % 2 = 1 → M % 16 = 12) ∧ (N % 4 = 2 → M % 32 = 16) ∧
    (N % 4 = 0 → M % 16 = 0)

private instance (N M : ℤ) : Decidable (Residue N M) := by unfold Residue; infer_instance

private lemma residue_table : ∀ x n : Fin 32,
    ((x.val : ℤ) % 8 = (3 * (n.val : ℤ) + 4) % 8 ∨
      (x.val : ℤ) % 8 = (5 * (n.val : ℤ) + 4) % 8) →
      Residue n.val (((x.val : ℤ) ^ 2 - 5 * (n.val : ℤ) ^ 2) % 32) := by decide +kernel

private lemma residue {N X : ℤ} (hc : X % 8 = (3 * N + 4) % 8 ∨ X % 8 = (5 * N + 4) % 8) :
    Residue N (X ^ 2 - 5 * N ^ 2) := by
  let f (z : ℤ) : Fin 32 := ⟨(z % 32).toNat, by omega⟩
  have hf (z : ℤ) : ((f z).val : ℤ) = z % 32 := Int.toNat_of_nonneg (by omega)
  have ht := residue_table (f X) (f N) (by simp only [hf]; omega)
  simp only [hf] at ht
  have hx : X ≡ X % 32 [ZMOD 32] := by simp [Int.ModEq]
  have hn : N ≡ N % 32 [ZMOD 32] := by simp [Int.ModEq]
  have he := (hx.pow 2).sub ((hn.pow 2).mul_left 5)
  change (X ^ 2 - 5 * N ^ 2) % 32 = _ at he
  unfold Residue at *
  omega

private def Bad (N M : ℤ) : Prop :=
  (N % 2 = 1 ∧ (M = -4 ∨ M = -20)) ∨ (N % 4 = 2 ∧ M = -16)

private lemma lower_sign {N r X M : ℤ} (hn : 0 < N) (hx : 0 < X) (hx' : 2 * X < 5 * N)
    (hm : 0 < M) (hres : Residue N M) (hr : (r + N) % 4 = 0) (h0 : -3 ≤ r) (h1 : r ≤ 3) :
    -N * (M + ca r) + sg r * cb r * X ≤ 0 := by
  unfold Residue at hres
  have weak := mul_nonneg hn.le hm.le
  interval_cases r <;> norm_num [sg, cb, ca] at * <;>
    first | nlinarith only [weak, hn, hx]
          | have hh : 12 ≤ M := by omega
            nlinarith only [mul_nonneg hn.le (sub_nonneg.mpr hh), hn, hx']


private lemma upper_sign {N r X M : ℤ} (hn : 0 < N) (hx : 19 * N < 10 * X) (hx' : 2 * X < 5 * N)
    (hm : M < 0) (hres : Residue N M) (hr : (r + N) % 4 = 0) (h0 : -3 ≤ r) (h1 : r ≤ 3) :
    -N * (M + ca r) - sg r * cb r * X < 0 ↔ 0 < r ∧ Bad N M := by
  unfold Residue at hres
  unfold Bad
  have weak := mul_nonpos_of_nonneg_of_nonpos hn.le hm.le
  interval_cases r <;> norm_num [sg, cb, ca] at * <;>
    first | have hh : M ≤ -16 := by omega
            nlinarith only [mul_nonpos_of_nonneg_of_nonpos hn.le (sub_nonpos.mpr hh), hn, hx]
          | nlinarith only [weak, hn, hx]
          | constructor
            · contrapose!
              intro h
              have hh : M ≤ -32 := by omega
              nlinarith only [mul_nonpos_of_nonneg_of_nonpos hn.le (sub_nonpos.mpr hh), hn, hx']
            · intro h
              have hh : -20 ≤ M := by omega
              nlinarith only [mul_nonneg hn.le (sub_nonneg.mpr hh), hn, hx]

/-- Nearest-node errors written in the coordinates of the norm form. -/
def Window (N U : ℤ) : Prop :=
  (U : ℝ) - 4 < (N : ℝ) * Real.sqrt 5 ∧ (N : ℝ) * Real.sqrt 5 < (U : ℝ) + 4

private lemma root_bounds : 2236 / 1000 ≤ Real.sqrt 5 ∧ Real.sqrt 5 ≤ 22361 / 10000 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have := Real.sqrt_nonneg 5
  constructor <;> nlinarith

private lemma root_sq (N : ℤ) : ((N : ℝ) * Real.sqrt 5) ^ 2 = 5 * (N : ℝ) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring

private lemma root_range {N : ℤ} (hn : 0 ≤ N) :
    2236 * (N : ℝ) / 1000 ≤ (N : ℝ) * Real.sqrt 5 ∧
    (N : ℝ) * Real.sqrt 5 ≤ 22361 * (N : ℝ) / 10000 := by
  have hp : (0 : ℝ) ≤ N := by exact_mod_cast hn
  obtain ⟨h, h'⟩ := root_bounds
  constructor <;> nlinarith only [mul_nonneg hp (sub_nonneg.mpr h),
    mul_nonneg hp (sub_nonneg.mpr h')]

private lemma narrow {N x : ℤ} (hn : 6 ≤ N) (h : NormPoint x N) :
    (N : ℝ) * Real.sqrt 5 - 2 < x ∧ (x : ℝ) < (N : ℝ) * Real.sqrt 5 := by
  obtain ⟨hx, _, _, ht⟩ := h
  have hm : -20 ≤ x ^ 2 - 5 * N ^ 2 ∧ x ^ 2 - 5 * N ^ 2 < 0 := by
    rcases ht with ⟨_, h|h⟩ | ⟨_, h⟩ <;> omega
  have hm' : (-20 : ℝ) ≤ (x : ℝ) ^ 2 - 5 * (N : ℝ) ^ 2 ∧ (x : ℝ) ^ 2 - 5 * (N : ℝ) ^ 2 < 0 := by exact_mod_cast hm
  have hn' : (6 : ℝ) ≤ N := by exact_mod_cast hn
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  obtain ⟨hl, _⟩ := root_range (N := N) (by omega)
  set S := (N : ℝ) * Real.sqrt 5
  have hs : S ^ 2 = 5 * (N : ℝ) ^ 2 := root_sq N
  change 2236 * (N : ℝ) / 1000 ≤ S at hl
  constructor
  · by_contra! hh
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ S - 2 + (x : ℝ) by linarith),
      hs, hm'.1, hl, hn']
  · by_contra! hh
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ (x : ℝ) + S by linarith),
      hs, hm'.2]

theorem norm_unique {N U x : ℤ} (hn : 6 ≤ N) (hw : Window N U) (hc : (U - 3 * N) % 8 = 0)
    (h : NormPoint x N) : x = U - 4 := by
  obtain ⟨ha, hb⟩ := narrow hn h
  have ht := h.2.2.1
  obtain ⟨hl, hu⟩ := hw
  have h1 : (U : ℝ) - 6 < x := by linarith
  have h2 : (x : ℝ) < U + 4 := by linarith
  have h1' : U - 6 < x := by exact_mod_cast h1
  have h2' : x < U + 4 := by exact_mod_cast h2
  omega


/-- On the positive half of the norm window, the sign of the inner test
determines failure. The other three inequalities then hold automatically
whenever the norm is outside the three exceptional classes. -/
theorem large_tests {N t u : ℤ} (hn : 32 ≤ N)
    (hw : Window N (3 * N - 8 * t)) (hw' : Window N (5 * N - 8 * u)) :
    let A := N - 2 * t
    let B := N - 2 * u
    (¬NormPoint (3 * N - 8 * t - 4) N → FiveCrit N A B) ∧
    (NormPoint (3 * N - 8 * t - 4) N → Qtil N A B (-A + 2) < 0) ∧
    1 ≤ t ∧ t < u ∧ 2 * u < N ∧ 0 < Etil N A B ∧ 2 * (-A - 2) ≤ A - B - N := by
  dsimp only
  set A := N - 2 * t with hA
  set B := N - 2 * u with hB
  set U := 3 * N - 8 * t with hU
  set V := 5 * N - 8 * u with hV
  set r := 2 * (A - B) - N with hr
  have huv : U - V = 2 * r := by omega
  have hc : (r + N) % 4 = 0 := by omega
  set S := (N : ℝ) * Real.sqrt 5 with hS
  obtain ⟨uL, uR⟩ := hw
  obtain ⟨vL, vR⟩ := hw'
  change (U : ℝ) - 4 < S at uL
  change S < (U : ℝ) + 4 at uR
  change (V : ℝ) - 4 < S at vL
  change S < (V : ℝ) + 4 at vR
  have du : (-8 : ℝ) < (U : ℝ) - V ∧ (U : ℝ) - V < 8 := by constructor <;> linarith
  have du' : -8 < U - V ∧ U - V < 8 := by exact_mod_cast du
  have hr0 : -3 ≤ r := by omega
  have hr1 : r ≤ 3 := by omega
  have he1 : |(A : ℝ) - (N : ℝ) * (1 + Real.sqrt 5) / 4| ≤ 2 := by
    rw [abs_le, hA]; rw [hU, hS] at uL uR; push_cast at * ; constructor <;> linarith
  have he2 : |(B : ℝ) - (N : ℝ) * (Real.sqrt 5 - 1) / 4| ≤ 2 := by
    rw [abs_le, hB]; rw [hV, hS] at vL vR; push_cast at * ; constructor <;> linarith
  obtain ⟨hb, hab, ha, hE, hvertex⟩ :=
    five_soft (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)) root_bounds.1 root_bounds.2
      (show 20 ≤ N by omega) he1 he2
  have hbn : A - B - N < 0 := by omega
  have hN' : (32 : ℝ) ≤ N := by exact_mod_cast hn
  obtain ⟨sL, sR⟩ := root_range (N := N) (by omega)
  change _ ≤ S at sL
  change S ≤ _ at sR
  have ha5 : 5 ≤ A := by
    have e : (U : ℝ) = 4 * (A : ℝ) - (N : ℝ) := by exact_mod_cast (show U = 4 * A - N by omega)
    have : (5 : ℝ) ≤ A := by linarith
    exact_mod_cast this
  set xl := 4 * A - N - 2 * lo r with hxl
  set xu := 4 * A - N - 2 * hi r with hxu
  have edges : (xl = U + 4 ∨ xl = V + 4) ∧ (xu = U - 4 ∨ xu = V - 4) ∧
      (S < (xl : ℝ)) ∧ ((xu : ℝ) < S) := by
    by_cases hp : 0 ≤ r
    · have l : xl = V + 4 := by simp only [hxl, lo, max_eq_right hp]; omega
      have u : xu = U - 4 := by simp only [hxu, hi, min_eq_left hp]; omega
      exact ⟨Or.inr l, Or.inl u, by rw [l]; push_cast; linarith, by rw [u]; push_cast; linarith⟩
    · have l : xl = U + 4 := by simp only [hxl, lo, max_eq_left (by omega : r ≤ 0)]; omega
      have u : xu = V - 4 := by simp only [hxu, hi, min_eq_right (by omega : r ≤ 0)]; omega
      exact ⟨Or.inl l, Or.inr u, by rw [l]; push_cast; linarith, by rw [u]; push_cast; linarith⟩
  obtain ⟨el, eu, sl, su⟩ := edges
  have bounds (Y : ℤ) (hY : Y = U + 4 ∨ Y = V + 4 ∨ Y = U - 4 ∨ Y = V - 4) :
      19 * N < 10 * Y ∧ 2 * Y < 5 * N := by
    have hb : 19 * (N : ℝ) < 10 * (Y : ℝ) ∧ 2 * (Y : ℝ) < 5 * (N : ℝ) := by
      rcases hY with h|h|h|h <;> rw [h] <;> push_cast <;> constructor <;> linarith
    exact_mod_cast hb
  have bl := bounds xl (by omega)
  have bu := bounds xu (by omega)
  have pos (Y : ℤ) (h : 19 * N < 10 * Y) : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have ss : S ^ 2 = 5 * (N : ℝ) ^ 2 := root_sq N
  have mlR : (0 : ℝ) < (xl : ℝ) ^ 2 - 5 * (N : ℝ) ^ 2 := by
    nlinarith only [ss, mul_pos (sub_pos.mpr sl) (show 0 < (xl : ℝ) + S by linarith [pos xl bl.1])]
  have muR : (xu : ℝ) ^ 2 - 5 * (N : ℝ) ^ 2 < 0 := by
    nlinarith only [ss, mul_pos (sub_pos.mpr su) (show 0 < S + (xu : ℝ) by linarith [pos xu bu.1])]
  have ml : 0 < xl ^ 2 - 5 * N ^ 2 := by exact_mod_cast mlR
  have mu : xu ^ 2 - 5 * N ^ 2 < 0 := by exact_mod_cast muR
  have resl := residue (N := N) (X := xl) (by omega)
  have resu := residue (N := N) (X := xu) (by omega)
  have tl := lower_sign (by omega : 0 < N) (by omega : 0 < xl) bl.2 ml resl hc hr0 hr1
  have tu := upper_sign (by omega : 0 < N) bu.1 bu.2 mu resu hc hr0 hr1
  obtain ⟨il, iu⟩ := sign_table hr hr0 hr1
  change 16 * _ = -N * (xl ^ 2 - 5 * N ^ 2 + ca r) + sg r * cb r * xl at il
  change 16 * _ = -N * (xu ^ 2 - 5 * N ^ 2 + ca r) - sg r * cb r * xu at iu
  have fail : Qtil N A B (-A + hi r) < 0 ↔ NormPoint (U - 4) N := by
    constructor
    · intro hf
      obtain ⟨hp, hm⟩ := tu.mp (by omega)
      have hu : xu = U - 4 := by simp only [hxu, hi, min_eq_left hp.le]; omega
      rw [← hu]
      exact ⟨by omega, by omega, by omega, hm⟩
    · intro hf
      have hp : 0 < r := by
        have hh := (narrow (by omega : 6 ≤ N) hf).1
        change S - 2 < ((U - 4 : ℤ) : ℝ) at hh
        push_cast at hh
        have hdiff : (-2 : ℝ) < (U : ℝ) - V := by linarith
        have hdiff' : -2 < U - V := by exact_mod_cast hdiff
        have ht := hf.2.2.2
        rcases ht with ⟨_, _⟩|⟨_, _⟩ <;> omega
      have hu : xu = U - 4 := by simp only [hxu, hi, min_eq_left hp.le]; omega
      have hu' := tu.mpr ⟨hp, by rw [hu]; exact hf.2.2.2⟩
      omega
  refine ⟨?_, ?_, by omega, by omega, by omega, hE, hvertex⟩
  · intro good
    have ql : Qtil N A B (-A + lo r) ≤ 0 := by omega
    have qu : 0 ≤ Qtil N A B (-A + hi r) := le_of_not_gt (fun h => good (fail.mp h))
    have leftward {v : ℤ} (hv : v ≤ -A + lo r) : Qtil N A B v ≤ 0 := by
      by_contra! h
      have hk := Qtil_int_mono hbn hE hv (by unfold lo; omega) h
      omega
    have rightward {v : ℤ} (hv : -A + hi r ≤ v) (hv' : v ≤ 0) : 0 ≤ Qtil N A B v :=
      Qtil_mono_int hbn hE hv hv' qu
    apply FiveCrit_of_points
    · apply rightward <;> (try unfold hi) <;> omega
    · apply leftward; unfold lo; omega
    · apply rightward <;> (try unfold hi) <;> omega
    · apply leftward; unfold lo; omega
  · intro hf
    have hh := fail.mpr hf
    by_cases hp : 0 ≤ r
    · simpa only [hi, min_eq_left hp, add_zero] using hh
    · have e := (narrow (by omega : 6 ≤ N) hf).1
      change S - 2 < ((U - 4 : ℤ) : ℝ) at e
      push_cast at e
      have hh' : (-2 : ℝ) < (U : ℝ) - V := by linarith
      have hdiff : -2 < U - V := by exact_mod_cast hh'
      omega


private def lowerRound (N c : ℤ) := ((10000 * c - 22361) * N + 40000) / 80000
private def upperRound (N c : ℤ) := ((10000 * c - 22360) * N + 40000) / 80000

private lemma rounds_between {N c t : ℤ} (hn : 0 ≤ N) (hw : Window N (c * N - 8 * t)) :
    lowerRound N c ≤ t ∧ t ≤ upperRound N c := by
  obtain ⟨h1, h2⟩ := hw
  obtain ⟨l, u⟩ := root_range hn
  push_cast at h1 h2
  have h1' : 10000 * (c * N - 8 * t - 4) < 22361 * N := by
    have : (10000 : ℝ) * ((c : ℝ) * N - 8 * t - 4) < 22361 * N := by linarith
    exact_mod_cast this
  have h2' : 22360 * N < 10000 * (c * N - 8 * t + 4) := by
    have : (22360 : ℝ) * N < 10000 * ((c : ℝ) * N - 8 * t + 4) := by linarith
    exact_mod_cast this
  unfold lowerRound upperRound
  ring_nf at h1' h2' ⊢
  omega

private def Tests (N t u : ℤ) : Prop :=
  let A := N - 2 * t
  let B := N - 2 * u
  (¬NormPoint (3 * N - 8 * t - 4) N → FiveCrit N A B) ∧
  (NormPoint (3 * N - 8 * t - 4) N → Qtil N A B (-A + 2) < 0) ∧
  1 ≤ t ∧ t < u ∧ 2 * u < N ∧ 0 < Etil N A B ∧ 2 * (-A - 2) ≤ A - B - N

private instance (N t u : ℤ) : Decidable (Tests N t u) := by
  unfold Tests FiveCrit; dsimp only; infer_instance

private lemma small_table : ∀ n : Fin 32, let N : ℤ := n.val
    6 ≤ N → lowerRound N 3 = upperRound N 3 ∧ lowerRound N 5 = upperRound N 5 ∧
      Tests N (lowerRound N 3) (lowerRound N 5) := by decide +kernel

private lemma tests {N t u : ℤ} (hn : 6 ≤ N)
    (hw : Window N (3 * N - 8 * t)) (hw' : Window N (5 * N - 8 * u)) : Tests N t u := by
  by_cases hbig : 32 ≤ N
  · exact large_tests hbig hw hw'
  let f : Fin 32 := ⟨N.toNat, by omega⟩
  have hf : (f.val : ℤ) = N := Int.toNat_of_nonneg (by omega)
  have ht := small_table f (by rwa [hf])
  rw [hf] at ht
  have h1 := rounds_between (by omega : 0 ≤ N) hw
  have h2 := rounds_between (by omega : 0 ≤ N) hw'
  rw [show t = lowerRound N 3 by omega, show u = lowerRound N 5 by omega]
  exact ht.2.2

/-- Pointwise integer evaluation of the alternating interpolant after multiplying
by its positive normalizing denominator. -/
theorem eval_cleared {N t u : ℤ} (ht : 1 ≤ t) (htu : t < u) (hu : 2 * u < N)
    (hE : 0 < Etil N (N - 2 * t) (N - 2 * u)) (z : ℤ) :
    let A := N - 2 * t
    let B := N - 2 * u
    let H := A * B * N * Etil N A B
    let D := DP 5 (fun i => (fiveNodes N t u i : ℝ))
    (H : ℝ) * (1 - D.eval (z : ℝ)) = ((Kfive N A B (2 * z - N) : ℤ) : ℝ) := by
  dsimp only
  set A := N - 2 * t with hA
  set B := N - 2 * u with hB
  set H := A * B * N * Etil N A B with hH
  have hpos : 0 < H := mul_pos (mul_pos (mul_pos (by omega) (by omega)) (by omega)) hE
  have hpos' : (0 : ℝ) < H := by exact_mod_cast hpos
  have hHR : (H : ℝ) = (A : ℝ) * (B : ℝ) * (N : ℝ) * Etil (N : ℝ) (A : ℝ) (B : ℝ) := by
    rw [hH]; push_cast; rw [Etil_cast]
  have hκ : (H : ℝ)⁻¹ * (2 * ((A : ℝ) * (B : ℝ) * (N : ℝ)) * Etil (N : ℝ) (A : ℝ) (B : ℝ)) = 2 := by
    rw [show 2 * ((A : ℝ) * B * N) * Etil (N : ℝ) (A : ℝ) (B : ℝ) = 2 * (H : ℝ) by rw [hHR]; ring]
    field_simp
  rw [five_interpolant ht htu hu hκ, Dfive_eval]
  have hK : ((Kfive N A B (2 * z - N) : ℤ) : ℝ) =
      Kfive (N : ℝ) (A : ℝ) (B : ℝ) (2 * (z : ℝ) - N) := by
    simp only [Kfive, Qtil, Etil]; push_cast; ring
  rw [hK]
  field_simp
  rw [hA, hB]
  ring

/-- Failure of the grid certificate is equivalent to a positive constrained
norm solution with this value of (N). -/
theorem fails_iff_norm {N t u : ℤ} (hn : 6 ≤ N)
    (hw : Window N (3 * N - 8 * t)) (hw' : Window N (5 * N - 8 * u)) :
    (∃ z : ℤ, 0 ≤ z ∧ z ≤ N ∧ 1 < |(DP 5 (fun i => (fiveNodes N t u i : ℝ))).eval (z : ℝ)|) ↔
    ∃ x : ℤ, NormPoint x N := by
  obtain ⟨good, bad, ht, htu, hu, hE, hv⟩ := tests hn hw hw'
  constructor
  · rintro ⟨z, hz, hzN, hfail⟩
    by_contra! h
    obtain ⟨a, b, c, d⟩ := good (h _)
    exact (not_lt_of_ge (five_certifies ht htu hu hE hv a c b d z hz hzN)) hfail
  · rintro ⟨x, hx⟩
    have ex := norm_unique hn hw (by omega) hx
    subst x
    have hq := bad hx
    set A := N - 2 * t with hA
    set B := N - 2 * u with hB
    have hK : Kfive N A B (2 * (t + 1) - N) < 0 := by
      rw [show 2 * (t + 1) - N = -A + 2 by omega]
      unfold Kfive
      exact mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by omega) (by omega)) (by omega)) hq
    have hc := eval_cleared ht htu hu hE (t + 1)
    dsimp only at hc
    have hp : 0 < A * B * N * Etil N A B :=
      mul_pos (mul_pos (mul_pos (by omega) (by omega)) (by omega)) hE
    have hc' : ((A * B * N * Etil N A B : ℤ) : ℝ) *
        (1 - (DP 5 (fun i => (fiveNodes N t u i : ℝ))).eval ((t + 1 : ℤ) : ℝ)) < 0 :=
      hc.trans_lt (by exact_mod_cast hK)
    have hd := neg_of_mul_neg_right hc' (by exact_mod_cast hp.le)
    exact ⟨t + 1, by omega, by omega, lt_of_lt_of_le (by linarith) (le_abs_self _)⟩

end ApproxDegOr.FiveFailure
