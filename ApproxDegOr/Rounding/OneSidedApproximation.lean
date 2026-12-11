import ApproxDegOr.Rounding.SignedSum
import ApproxDegOr.Rounding.DiophantineCount
import Mathlib.NumberTheory.Niven

/-! # One-sided approximation by half-integers

The two elementary continued-fraction updates below preserve determinant one.
They give arbitrarily large even denominators with an odd numerator on the
specified side of an irrational, with the explicit constant used in the paper.
-/

namespace ApproxDegOr.Nearest

open Real

private structure Bracket (α : ℝ) where
  a : ℤ
  b : ℤ
  c : ℤ
  f : ℤ
  bp : 0 < b
  bf : b ≤ f
  det : a * f - b * c = 1
  lower : 0 < (f : ℝ) * α - c
  errors : (f : ℝ) * α - c < a - (b : ℝ) * α

private lemma nonzero_error {α : ℝ} (h : Irrational α) (p q : ℤ) (hq : 0 < q) :
    (p : ℝ) - (q : ℝ) * α ≠ 0 := by
  intro h0
  apply h.ne_rational p q
  apply (eq_div_iff (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0)).mpr
  linarith

private lemma euclid (u v : ℝ) (hv : 0 < v) :
    let k := ⌊u / v⌋
    0 ≤ u - (k : ℝ) * v ∧ u - (k : ℝ) * v < v := by
  have a := (le_div_iff₀ hv).mp (Int.floor_le (u / v))
  have b := (div_lt_iff₀ hv).mp (Int.lt_floor_add_one (u / v))
  dsimp only; constructor <;> linarith

private lemma init {α : ℝ} (h : Irrational α) : Nonempty (Bracket α) := by
  let m : ℤ := ⌊α⌋
  let E := (m : ℝ) + 1 - α
  let D := α - (m : ℝ)
  have hE : 0 < E := sub_pos.mpr (Int.lt_floor_add_one α)
  have hD : 0 ≤ D := sub_nonneg.mpr (Int.floor_le α)
  let k := ⌊D / E⌋
  have hk : 0 ≤ k := Int.floor_nonneg.mpr (div_nonneg hD hE.le)
  let C := m + k * (m + 1)
  let F := 1 + k
  have hf : 0 < F := by dsimp [F]; omega
  have he : (F : ℝ) * α - C = D - k * E := by dsimp [C, F, D, E]; push_cast; ring
  have hz := nonzero_error h C F hf
  obtain ⟨w, w'⟩ := euclid D E hE
  change 0 ≤ D - (k : ℝ) * E at w
  change D - (k : ℝ) * E < E at w'
  refine ⟨⟨m + 1, 1, C, F, by decide, by dsimp [F]; omega, by dsimp [C, F]; ring, ?_, ?_⟩⟩
  · exact lt_of_le_of_ne (by linarith) (fun h0 => hz (by linarith))
  · rw [he]; push_cast; dsimp [E] at w'; linarith

private lemma advance {α : ℝ} (h : Irrational α) (z : Bracket α) :
    ∃ w : Bracket α, z.b < w.b ∧ w.b < w.f ∧ (w.f < 2 * w.b → z.b ≤ 2 * w.b - w.f) ∧
      z.b + z.f ≤ w.b ∧ z.f + w.b ≤ w.f ∧ w.a * z.f - w.b * z.c = 1 := by
  obtain ⟨a, b, c, f, hb, hbf, hdet, hlo, hlt⟩ := z
  dsimp only
  let E := (a : ℝ) - b * α
  let D := (f : ℝ) * α - c
  let k := ⌊E / D⌋
  have hk : 1 ≤ k := Int.le_floor.mpr ((le_div_iff₀ hlo).mpr (by dsimp [E, D]; push_cast; linarith))
  let A := a + k * c
  let B := b + k * f
  have hf : 0 < f := by omega
  have hkf : f ≤ k * f := by nlinarith [mul_nonneg (show 0 ≤ k - 1 by omega) hf.le]
  have hB : f < B := by dsimp [B]; omega
  let E' := (A : ℝ) - B * α
  have e : E' = E - k * D := by dsimp [E', A, B, E, D]; push_cast; ring
  obtain ⟨v, v'⟩ := euclid E D hlo
  change 0 ≤ E - (k : ℝ) * D at v
  change E - (k : ℝ) * D < D at v'
  have hE' : 0 < E' := lt_of_le_of_ne (by linarith) (Ne.symm (nonzero_error h A B (by omega)))
  let l := ⌊D / E'⌋
  have hl : 1 ≤ l := Int.le_floor.mpr ((le_div_iff₀ hE').mpr (by push_cast; linarith))
  let C := c + l * A
  let F := f + l * B
  have hlB : B ≤ l * B := by nlinarith [mul_nonneg (show 0 ≤ l - 1 by omega) (show 0 ≤ B by omega)]
  have hF : B < F := by dsimp [F]; omega
  have d' : (F : ℝ) * α - C = D - l * E' := by dsimp [F, C, D, E']; push_cast; ring
  obtain ⟨u, u'⟩ := euclid D E' hE'
  change 0 ≤ D - (l : ℝ) * E' at u
  change D - (l : ℝ) * E' < E' at u'
  have nz := nonzero_error h C F (by omega)
  refine ⟨⟨A, B, C, F, by omega, by omega, ?_, lt_of_le_of_ne (by linarith) (fun h0 => nz (by linarith)), by change _ < E'; linarith⟩,
    by dsimp only; omega, hF, ?_, by dsimp [B]; omega, by dsimp [F]; omega, ?_⟩
  · dsimp [A, B, C, F]; linear_combination hdet
  · dsimp only; intro hh
    have hl1 : l = 1 := by
      by_contra! hn
      have hh' : 2 * B ≤ l * B := by
        nlinarith [mul_nonneg (show 0 ≤ l - 2 by omega) (show 0 ≤ B by omega)]
      dsimp [F] at hh; omega
    change b ≤ 2 * B - (f + l * B)
    rw [hl1, one_mul]; dsimp [B]; omega
  · dsimp [A, B]; linear_combination hdet

private lemma parity {a b c f : ℤ} (h : a * f - b * c = 1) :
    (a % 2 = 1 ∧ b % 2 = 0) ∨ ((a + c) % 2 = 1 ∧ (b + f) % 2 = 0) ∨ (c % 2 = 1 ∧ f % 2 = 0) := by
  have hm : ((a % 2) * (f % 2) - (b % 2) * (c % 2)) % 2 = 1 := by
    simpa only [Int.sub_emod, Int.mul_emod, Int.emod_emod, Int.one_emod_two] using congrArg (fun z : ℤ => z % 2) h
  have cases (z : ℤ) : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases cases a with ha|ha <;> rcases cases b with hb|hb <;>
    rcases cases c with hc|hc <;> rcases cases f with hf|hf <;>
    simp only [ha, hb, hc, hf] at hm <;> omega

private lemma choose_pair {α : ℝ} (z : Bracket α) (L : ℤ) (hw : z.b < z.f)
    (hbL : L ≤ z.b) (hwidth : z.f < 2 * z.b → L ≤ 2 * z.b - z.f) :
    ∃ p Q : ℤ, L ≤ Q ∧ Q ≤ 2 * z.f ∧ 0 < Q ∧ p % 2 = 1 ∧ Q % 2 = 0 ∧
      0 < (p : ℝ) - Q * α ∧ (Q : ℝ) * ((p : ℝ) - Q * α) < 4 := by
  obtain ⟨a, b, c, f, hb, _, hd, hD, hDE⟩ := z
  dsimp only at *
  let E := (a : ℝ) - b * α
  let D := (f : ℝ) * α - c
  change 0 < D at hD
  change D < E at hDE
  have hdR : (a : ℝ) * f - b * c = 1 := by exact_mod_cast hd
  have det : (f : ℝ) * E + (b : ℝ) * D = 1 := by dsimp [E, D]; linear_combination hdR
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hbf : (b : ℝ) < f := by exact_mod_cast hw
  have hE := hD.trans hDE
  have bound : (f : ℝ) * E < 1 := by linarith [mul_pos hbR hD]
  have finish (p Q : ℤ) (hQ : 0 < Q) (c₁ c₂ : ℝ)
      (h1 : (Q : ℝ) ≤ c₁ * f) (h2 : (p : ℝ) - Q * α ≤ c₂ * E)
      (h3 : 0 < c₁ * c₂) (h4 : c₁ * c₂ ≤ 4) (hc : 0 ≤ c₂) :
      (Q : ℝ) * ((p : ℝ) - Q * α) < 4 := by
    have p1 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ Q by exact_mod_cast hQ.le)
    have p2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hc hE.le)
    have p3 := mul_lt_mul_of_pos_left bound h3
    nlinarith only [p1, p2, p3, h4]
  rcases parity hd with ⟨ha, hb'⟩|⟨hc, hf⟩|⟨hc, hf⟩
  · exact ⟨a, b, hbL, by omega, hb, ha, hb', hE, finish a b hb 1 1 (by linarith) (by dsimp [E]; linarith)
      (by norm_num) (by norm_num) (by norm_num)⟩
  · have e : ((a + c : ℤ) : ℝ) - (b + f : ℤ) * α = E - D := by dsimp [E, D]; push_cast; ring
    refine ⟨a + c, b + f, by omega, by omega, by omega, hc, hf, by rw [e]; linarith, ?_⟩
    apply finish _ _ (by omega) 2 1 (by push_cast; linarith) (by rw [e]; linarith) <;> norm_num
  · by_cases h : 2 * b ≤ f
    · have e : ((2 * a + c : ℤ) : ℝ) - (2 * b + f : ℤ) * α = 2 * E - D := by dsimp [E, D]; push_cast; ring
      have h' : 2 * (b : ℝ) ≤ f := by exact_mod_cast h
      refine ⟨2 * a + c, 2 * b + f, by omega, by omega, by omega, by omega, by omega, by rw [e]; linarith, ?_⟩
      apply finish _ _ (by omega) 2 2 (by push_cast; linarith) (by rw [e]; linarith) <;> norm_num
    · have e : ((2 * a - c : ℤ) : ℝ) - (2 * b - f : ℤ) * α = 2 * E + D := by dsimp [E, D]; push_cast; ring
      refine ⟨2 * a - c, 2 * b - f, hwidth (by omega), by omega, by omega, by omega, by omega, by rw [e]; linarith, ?_⟩
      apply finish _ _ (by omega) 1 3 (by push_cast; linarith) (by rw [e]; linarith) <;> norm_num

/-- Every irrational has arbitrarily large denominators (N) with an odd
numerator (p) just above (2Nα), in the explicit window of the paper. -/
theorem one_sided_half_integer {α : ℝ} (h : Irrational α) (L : ℕ) :
    ∃ N : ℕ, L ≤ N ∧ 0 < N ∧ ∃ p : ℤ, p % 2 = 1 ∧
      0 < (N : ℝ) * ((p : ℝ) / 2 - N * α) ∧ (N : ℝ) * ((p : ℝ) / 2 - N * α) < 1 := by
  have big (m : ℕ) : ∃ z : Bracket α, (m : ℤ) ≤ z.b := by
    induction m with
    | zero => obtain ⟨z⟩ := init h; exact ⟨z, z.bp.le⟩
    | succ m ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨w, hw, _⟩ := advance h z
      exact ⟨w, by push_cast; omega⟩
  obtain ⟨z, hz⟩ := big (2 * L)
  obtain ⟨w, hw, hw', hwidth, _⟩ := advance h z
  obtain ⟨p, Q, hQ, _, hQ', hp, he, hp', hh⟩ := choose_pair w z.b hw' hw.le hwidth
  let N := (Q / 2).toNat
  have hN : (N : ℤ) * 2 = Q := by dsimp [N]; omega
  have hNR : (N : ℝ) * 2 = Q := by exact_mod_cast hN
  have hqr : (0 : ℝ) < Q := by exact_mod_cast hQ'
  refine ⟨N, by push_cast at hz; omega, by omega, p, hp, ?_, ?_⟩
  · rw [← hNR] at hp'
    have hN' : (0 : ℝ) < N := by linarith
    exact mul_pos hN' (by linarith)
  · rw [← hNR] at hh; nlinarith only [hh]

/-- Given Roth's bound, small approximation errors control the change in
`log (A + log q)` between adjacent upper and lower denominators. -/
private lemma log_height {α : ℝ} (R : RothBound α) {s : ℝ} (sp : 0 < s) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ q t p : ℤ, 0 < q → 0 < t → 0 < |(q : ℝ) * α - p| →
      (t : ℝ) * |(q : ℝ) * α - p| ≤ 1 → log (A + log t) ≤ log (A + log q) + s := by
  let γ := exp (-s)
  have gp : 0 < γ := exp_pos _
  have g1 : γ < 1 := exp_lt_one_iff.mpr (by linarith)
  obtain ⟨c, cp, hr⟩ := R γ gp g1
  let A := max 1 (-log c / (1 - γ))
  have A1 : 1 ≤ A := le_max_left ..
  have cA : -log c ≤ (1 - γ) * A := by
    have h := (div_le_iff₀ (sub_pos.mpr g1)).mp (le_max_right 1 (-log c / (1 - γ))); linarith
  refine ⟨A, A1, ?_⟩
  intro q t p qp tp err bnd
  have qr : (0 : ℝ) < q := by exact_mod_cast qp
  have tr : (0 : ℝ) < t := by exact_mod_cast tp
  have tq : (1 : ℝ) ≤ q := by exact_mod_cast (show (1 : ℤ) ≤ q by omega)
  have tt : (1 : ℝ) ≤ t := by exact_mod_cast (show (1 : ℤ) ≤ t by omega)
  have bound := hr q.toNat (by omega) p
  have cast : (q.toNat : ℝ) = (q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg qp.le
  rw [cast] at bound
  have h := log_le_log cp bound
  rw [log_mul qr.ne' (rpow_pos_of_pos err γ).ne', log_rpow err] at h
  have h' := log_le_log (mul_pos tr err) bnd
  rw [log_one, log_mul tr.ne' err.ne'] at h'
  have e : γ * (A + log t) ≤ A + log q := by nlinarith only [h, cA, mul_nonpos_of_nonneg_of_nonpos gp.le h']
  have l := log_le_log (mul_pos gp (by linarith [log_nonneg tt])) e
  rw [log_mul gp.ne' (by linarith [log_nonneg tt] : A + log t ≠ 0)] at l
  dsimp [γ] at l; rw [log_exp] at l; linarith

/-- Distinct one-sided witnesses may be chosen with `log log Nᵢ = o(i)`
under the classical Roth bound. The displayed affine upper estimate works
for every positive slope. -/
theorem one_sided_sequence {α : ℝ} (irr : Irrational α) (R : RothBound α) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      (∀ i, 0 < n i ∧ ∃ p : ℤ, p % 2 = 1 ∧
          0 < (n i : ℝ) * ((p : ℝ) / 2 - n i * α) ∧ (n i : ℝ) * ((p : ℝ) / 2 - n i * α) < 1) ∧
      ∀ s : ℝ, 0 < s → ∃ C : ℝ, ∀ i, 1 < n i → log (log (n i)) ≤ C + s * i := by
  classical
  choose step spec using advance irr
  let z : ℕ → Bracket α := Nat.rec (Classical.choice (init irr)) (fun _ w => step w)
  have link (i : ℕ) := spec (z i)
  change ∀ i, (z i).b < (z (i + 1)).b ∧ (z (i + 1)).b < (z (i + 1)).f ∧
    ((z (i + 1)).f < 2 * (z (i + 1)).b → (z i).b ≤ 2 * (z (i + 1)).b - (z (i + 1)).f) ∧
    (z i).b + (z i).f ≤ (z (i + 1)).b ∧ (z i).f + (z (i + 1)).b ≤ (z (i + 1)).f ∧
    (z (i + 1)).a * (z i).f - (z (i + 1)).b * (z i).c = 1 at link
  have choices (i : ℕ) := choose_pair (z (3 * i + 1)) (z (3 * i)).b (link _).2.1
    (link _).1.le (link _).2.2.1
  choose p Q low high pos odd even err bound using choices
  let n (i : ℕ) := (Q i / 2).toNat
  have eq (i : ℕ) : (n i : ℤ) * 2 = Q i := by dsimp [n]; have := even i; have := pos i; omega
  have strict : StrictMono n := by
    apply strictMono_nat_of_lt_succ
    intro i
    have h1 := (link (3 * i + 1)).2.2.2.1
    have h2 := (link (3 * i + 1)).2.2.2.2.1
    have h3 := (link (3 * i + 2)).2.2.2.1
    have h4 := (z (3 * i + 1)).bp
    have hh := high i
    have ll := low (i + 1)
    rw [show 3 * (i + 1) = 3 * i + 3 by omega] at ll
    rw [show 3 * i + 1 + 1 = 3 * i + 2 by omega] at h1 h2
    rw [show 3 * i + 2 + 1 = 3 * i + 3 by omega] at h3
    have := eq i; have := eq (i + 1); omega
  refine ⟨n, strict, ?_, ?_⟩
  · intro i
    have a := err i; have b := bound i
    have natpos : 0 < n i := by have := eq i; have := pos i; omega
    have E : (n i : ℝ) * 2 = Q i := by exact_mod_cast eq i
    rw [←E] at a b
    exact ⟨natpos, p i, odd i, mul_pos (by exact_mod_cast natpos) (by linarith), by nlinarith only [b]⟩
  · intro s sp
    obtain ⟨A, Ap, L⟩ := log_height R (show 0 < s / 6 by positivity)
    let H (q : ℤ) := log (A + log q)
    have growth (i : ℕ) : H (z (i + 1)).f ≤ H (z i).f + 2 * (s / 6) := by
      let u := z i
      let w := z (i + 1)
      have fp : 0 < u.f := u.bp.trans_le u.bf
      have wp : 0 < w.f := w.bp.trans_le w.bf
      let D := (u.f : ℝ) * α - u.c
      let E := (w.a : ℝ) - w.b * α
      have Dp : 0 < D := u.lower
      have Ep : 0 < E := w.lower.trans w.errors
      have det₁ : (w.a : ℝ) * u.f - w.b * u.c = 1 := by exact_mod_cast (link i).2.2.2.2.2
      have det₂ : (w.a : ℝ) * w.f - w.b * w.c = 1 := by exact_mod_cast w.det
      have sum₁ : (w.b : ℝ) * D + u.f * E = 1 := by dsimp [D, E]; linear_combination det₁
      have sum₂ : (w.f : ℝ) * E + w.b * ((w.f : ℝ) * α - w.c) = 1 := by dsimp [E]; linear_combination det₂
      have a := L u.f w.b u.c fp w.bp (by rwa [abs_of_pos Dp])
        (by rw [abs_of_pos Dp]; change (w.b : ℝ) * D ≤ 1; linarith [mul_pos (show (0 : ℝ) < u.f by exact_mod_cast fp) Ep])
      have id : |(w.b : ℝ) * α - w.a| = E := by rw [abs_sub_comm, abs_of_pos Ep]
      have b := L w.b w.f w.a w.bp wp (by rwa [id]) (by rw [id]; linarith [mul_pos (show (0 : ℝ) < w.b by exact_mod_cast w.bp) w.lower])
      change H w.b ≤ H u.f + s / 6 at a
      change H w.f ≤ H w.b + s / 6 at b
      change H w.f ≤ H u.f + _; linarith
    have allH (j : ℕ) : H (z j).f ≤ H (z 0).f + (j : ℝ) * (2 * (s / 6)) := by
      induction j with
      | zero => simp
      | succ j ih => push_cast; linarith [growth j]
    refine ⟨H (z 0).f + 2 * (s / 6), ?_⟩
    intro i hi
    have nle : (n i : ℤ) ≤ (z (3 * i + 1)).f := by have := eq i; have := high i; omega
    have npos : 1 < (n i : ℝ) := by exact_mod_cast hi
    have le := log_le_log (by linarith : 0 < (n i : ℝ)) (by exact_mod_cast nle : (n i : ℝ) ≤ (z (3 * i + 1)).f)
    have le' : log (log (n i)) ≤ H (z (3 * i + 1)).f := log_le_log (log_pos npos) (by linarith)
    have ub := allH (3 * i + 1); push_cast at ub; linarith

/-- The first normalized Chebyshev extremum is irrational for (d≥4). -/
theorem first_extremum_irrational {d : ℕ} (hd : 4 ≤ d) :
    Irrational ((1 - cos (π / d)) / 2) := by
  have hq : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hden : ((d : ℚ)⁻¹).den = d := by simp [Rat.den_inv_of_ne_zero hq]
  have h := irrational_cos_rat_mul_pi (r := (d : ℚ)⁻¹) (by omega)
  rw [Rat.cast_inv, Rat.cast_natCast, inv_mul_eq_div] at h
  convert (h.ratCast_sub (q := 1)).div_ratCast (q := 2) (by norm_num) using 1 <;> norm_num

theorem first_extremum_approximations {d : ℕ} (hd : 7 ≤ d) (L : ℕ) :
    ∃ N : ℕ, L ≤ N ∧ 0 < N ∧ ∃ p : ℤ, p % 2 = 1 ∧
      let x := (1 - cos (π / d)) / 2
      0 < (N : ℝ) * ((p : ℝ) / 2 - N * x) ∧ (N : ℝ) * ((p : ℝ) / 2 - N * x) < 1 :=
  one_sided_half_integer (first_extremum_irrational (by omega : 4 ≤ d)) L

/-- The uniform analytic margin at the first Chebyshev extremum is strictly
greater than one in every degree at least seven. -/
theorem first_node_margin {d : ℕ} (hd : 7 ≤ d) :
    1 < cos (π / d) * (((d : ℝ) ^ 2 - 1) / 12 - 1 / (2 * sin (π / d) ^ 2)) := by
  have hdR : (7 : ℝ) ≤ d := by exact_mod_cast hd
  have hn := dsin_ge hd
  have hsin : 0 < sin (π / d) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < d)]
    nlinarith [mul_pos pi_pos (show (0 : ℝ) < d - 1 by linarith)]
  have hcos : (4 : ℝ) / 5 ≤ cos (π / d) := by
    have h := cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π / (d : ℝ))
      (by linarith [pi_pos] : π / 6 ≤ π) (div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith))
    rw [cos_pi_div_six] at h
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), sqrt_nonneg 3]
  have hrec : 1 / (2 * sin (π / d) ^ 2) ≤ (d : ℝ) ^ 2 / 18 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ d * sin (π / d) + 3 by linarith)]
  have hsq : 49 ≤ (d : ℝ) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hdR) (show 0 ≤ (d : ℝ) + 7 by linarith)]
  have hp : 0 ≤ ((d : ℝ) ^ 2 - 1) / 12 - 1 / (2 * sin (π / d) ^ 2) := by linarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr hcos) hp, hrec, hsq]

end ApproxDegOr.Nearest
