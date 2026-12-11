import ApproxDegOr.Rounding.ForcedSize

/-! # A common denominator controls intermediate coefficients during expansion -/

namespace ApproxDegOr.Forced
open Finset

/-- Multiplication by K clears the denominator, with numerator of magnitude at most B. -/
private def Clear (K B : ℕ) (q : ℚ) := ∃ z : ℤ, z.natAbs ≤ B ∧ q * K = (z : ℚ)
private def AllClear (K B : ℕ) (a : List ℚ) := ∀ q ∈ a, Clear K B q

private lemma clear_zero (K B : ℕ) : Clear K B 0 := ⟨0, by simp, by simp⟩

private lemma Clear.mono {K a b : ℕ} {q : ℚ} (h : Clear K a q) (ab : a ≤ b) : Clear K b q := by
  obtain ⟨z, hz, eq⟩ := h; exact ⟨z, hz.trans ab, eq⟩

private lemma Clear.add {K a b : ℕ} {p q : ℚ} (h : Clear K a p) (g : Clear K b q) :
    Clear K (a + b) (p + q) := by
  obtain ⟨u, hu, eu⟩ := h; obtain ⟨v, hv, ev⟩ := g
  exact ⟨u + v, (Int.natAbs_add_le ..).trans (Nat.add_le_add hu hv),
    by push_cast; rw [add_mul, eu, ev]⟩

private lemma Clear.mul {K L a b : ℕ} {p q : ℚ} (h : Clear K a p) (g : Clear L b q) :
    Clear (K * L) (a * b) (p * q) := by
  obtain ⟨u, hu, eu⟩ := h; obtain ⟨v, hv, ev⟩ := g
  exact ⟨u * v, by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hu hv,
    by push_cast; rw [← eu,← ev]; ring⟩

private lemma Clear.fits {K B : ℕ} {q : ℚ} (pos : 0 < K) (h : Clear K B q) :
    Fits (max K B) q := by
  obtain ⟨z, hz, eq⟩ := h
  have e : q = (z : ℚ) / (K : ℤ) := by push_cast; exact (eq_div_iff (by positivity)).mpr eq
  rw [e]; exact fits_fraction (by positivity) (hz.trans (le_max_right ..)) (by simp)

private lemma AllClear.mono {K a b : ℕ} {qs : List ℚ} (h : AllClear K a qs) (ab : a ≤ b) :
    AllClear K b qs := fun q hq => (h q hq).mono ab

private lemma clear_add_list {K a b : ℕ} {p q : List ℚ} (hp : AllClear K a p)
    (hq : AllClear K b q) :
    AllClear K (a + b) (coeffAdd p q) := by
  induction p generalizing q with
  | nil => exact hq.mono (by omega)
  | cons x xs ih =>
    cases q with
    | nil => exact hp.mono (by omega)
    | cons y ys =>
      intro v hv
      rcases List.mem_cons.mp hv with rfl|h
      · exact (hp x (by simp)).add (hq y (by simp))
      · exact ih (fun i hi => hp i (List.mem_cons_of_mem _ hi))
          (fun j hj => hq j (List.mem_cons_of_mem _ hj)) _ h

private lemma clear_scale {K L a b : ℕ} {x : ℚ} {q : List ℚ} (hx : Clear K a x)
    (hq : AllClear L b q) : AllClear (K * L) (a * b) (scale x q) := by
  intro v hv; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
  exact hx.mul (hq z hz)

private lemma clear_linear {K a : ℕ} {p : List ℚ} (x : ℕ) (hp : AllClear K a p) :
    AllClear K ((x + 1) * a) (linearFactor x p) := by
  have neg : Clear 1 x (-(x : ℚ)) := ⟨-(x : ℤ), by simp, by simp⟩
  have scaled : AllClear K (x * a) (scale (-(x : ℚ)) p) := by simpa using clear_scale neg hp
  have prep : AllClear K a (0 :: p) := by
    intro q h; rcases List.mem_cons.mp h with rfl|h
    · exact clear_zero ..
    · exact hp _ h
  simpa [linearFactor, add_mul, add_comm] using clear_add_list prep scaled

private lemma expand_clear {t : ℕ → ℕ} {w : ℕ → ℚ} {K U T r : ℕ} (pos : 0 < T)
    (node : ∀ i < r, t i < T) (weight : ∀ i < r, Clear K U (w i)) :
    AllClear 1 (T ^ r) (expand t w r).1 ∧ AllClear K (r * U * T ^ r) (expand t w r).2 := by
  induction r with
  | zero =>
    simp only [expand, pow_zero, Nat.zero_mul]
    refine ⟨?_, by simp [AllClear]⟩
    intro q h; have : q = 1 := by simpa using h
    subst q; exact ⟨1, by decide, by simp⟩
  | succ r ih =>
    obtain ⟨a, b⟩ := ih (fun i hi => node i (by omega)) (fun i hi => weight i (by omega))
    have tbound := node r (by omega)
    have wr := weight r (by omega)
    have lin (v : ℕ) : (t r + 1) * v ≤ T * v := Nat.mul_le_mul_right _ tbound
    refine ⟨(clear_linear _ a).mono (by rw [pow_succ']; exact lin _),?_⟩
    have wa : AllClear K (U * T ^ r) (scale (w r) (expand t w r).1) := by
      simpa using clear_scale wr a
    apply (clear_add_list ((clear_linear _ b).mono (lin _)) wa).mono
    rw [pow_succ']
    have posT := Nat.mul_le_mul_left (U * T ^ r) (show 1 ≤ T from pos)
    nlinarith

private lemma common {d n : ℕ} {t : ℕ → ℕ} (hn : 0 < n) (grid : ∀ i ≤ d, t i < n) :
    let w := weights d t
    let W := n ^ (d + 1)
    let K := ∏ j ∈ range (d + 1), (w j).den
    0 < K ∧ K ≤ W ^ (d + 1) ∧ ∀ j ≤ d, Clear K (W * K) (w j) := by
  dsimp only
  let w := weights d t
  let W := n ^ (d + 1)
  let K := ∏ j ∈ range (d + 1), (w j).den
  have pos : 0 < K := Finset.prod_pos fun j _ => (w j).den_pos
  refine ⟨pos,?_,?_⟩
  · calc
      _ ≤ ∏ _j ∈ range (d + 1), W := prod_le_prod'
        (fun j hj => (weights_fit hn grid (by simpa using hj)).2)
      _ = _ := by simp [W]
  · intro j hj
    let L := ∏ i ∈ (range (d + 1)).erase j, (w i).den
    have eq : (w j).den * L = K := mul_prod_erase (range (d + 1))
      (fun i => (w i).den) (mem_range.mpr (Nat.lt_succ_of_le hj))
    have bound : L ≤ K := eq ▸ (Nat.le_mul_of_pos_left L (w j).den_pos)
    refine ⟨(w j).num * L,?_,?_⟩
    · simpa [Int.natAbs_mul] using Nat.mul_le_mul (weights_fit hn grid hj).1 bound
    · change w j * (K : ℚ) = _
      rw [← eq]; push_cast; rw [← mul_assoc, (eq_div_iff (by positivity)).mp (w j).num_div_den.symm]

private lemma horner_clear {K B : ℕ} {p : List ℚ} (n : ℕ) (hp : AllClear K B p) :
    Clear K (B * (n + 1) ^ p.length) (horner n p) := by
  induction p with
  | nil => exact clear_zero ..
  | cons q qs ih =>
    have z := ih (fun i hi => hp i (List.mem_cons_of_mem _ hi))
    have cn : Clear 1 n (n : ℚ) := ⟨(n : ℤ), by simp, by simp⟩
    have mult : Clear K (n * (B * (n + 1) ^ qs.length)) ((n : ℚ) * horner n qs) := by
      simpa using cn.mul z
    apply ((hp q (by simp)).add mult).mono
    rw [List.length_cons, pow_succ]
    have h := Nat.mul_le_mul_left B (show 0 < (n + 1) ^ qs.length by positivity)
    nlinarith

/-- Bounds for every stage of coefficient expansion, in terms of n,d, uniformly in
the choice of grid nodes. K bounds the common denominator of the weights. -/
def denominatorBound (n d : ℕ) := (n ^ (d + 1)) ^ (d + 1)
def expansionBound (n d : ℕ) :=
  denominatorBound n d + (d + 1) * (n ^ (d + 1) * denominatorBound n d) * n ^ (d + 1)

theorem expansion_fits {n d r : ℕ} {t : ℕ → ℕ} (hn : 0 < n) (grid : ∀ i ≤ d, t i < n)
    (hr : r ≤ d + 1) :
    (∀ q ∈ (expand t (weights d t) r).1, Fits (expansionBound n d) q) ∧
    (∀ q ∈ (expand t (weights d t) r).2, Fits (expansionBound n d) q) := by
  let K := ∏ j ∈ range (d + 1), (weights d t j).den
  have ⟨pos, lim, ws⟩ := common hn grid
  change K ≤ denominatorBound n d at lim
  obtain ⟨a, b⟩ := expand_clear (t := t) hn (fun i (hi : i < r) => grid i (by omega))
    (fun i hi => ws i (by omega))
  have power := Nat.pow_le_pow_right hn hr
  have Wpos : 0 < n ^ (d + 1) := by positivity
  have Kpos : 1 ≤ denominatorBound n d := pos.trans_le lim
  have large : n ^ (d + 1) ≤ (d + 1) * (n ^ (d + 1) * denominatorBound n d) * n ^ (d + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (Nat.mul_pos Wpos Kpos))
  refine ⟨?_,?_⟩
  · intro q hq; apply ((a q hq).fits (by decide)).mono
    unfold expansionBound; exact max_le (by omega) (by omega)
  · intro q hq; apply ((b q hq).fits pos).mono
    apply max_le (by unfold expansionBound; omega)
    have e := Nat.mul_le_mul (Nat.mul_le_mul hr (Nat.mul_le_mul_left (n ^ (d + 1)) lim)) power
    exact e.trans (Nat.le_add_left ..)

/-- The bound also covers evaluation at n, normalization, and all returned coefficients. -/
def outputBound (n d : ℕ) :=
  let M := expansionBound n d
  let H := M * (n + 1) ^ (d + 1)
  2 * (4 * H * M)

theorem output_fits {n d : ℕ} {t : ℕ → ℕ} (hn : 0 < n) (grid : ∀ i ≤ d, t i < n) :
    Fits (outputBound n d) (fromNodes n d t).error ∧
      ∀ q ∈ (fromNodes n d t).coefficients, Fits (outputBound n d) q := by
  let a := (expand t (weights d t) (d + 1)).2
  let K := ∏ j ∈ range (d + 1), (weights d t j).den
  let M := expansionBound n d
  let H := M * (n + 1) ^ (d + 1)
  have ⟨pos, lim, ws⟩ := common hn grid
  change K ≤ denominatorBound n d at lim
  have km : K ≤ M := lim.trans (Nat.le_add_right ..)
  have ⟨_, clear⟩ := expand_clear (t := t) hn (fun i (hi : i < d + 1) => grid i (by omega))
    (fun i hi => ws i (by omega))
  have cl : AllClear K M a := clear.mono (by
    have e := Nat.mul_le_mul_right (n ^ (d + 1))
      (Nat.mul_le_mul_left (d + 1) (Nat.mul_le_mul_left (n ^ (d + 1)) lim))
    exact e.trans (Nat.le_add_left ..))
  have ev := horner_clear n cl
  have len : a.length = d + 1 := (expand_lengths ..).2
  rw [len] at ev
  have mh : M ≤ H := Nat.le_mul_of_pos_right _ (by positivity)
  have fv : Fits H (horner n a) := ev.fits pos |>.mono (max_le (km.trans mh) le_rfl)
  have fo : Fits 1 1 := by unfold Fits; decide
  have ft : Fits 2 2 := by unfold Fits; decide
  have fe : Fits (4 * H) (2 / (1 + horner n a)) := by
    rw [div_eq_mul_inv]; apply (fits_mul ft (fits_inv (fits_add fo fv))).mono
    omega
  have mp : 0 < M := pos.trans_le km
  have bnd : 4 * H ≤ outputBound n d := by
    change 4 * H ≤ 2 * (4 * H * M)
    have := Nat.le_mul_of_pos_right (4 * H) mp; omega
  refine ⟨fe.mono bnd,?_⟩
  let e := 2 / (1 + horner n a)
  have sc (q : ℚ) (hq : q ∈ scale e a) : Fits (4 * H * M) q := by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq
    exact fits_mul fe (((cl z hz).fits pos).mono (max_le km le_rfl))
  change ∀ q ∈ coeffAdd (scale e a) [-1], _
  cases eq : scale e a with
  | nil =>
    simp only [coeffAdd, List.mem_singleton]; rintro _ rfl
    exact (show Fits 1 (-1) by unfold Fits; decide).mono (by have := mh; omega)
  | cons z zs =>
    have tail : coeffAdd zs [] = zs := by cases zs <;> rfl
    simp only [coeffAdd, tail, List.mem_cons]
    intro q hq
    rcases hq with rfl|hz
    · have fz := sc z (by rw [eq]; simp)
      exact (fits_add fz (by unfold Fits; decide : Fits 1 (-1))).mono
        (by change _ ≤ 2 * (4 * H * M); omega)
    · apply (sc _ (by rw [eq]; exact List.mem_cons_of_mem _ hz)).mono
      change _ ≤ 2 * (4 * H * M); omega

end ApproxDegOr.Forced
