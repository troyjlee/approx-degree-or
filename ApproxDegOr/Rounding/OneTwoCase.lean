import ApproxDegOr.Rounding.Conjecture

set_option linter.style.header false
-- `show` is used throughout to beta/iota-reduce node evaluations by defeq.
set_option linter.style.show false

/-!
# The smallest degrees: `d = 1` and `d = 2` (`prop:smalld`, `cor:closedforms`)

`conj:rounding` holds **in full** at the two smallest degrees, where
everything can be computed by hand (`prop:smalld` of [Lee]):

* at `d = 1` there is nothing to round: the endpoints `0, n−1` are forced,
  and `D₁(z) = 2z/(n−1) − 1` lies in `[−1, 1]` throughout `[0, n−1]` — the
  certificate holds on the reals, not just the integers;

* at `d = 2` the interpolant through `{0, t₁, n−1}` is the upward parabola
  `D₂(z) = 1 + κ·z(z−N)` (`N = n−1`, `κ·t₁(N−t₁) = 2`), symmetric about
  `N/2`.  It *does* dip below `−1` — the certificate would fail on the
  reals — but only strictly between the two central integers: in the doubled
  variable `u = 2z−N` the lower bound reads `(2t₁−N)² ≤ u²`, and since
  `u ≡ N (mod 2)` this holds at every integer as soon as `t₁` rounds `N/2`
  (`|2t₁−N| ≤ 1`).  Either rounding certifies (`two_certifies`), matching
  the paper's "nearest-integer rounding certifies, with either choice at a
  tie".

Since the optimal nodes are known exactly, the optimal errors collapse to
the closed forms of `cor:closedforms`:

  `α₁(OR_n) = (n−1)/n`,
  `α₂(OR_n) = ((n−1)/(n+1))²` for odd `n`,  `(n−2)/(n+2)` for even `n`,

stated as the usual two halves (`one_closed_form`, `two_closed_form_odd`,
`two_closed_form_even`); the even case at `n = 10` recovers
`alpha_two_or_ten` of `Exact.lean`.

Main results:
* `one_certifies`, `two_certifies` — the certificates;
* `one_conjecture`, `two_conjecture` — `RoundingConjectureValue n d` at
  `d = 1` (every `n ≥ 2`) and `d = 2` (every `n ≥ 3`);
* `one_closed_form`, `two_closed_form_odd`, `two_closed_form_even` — the
  closed-form optima.
-/

namespace ApproxDegOr

open Real Finset Polynomial

/-! ## `B_P = D_P(n)` -/

/-- **`B_P = D_P(n)`**: interpolation exactness plus the Lagrange sign
lemma.  (Extracted from the proof of `value_halves_of_certified`, for the
closed-form corollaries, which evaluate the right-hand side explicitly.) -/
lemma BP_eq_DP_eval {n d : ℕ} {t : ℕ → ℕ}
    (hadj : ∀ k, k < d → t k < t (k + 1)) (htn : ∀ k, k ≤ d → t k < n) :
    BP n (nodesP d t) = (DP d (fun i => ((t i : ℕ) : ℝ))).eval ((n : ℕ) : ℝ) := by
  have hadjR : ∀ i, i < d → ((t i : ℕ) : ℝ) < ((t (i + 1) : ℕ) : ℝ) := by
    intro i hi
    exact_mod_cast hadj i hi
  have hinj : Set.InjOn (fun i => ((t i : ℕ) : ℝ)) ↑(Finset.range (d + 1)) :=
    injOn_of_adj (t := fun i => ((t i : ℕ) : ℝ)) hadjR
  have hdeg : (DP d (fun i => ((t i : ℕ) : ℝ))).natDegree ≤ d := DP_natDegree_le hinj
  have hval : ∀ k, k ≤ d →
      (DP d (fun i => ((t i : ℕ) : ℝ))).eval ((t k : ℕ) : ℝ) = (-1 : ℝ) ^ (d - k) := by
    intro k hk
    have h := DP_eval_node hinj hk
    have hpar : ((-1 : ℝ)) ^ (d + k) = (-1 : ℝ) ^ (d - k) := by
      rw [show d + k = (d - k) + 2 * k from by omega, pow_add, pow_mul, neg_one_sq,
        one_pow, mul_one]
    exact h.trans hpar
  rw [BP_eq_sum_abs_nodeL hadj, eval_n_eq_interpolation hadj hdeg]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ d := by have := Finset.mem_range.mp hk; omega
  rw [hval k hk']
  exact abs_nodeL hadj htn hk'

/-! ## Degree one: nothing to round -/

/-- The line `D₁(z) = 2z/N − 1`, which is `D_P` for the forced nodes
`{0, N}`. -/
noncomputable def Done (N : ℝ) : ℝ[X] := C (2 / N) * X - 1

lemma Done_eval (N z : ℝ) : (Done N).eval z = 2 / N * z - 1 := by
  simp [Done]

lemma Done_natDegree_le (N : ℝ) : (Done N).natDegree ≤ 1 := by
  unfold Done
  compute_degree

/-- `D_P = D₁` for nodes `0 < N`. -/
lemma DP_one_eq {t : ℕ → ℝ} {N : ℝ} (h0 : t 0 = 0) (h1 : t 1 = N) (hN : 0 < N) :
    DP 1 t = Done N := by
  have hadj : ∀ i, i < 1 → t i < t (i + 1) := by
    intro i hi
    interval_cases i
    show t 0 < t 1
    rw [h0, h1]
    exact hN
  refine DP_eq_of_natDegree_of_eval hadj (Done_natDegree_le N) ?_
  intro k hk
  interval_cases k
  · rw [h0, Done_eval]
    norm_num
  · rw [h1, Done_eval, div_mul_cancel₀ _ hN.ne']
    norm_num

/-- `|D₁| ≤ 1` on all of `[0, N]` — at `d = 1` the certificate holds on the
reals. -/
lemma Done_eval_bound {N x : ℝ} (hN : 0 < N) (hx0 : 0 ≤ x) (hxN : x ≤ N) :
    |(Done N).eval x| ≤ 1 := by
  have h2N : (0 : ℝ) ≤ 2 / N := (div_pos (by norm_num) hN).le
  rw [Done_eval, abs_le]
  constructor
  · linarith [mul_nonneg h2N hx0]
  · have h1 : 2 / N * x ≤ 2 / N * N := mul_le_mul_of_nonneg_left hxN h2N
    rw [div_mul_cancel₀ _ hN.ne'] at h1
    linarith

/-- The `d = 1` nodes `{0, N}`. -/
def oneNodes (N : ℤ) : ℕ → ℤ := fun i => if i = 0 then 0 else N

@[simp] lemma oneNodes_zero (N : ℤ) : oneNodes N 0 = 0 := rfl
@[simp] lemma oneNodes_one (N : ℤ) : oneNodes N 1 = N := rfl

/-- **`prop:smalld`, `d = 1`, certificate half**: `|D_P(z)| ≤ 1` at every
integer `z ∈ [0, N]` for the forced nodes `{0, N}`. -/
theorem one_certifies {N : ℤ} (hN : 1 ≤ N) :
    ∀ z : ℤ, 0 ≤ z → z ≤ N →
      |(DP 1 (fun i => ((oneNodes N i : ℤ) : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1 := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hDP : DP 1 (fun i => ((oneNodes N i : ℤ) : ℝ)) = Done ((N : ℤ) : ℝ) :=
    DP_one_eq (by simp) (by simp) (by linarith)
  intro z hz0 hzN
  rw [hDP]
  exact Done_eval_bound (by linarith) (by exact_mod_cast hz0) (by exact_mod_cast hzN)

/-- **`prop:smalld`, `d = 1`**: there is nothing to round — the endpoints
are forced and integral — and `α₁(OR_n) = 2/(1 + B_P)` for `P = {0, n−1}`. -/
theorem one_conjecture {n : ℕ} (hn : 2 ≤ n) : RoundingConjectureValue n 1 := by
  have hn2 : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  refine value_of_certifying_rounding (d := 1) (tz := oneNodes ((n : ℤ) - 1))
    (fun i hi => ?_) rfl rfl (fun k hk0 hk1 => absurd hk1 (by omega)) ?_
  · interval_cases i
    show (0 : ℤ) < (n : ℤ) - 1
    omega
  · intro z hz0 hzN
    exact one_certifies (by omega) z hz0 hzN

/-- The `d = 1` nodes on `ℕ`. -/
def oneT (n : ℕ) : ℕ → ℕ := fun i => if i = 0 then 0 else n - 1

@[simp] lemma oneT_zero (n : ℕ) : oneT n 0 = 0 := rfl
@[simp] lemma oneT_one (n : ℕ) : oneT n 1 = n - 1 := rfl

/-- **`cor:closedforms`, `d = 1`**: `α₁(OR_n) = (n−1)/n` — every affine
polynomial misses `OR_n` by at least `(n−1)/n` somewhere on `{0,…,n}`, and
some affine polynomial achieves error `(n−1)/n` everywhere. -/
theorem one_closed_form {n : ℕ} (hn : 2 ≤ n) :
    (∀ q : ℝ[X], q.natDegree ≤ 1 →
        ∃ z ∈ Finset.range (n + 1),
          ((n : ℝ) - 1) / n ≤ |ORu n z - q.eval (z : ℝ)|) ∧
    (∃ q : ℝ[X], q.natDegree ≤ 1 ∧
        ∀ z ∈ Finset.range (n + 1),
          |ORu n z - q.eval (z : ℝ)| ≤ ((n : ℝ) - 1) / n) := by
  have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hadj : ∀ k, k < 1 → oneT n k < oneT n (k + 1) := by
    intro k hk
    interval_cases k
    show 0 < n - 1
    omega
  have htn : ∀ k, k ≤ 1 → oneT n k < n := by
    intro k hk
    interval_cases k
    · show 0 < n
      omega
    · show n - 1 < n
      omega
  have hcast1 : ((oneT n 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hDP : DP 1 (fun i => ((oneT n i : ℕ) : ℝ)) = Done ((n : ℝ) - 1) :=
    DP_one_eq (by simp) hcast1 (by linarith)
  have hosc : ∀ z : ℕ, z < n →
      |(DP 1 (fun i => ((oneT n i : ℕ) : ℝ))).eval ((z : ℕ) : ℝ)| ≤ 1 := by
    intro z hz
    rw [hDP]
    refine Done_eval_bound (by linarith) (Nat.cast_nonneg z) ?_
    have h : (z : ℤ) ≤ (n : ℤ) - 1 := by omega
    exact_mod_cast h
  obtain ⟨hlow, hup⟩ := value_halves_of_certified hadj htn hosc
  have hBP : BP n (nodesP 1 (oneT n)) = 2 / ((n : ℝ) - 1) * n - 1 := by
    rw [BP_eq_DP_eval hadj htn, hDP, Done_eval]
  have hvalue : 2 / (1 + BP n (nodesP 1 (oneT n))) = ((n : ℝ) - 1) / n := by
    rw [hBP]
    have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (n : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [hvalue] at hlow hup
  exact ⟨hlow, hup⟩

/-! ## Degree two: the symmetric parabola -/

/-- The parabola `D₂(z) = 1 + κ·z(z−N)`, which is `D_P` for the nodes
`{0, t₁, N}` once `κ` is normalised by `κ·t₁(N−t₁) = 2`. -/
noncomputable def Dtwo (N κ : ℝ) : ℝ[X] := 1 + C κ * (X * (X - C N))

lemma Dtwo_eval (N κ z : ℝ) : (Dtwo N κ).eval z = 1 + κ * (z * (z - N)) := by
  simp [Dtwo]

lemma Dtwo_natDegree_le (N κ : ℝ) : (Dtwo N κ).natDegree ≤ 2 := by
  unfold Dtwo
  compute_degree

/-- `D_P = D₂` for nodes `0 < T < N`, with `κ` normalised by
`κ·T(N−T) = 2`. -/
lemma DP_two_eq {t : ℕ → ℝ} {T N κ : ℝ} (h0 : t 0 = 0) (h1 : t 1 = T)
    (h2 : t 2 = N) (hT0 : 0 < T) (hTN : T < N) (hκ : κ * (T * (N - T)) = 2) :
    DP 2 t = Dtwo N κ := by
  have hadj : ∀ i, i < 2 → t i < t (i + 1) := by
    intro i hi
    interval_cases i
    · show t 0 < t 1
      rw [h0, h1]
      exact hT0
    · show t 1 < t 2
      rw [h1, h2]
      exact hTN
  refine DP_eq_of_natDegree_of_eval hadj (Dtwo_natDegree_le N κ) ?_
  intro k hk
  interval_cases k
  · rw [h0, Dtwo_eval]
    have hz : (0 : ℝ) * (0 - N) = 0 := by ring
    rw [hz]
    norm_num
  · rw [h1, Dtwo_eval]
    norm_num
    linear_combination -hκ
  · rw [h2, Dtwo_eval]
    have hz : N * (N - N) = 0 := by ring
    rw [hz]
    norm_num

/-- **The parity step**: on the integer grid, `u = 2z − N` is never strictly
between the two central values `±(2t₁−N)`, so `(2t₁−N)² ≤ (2z−N)²` whenever
`t₁` rounds `N/2`. -/
lemma sq_le_sq_of_rounding {N t1 : ℤ} (hv : (2 * t1 - N) ^ 2 ≤ 1) (z : ℤ) :
    (2 * t1 - N) ^ 2 ≤ (2 * z - N) ^ 2 := by
  have h1 : 2 * t1 - N ≤ 1 := by nlinarith [sq_nonneg (2 * t1 - N - 1)]
  have h2 : -1 ≤ 2 * t1 - N := by nlinarith [sq_nonneg (2 * t1 - N + 1)]
  have h3 : 2 * t1 - N = 0 ∨ 2 * t1 - N = 1 ∨ 2 * t1 - N = -1 := by omega
  rcases h3 with h | h | h
  · rw [h]
    simpa using sq_nonneg (2 * z - N)
  · rw [h]
    have hne : 2 * z - N ≠ 0 := by omega
    have habs : 1 ≤ |2 * z - N| := Int.one_le_abs hne
    nlinarith [sq_abs (2 * z - N), abs_nonneg (2 * z - N)]
  · rw [h]
    have hne : 2 * z - N ≠ 0 := by omega
    have habs : 1 ≤ |2 * z - N| := Int.one_le_abs hne
    nlinarith [sq_abs (2 * z - N), abs_nonneg (2 * z - N)]

/-- The grid bound for the parabola: `|D₂(x)| ≤ 1` for `x ∈ [0, N]` with
`(2T−N)² ≤ (2x−N)²` (supplied by parity at integer `x`). -/
lemma Dtwo_eval_bound {N T κ x : ℝ} (hκpos : 0 < κ) (hκ : κ * (T * (N - T)) = 2)
    (hx0 : 0 ≤ x) (hxN : x ≤ N) (hpar : (2 * T - N) ^ 2 ≤ (2 * x - N) ^ 2) :
    |(Dtwo N κ).eval x| ≤ 1 := by
  rw [Dtwo_eval, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hpar hκpos.le]
  · have hzz : x * (x - N) ≤ 0 := by
      nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hxN)]
    nlinarith [mul_nonneg hκpos.le (neg_nonneg.mpr hzz)]

/-- The `d = 2` nodes `{0, t₁, N}`. -/
def twoNodes (N t1 : ℤ) : ℕ → ℤ := fun i =>
  if i = 0 then 0 else if i = 1 then t1 else N

@[simp] lemma twoNodes_zero (N t1 : ℤ) : twoNodes N t1 0 = 0 := rfl
@[simp] lemma twoNodes_one (N t1 : ℤ) : twoNodes N t1 1 = t1 := rfl
@[simp] lemma twoNodes_two (N t1 : ℤ) : twoNodes N t1 2 = N := rfl

/-- **`prop:smalld`, `d = 2`, certificate half.**  Either rounding `t₁` of
the central target `N/2` certifies: `|D_P(z)| ≤ 1` at every integer
`z ∈ [0, N]`. -/
theorem two_certifies {N t1 : ℤ} (ht10 : 0 < t1) (ht1N : t1 < N)
    (hv : (2 * t1 - N) ^ 2 ≤ 1) :
    ∀ z : ℤ, 0 ≤ z → z ≤ N →
      |(DP 2 (fun i => ((twoNodes N t1 i : ℤ) : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1 := by
  have ht10r : (0 : ℝ) < (t1 : ℝ) := by exact_mod_cast ht10
  have ht1Nr : (t1 : ℝ) < (N : ℝ) := by exact_mod_cast ht1N
  have hprod : (0 : ℝ) < (t1 : ℝ) * ((N : ℝ) - t1) := mul_pos ht10r (by linarith)
  have hκpos : (0 : ℝ) < 2 / ((t1 : ℝ) * ((N : ℝ) - t1)) :=
    div_pos (by norm_num) hprod
  have hκ : 2 / ((t1 : ℝ) * ((N : ℝ) - t1)) * ((t1 : ℝ) * ((N : ℝ) - t1)) = 2 :=
    div_mul_cancel₀ _ hprod.ne'
  have hDP : DP 2 (fun i => ((twoNodes N t1 i : ℤ) : ℝ))
      = Dtwo ((N : ℤ) : ℝ) (2 / ((t1 : ℝ) * ((N : ℝ) - t1))) :=
    DP_two_eq (T := (t1 : ℝ)) (by simp) (by simp) (by simp) ht10r ht1Nr hκ
  intro z hz0 hzN
  rw [hDP]
  refine Dtwo_eval_bound hκpos hκ (by exact_mod_cast hz0) (by exact_mod_cast hzN) ?_
  exact_mod_cast sq_le_sq_of_rounding hv z

/-- **`prop:smalld`, `d = 2`**: for every `n ≥ 3` the rounding
`t₁ = ⌈(n−1)/2⌉` of the central target certifies (`sin²(π/4) = 1/2`), so
`α₂(OR_n) = 2/(1 + B_P)`. -/
theorem two_conjecture {n : ℕ} (hn : 3 ≤ n) : RoundingConjectureValue n 2 := by
  have hn3 : (3 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hv01 : 2 * ((n : ℤ) / 2) - ((n : ℤ) - 1) = 0 ∨
      2 * ((n : ℤ) / 2) - ((n : ℤ) - 1) = 1 := by omega
  have hv : (2 * ((n : ℤ) / 2) - ((n : ℤ) - 1)) ^ 2 ≤ 1 := by
    rcases hv01 with h | h <;> rw [h] <;> norm_num
  refine value_of_certifying_rounding (d := 2)
    (tz := twoNodes ((n : ℤ) - 1) ((n : ℤ) / 2))
    (fun i hi => ?_) rfl rfl (fun k hk0 hk2 => ?_) ?_
  · interval_cases i
    · show (0 : ℤ) < (n : ℤ) / 2
      omega
    · show (n : ℤ) / 2 < (n : ℤ) - 1
      omega
  · -- the central node rounds the target `(n−1)·sin²(π/4) = (n−1)/2`
    have hk1 : k = 1 := by omega
    subst hk1
    have hsin : Real.sin (((1 : ℕ) : ℝ) * Real.pi / (2 * ((2 : ℕ) : ℝ))) ^ 2
        = 1 / 2 := by
      rw [show ((1 : ℕ) : ℝ) * Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 from by
          push_cast; ring,
        Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [twoNodes_one]
    refine round_of_abs_lt_one ?_
    rw [hsin, abs_lt]
    rcases hv01 with h | h
    · have hr : 2 * (((n : ℤ) / 2 : ℤ) : ℝ) - ((n : ℝ) - 1) = 0 := by
        have := congrArg (fun x : ℤ => (x : ℝ)) h
        push_cast at this
        linarith
      constructor <;> linarith
    · have hr : 2 * (((n : ℤ) / 2 : ℤ) : ℝ) - ((n : ℝ) - 1) = 1 := by
        have := congrArg (fun x : ℤ => (x : ℝ)) h
        push_cast at this
        linarith
      constructor <;> linarith
  · intro z hz0 hzN
    exact two_certifies (by omega) (by omega) hv z hz0 hzN

/-- The `d = 2` nodes on `ℕ`, with the central rounding
`t₁ = n/2 = ⌈(n−1)/2⌉`. -/
def twoT (n : ℕ) : ℕ → ℕ := fun i =>
  if i = 0 then 0 else if i = 1 then n / 2 else n - 1

@[simp] lemma twoT_zero (n : ℕ) : twoT n 0 = 0 := rfl
@[simp] lemma twoT_one (n : ℕ) : twoT n 1 = n / 2 := rfl
@[simp] lemma twoT_two (n : ℕ) : twoT n 2 = n - 1 := rfl

/-- The two halves of the `d = 2` optimum at the central rounding, together
with the closed form of `B_P` (shared by both parities of
`cor:closedforms`). -/
lemma two_value_core {n : ℕ} (hn : 3 ≤ n) :
    ((∀ q : ℝ[X], q.natDegree ≤ 2 →
        ∃ z ∈ Finset.range (n + 1),
          2 / (1 + BP n (nodesP 2 (twoT n))) ≤ |ORu n z - q.eval (z : ℝ)|) ∧
      (∃ q : ℝ[X], q.natDegree ≤ 2 ∧
        ∀ z ∈ Finset.range (n + 1),
          |ORu n z - q.eval (z : ℝ)| ≤ 2 / (1 + BP n (nodesP 2 (twoT n))))) ∧
    BP n (nodesP 2 (twoT n))
      = 1 + 2 / (((n / 2 : ℕ) : ℝ) * (((n : ℝ) - 1) - ((n / 2 : ℕ) : ℝ)))
          * ((n : ℝ) * ((n : ℝ) - ((n : ℝ) - 1))) := by
  have hqN : n / 2 < n - 1 := by omega
  have hadj : ∀ k, k < 2 → twoT n k < twoT n (k + 1) := by
    intro k hk
    interval_cases k
    · show 0 < n / 2
      omega
    · show n / 2 < n - 1
      omega
  have htn : ∀ k, k ≤ 2 → twoT n k < n := by
    intro k hk
    interval_cases k
    · show 0 < n
      omega
    · show n / 2 < n
      omega
    · show n - 1 < n
      omega
  have hT0 : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < n / 2)
  have hcast2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hTN : ((n / 2 : ℕ) : ℝ) < (n : ℝ) - 1 := by
    rw [← hcast2]
    exact_mod_cast hqN
  have hprod : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) * (((n : ℝ) - 1) - ((n / 2 : ℕ) : ℝ)) :=
    mul_pos hT0 (by linarith)
  have hκpos : (0 : ℝ)
      < 2 / (((n / 2 : ℕ) : ℝ) * (((n : ℝ) - 1) - ((n / 2 : ℕ) : ℝ))) :=
    div_pos (by norm_num) hprod
  have hκ : 2 / (((n / 2 : ℕ) : ℝ) * (((n : ℝ) - 1) - ((n / 2 : ℕ) : ℝ)))
      * (((n / 2 : ℕ) : ℝ) * (((n : ℝ) - 1) - ((n / 2 : ℕ) : ℝ))) = 2 :=
    div_mul_cancel₀ _ hprod.ne'
  have hDP : DP 2 (fun i => ((twoT n i : ℕ) : ℝ))
      = Dtwo ((n : ℝ) - 1)
          (2 / (((n / 2 : ℕ) : ℝ) * (((n : ℝ) - 1) - ((n / 2 : ℕ) : ℝ)))) :=
    DP_two_eq (T := ((n / 2 : ℕ) : ℝ)) (by simp)
      (by simp) (by show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1; exact hcast2)
      hT0 hTN hκ
  have hosc : ∀ z : ℕ, z < n →
      |(DP 2 (fun i => ((twoT n i : ℕ) : ℝ))).eval ((z : ℕ) : ℝ)| ≤ 1 := by
    intro z hz
    rw [hDP]
    have hzN : ((z : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
      have h : (z : ℤ) ≤ (n : ℤ) - 1 := by omega
      exact_mod_cast h
    refine Dtwo_eval_bound hκpos hκ (Nat.cast_nonneg z) hzN ?_
    obtain ⟨q, hq⟩ : ∃ q : ℕ, q = n / 2 := ⟨_, rfl⟩
    rw [← hq]
    have h01 : 2 * (q : ℤ) = (n : ℤ) ∨ 2 * (q : ℤ) = (n : ℤ) - 1 := by omega
    rcases h01 with h | h
    · -- `n` even: `2t₁ − N = 1`, and `2z − N` is a nonzero odd integer
      have hL : 2 * ((q : ℕ) : ℝ) - ((n : ℝ) - 1) = 1 := by
        have hc := congrArg (fun x : ℤ => (x : ℝ)) h
        push_cast at hc
        linarith
      have hne : 2 * (z : ℤ) - ((n : ℤ) - 1) ≠ 0 := by omega
      have habs : 1 ≤ |2 * (z : ℤ) - ((n : ℤ) - 1)| := Int.one_le_abs hne
      have hsq : (1 : ℤ) ≤ (2 * (z : ℤ) - ((n : ℤ) - 1)) ^ 2 := by
        nlinarith [sq_abs (2 * (z : ℤ) - ((n : ℤ) - 1)),
          abs_nonneg (2 * (z : ℤ) - ((n : ℤ) - 1))]
      have hsqR : (1 : ℝ) ≤ (2 * ((z : ℕ) : ℝ) - ((n : ℝ) - 1)) ^ 2 := by
        have hc := (Int.cast_le (R := ℝ)).mpr hsq
        push_cast at hc
        linarith
      have hLsq : (2 * ((q : ℕ) : ℝ) - ((n : ℝ) - 1)) ^ 2 = 1 := by
        rw [hL]
        norm_num
      linarith [hsqR]
    · -- `n` odd: `2t₁ − N = 0`
      have hL : 2 * ((q : ℕ) : ℝ) - ((n : ℝ) - 1) = 0 := by
        have hc := congrArg (fun x : ℤ => (x : ℝ)) h
        push_cast at hc
        linarith
      have hLsq : (2 * ((q : ℕ) : ℝ) - ((n : ℝ) - 1)) ^ 2 = 0 := by
        rw [hL]
        norm_num
      linarith [sq_nonneg (2 * ((z : ℕ) : ℝ) - ((n : ℝ) - 1))]
  refine ⟨value_halves_of_certified hadj htn hosc, ?_⟩
  rw [BP_eq_DP_eval hadj htn, hDP, Dtwo_eval]

/-- **`cor:closedforms`, `d = 2`, odd `n`**: `α₂(OR_n) = ((n−1)/(n+1))²`. -/
theorem two_closed_form_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (∀ q : ℝ[X], q.natDegree ≤ 2 →
        ∃ z ∈ Finset.range (n + 1),
          (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ 2 ≤ |ORu n z - q.eval (z : ℝ)|) ∧
    (∃ q : ℝ[X], q.natDegree ≤ 2 ∧
        ∀ z ∈ Finset.range (n + 1),
          |ORu n z - q.eval (z : ℝ)| ≤ (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ 2) := by
  obtain ⟨⟨hlow, hup⟩, hBP⟩ := two_value_core hn
  have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hT : ((n / 2 : ℕ) : ℝ) = ((n : ℝ) - 1) / 2 := by
    obtain ⟨m, hm⟩ := hodd
    have hdiv : n / 2 = m := by omega
    rw [hdiv, hm]
    push_cast
    ring
  have hvalue : 2 / (1 + BP n (nodesP 2 (twoT n)))
      = (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ 2 := by
    rw [hBP, hT]
    have hden : (1 : ℝ) + (1 + 2 / (((n : ℝ) - 1) / 2 * ((n : ℝ) - 1 - ((n : ℝ) - 1) / 2))
          * ((n : ℝ) * ((n : ℝ) - ((n : ℝ) - 1))))
        = 2 * ((n : ℝ) + 1) ^ 2 / ((n : ℝ) - 1) ^ 2 := by
      have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [hden, div_div_eq_mul_div, div_pow,
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [hvalue] at hlow hup
  exact ⟨hlow, hup⟩

/-- **`cor:closedforms`, `d = 2`, even `n`**: `α₂(OR_n) = (n−2)/(n+2)`.
(At `n = 10` this recovers `alpha_two_or_ten` of `Exact.lean`.) -/
theorem two_closed_form_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    (∀ q : ℝ[X], q.natDegree ≤ 2 →
        ∃ z ∈ Finset.range (n + 1),
          ((n : ℝ) - 2) / ((n : ℝ) + 2) ≤ |ORu n z - q.eval (z : ℝ)|) ∧
    (∃ q : ℝ[X], q.natDegree ≤ 2 ∧
        ∀ z ∈ Finset.range (n + 1),
          |ORu n z - q.eval (z : ℝ)| ≤ ((n : ℝ) - 2) / ((n : ℝ) + 2)) := by
  obtain ⟨⟨hlow, hup⟩, hBP⟩ := two_value_core hn
  obtain ⟨m, hm⟩ := heven
  have hn4 : 4 ≤ n := by omega
  have hnr : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hT : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
    have hdiv : n / 2 = m := by omega
    rw [hdiv, hm]
    push_cast
    ring
  have hvalue : 2 / (1 + BP n (nodesP 2 (twoT n)))
      = ((n : ℝ) - 2) / ((n : ℝ) + 2) := by
    have h0 : (n : ℝ) ≠ 0 := by linarith
    have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
    rw [hBP, hT]
    have hden : (1 : ℝ) + (1 + 2 / ((n : ℝ) / 2 * ((n : ℝ) - 1 - (n : ℝ) / 2))
          * ((n : ℝ) * ((n : ℝ) - ((n : ℝ) - 1))))
        = 2 * ((n : ℝ) + 2) / ((n : ℝ) - 2) := by
      rw [show (n : ℝ) / 2 * ((n : ℝ) - 1 - (n : ℝ) / 2)
            = (n : ℝ) * ((n : ℝ) - 2) / 4 from by ring,
        show (n : ℝ) * ((n : ℝ) - ((n : ℝ) - 1)) = (n : ℝ) from by ring,
        div_div_eq_mul_div, div_mul_eq_mul_div,
        show (2 : ℝ) * 4 * (n : ℝ) = (n : ℝ) * 8 from by ring,
        mul_div_mul_left _ _ h0,
        eq_div_iff h2, add_mul, add_mul, div_mul_cancel₀ _ h2]
      ring
    rw [hden, div_div_eq_mul_div]
    exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)
  rw [hvalue] at hlow hup
  exact ⟨hlow, hup⟩

end ApproxDegOr
