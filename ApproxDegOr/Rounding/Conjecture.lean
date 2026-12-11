import ApproxDegOr.Rounding.ExistsRounding
import ApproxDegOr.Exact

set_option linter.style.header false
-- `show` is used throughout to beta-reduce goals produced by `set`/`interval_cases`.
set_option linter.style.show false

/-!
# The rounding conjecture, value form (`cor:eventual` at the `3.9d²` threshold)

This file connects the certification pipeline (`exists_certifying_rounding`)
to the value machinery of `Exact.lean` (`exact_value_of_certificate`), giving
`conj:rounding`'s value content unconditionally for `n − 1 ≥ (39/10)d²`:

* `rounding_gaps` — every floor/ceil rounding of the Chebyshev targets at
  `N ≥ (39/10)d²` is strictly increasing with integer gaps `≥ 2` (`d = 3`
  via the exact targets `N/4 < 3N/4`, `d ≥ 4` via `close_step_39`), so a
  certifying rounding is a genuine alternation set;

* `RoundingConjectureValue n d` — the value form of `conj:rounding` at
  `(n, d)`: some floor/ceil rounding `t` of the Chebyshev targets scaled to
  `[0, n−1]` is an alternation set realizing the exact optimum: every
  degree-`d` polynomial misses `OR_n` by at least `2/(1 + B_P)` somewhere on
  `{0,…,n}`, and some degree-`d` polynomial achieves error `2/(1 + B_P)`
  everywhere, where `P = {t 0, …, t d}`;

* `rounding_conjecture_explicit` — the conjecture's value form holds at every
  `(n, d)` with `d ≥ 3` and `n − 1 ≥ (39/10)d²` (`cor:explicit`);

* `eventual_rounding_conjecture` — **`cor:eventual`, value form**: for every
  fixed `d ≥ 3`, the conjecture's value form holds for all but finitely many
  `n` (explicitly, all `n ≥ 4d² + 2`).

The bridge from the certification `|D_P(z)| ≤ 1` to the exact optimum
`2/(1 + B_P)` is `lem:cert` (`exact_value_of_certificate`), with
`B_P = D_P(n)` supplied by interpolation exactness; the only genuinely new
ingredients here are the gap bounds and the bookkeeping between the `ℤ`-node
world of the rounding pipeline and the `ℕ`-node world of the certificate.
-/

namespace ApproxDegOr

open Real Finset Polynomial

/-- **Integer gaps `≥ 2`** for any floor/ceil rounding of the Chebyshev
targets with exact endpoints at `N ≥ (39/10)d²`, `d ≥ 3`: consecutive target
gaps are at least `351/40` (for `d = 3`, the targets are exactly `N/4` and
`3N/4`), and each node is within `1` of its target. -/
lemma rounding_gaps {d : ℕ} {t : ℕ → ℤ} {N : ℤ} {s : ℕ → ℝ}
    (hs : ∀ k, s k = (N : ℝ) * Real.sin (k * Real.pi / (2 * d)) ^ 2)
    (hd : 3 ≤ d)
    (hNreg : 39 / 10 * (d : ℝ) ^ 2 ≤ (N : ℝ))
    (ht0 : t 0 = 0) (htd : t d = N)
    (hround : ∀ k, 0 < k → k < d → t k = ⌊s k⌋ ∨ t k = ⌈s k⌉) :
    ∀ i, i < d → t i + 2 ≤ t (i + 1) := by
  rcases eq_or_lt_of_le hd with heq | hd4
  · -- `d = 3`: targets `N/4` and `3N/4`, windows of width `1`, pure integer arithmetic
    subst heq
    have hs1 : s 1 = (N : ℝ) / 4 := by
      rw [hs 1,
        show ((1 : ℕ) : ℝ) * Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 6 from by
          push_cast; ring,
        Real.sin_pi_div_six]
      ring
    have hs2 : s 2 = 3 * (N : ℝ) / 4 := by
      rw [hs 2,
        show ((2 : ℕ) : ℝ) * Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 3 from by
          push_cast; ring,
        Real.sin_pi_div_three,
        show (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 from by ring,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    have hN141 : 141 ≤ 4 * N := by
      have hr : (140.4 : ℝ) ≤ 4 * (N : ℝ) := by
        have h0 := hNreg
        norm_num at h0
        linarith
      have h140 : ((140 : ℤ) : ℝ) < 4 * (N : ℝ) := by
        push_cast
        linarith
      have h : (140 : ℤ) < 4 * N := by exact_mod_cast h140
      omega
    have hwin1 := round_window (hround 1 (by omega) (by omega))
    have hwin2 := round_window (hround 2 (by omega) (by omega))
    rw [hs1] at hwin1
    rw [hs2] at hwin2
    have h1a : N - 3 ≤ 4 * t 1 := by
      have hr : (N : ℝ) - 4 < 4 * ((t 1 : ℤ) : ℝ) := by linarith [hwin1.1]
      have h : N - 4 < 4 * t 1 := by exact_mod_cast hr
      omega
    have h1b : 4 * t 1 ≤ N + 3 := by
      have hr : 4 * ((t 1 : ℤ) : ℝ) < (N : ℝ) + 4 := by linarith [hwin1.2]
      have h : 4 * t 1 < N + 4 := by exact_mod_cast hr
      omega
    have h2a : 3 * N - 3 ≤ 4 * t 2 := by
      have hr : 3 * (N : ℝ) - 4 < 4 * ((t 2 : ℤ) : ℝ) := by linarith [hwin2.1]
      have h : 3 * N - 4 < 4 * t 2 := by exact_mod_cast hr
      omega
    have h2b : 4 * t 2 ≤ 3 * N + 3 := by
      have hr : 4 * ((t 2 : ℤ) : ℝ) < 3 * (N : ℝ) + 4 := by linarith [hwin2.2]
      have h : 4 * t 2 < 3 * N + 4 := by exact_mod_cast hr
      omega
    intro i hi
    interval_cases i
    · show t 0 + 2 ≤ t 1
      omega
    · show t 1 + 2 ≤ t 2
      omega
    · show t 2 + 2 ≤ t 3
      omega
  · -- `d ≥ 4`: closeness to the targets plus the `351/40` trig gap
    have hd4' : 4 ≤ d := hd4
    have hd0 : (0 : ℝ) < (d : ℝ) := by
      have h : (0 : ℕ) < d := by omega
      exact_mod_cast h
    have hdne : (d : ℝ) ≠ 0 := hd0.ne'
    have hξ0 : Real.sin (((0 : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2 = 0 := by norm_num
    have hξd : Real.sin (((d : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2 = 1 := by
      rw [show ((d : ℕ) : ℝ) * Real.pi / (2 * d) = Real.pi / 2 from by field_simp,
        Real.sin_pi_div_two]
      norm_num
    have hclose : ∀ j ∈ Finset.range (d + 1),
        |((t j : ℤ) : ℝ) - (N : ℝ) * Real.sin (j * Real.pi / (2 * d)) ^ 2| ≤ 1 := by
      intro j hj
      have hjd : j ≤ d := by have := Finset.mem_range.mp hj; omega
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [ht0, hξ0]
        norm_num
      rcases eq_or_lt_of_le hjd with heq | hjlt
      · subst heq
        rw [htd, hξd]
        norm_num
      · rw [← hs j]
        rcases hround j hj0 hjlt with hf | hc
        · rw [hf, abs_le]
          constructor
          · linarith [Int.lt_floor_add_one (s j)]
          · linarith [Int.floor_le (s j)]
        · rw [hc, abs_le]
          constructor
          · linarith [Int.le_ceil (s j)]
          · linarith [Int.ceil_lt_add_one (s j)]
    have hstep := close_step_39 (t := fun i => ((t i : ℤ) : ℝ)) hd4' hNreg hclose
    intro i hi
    have h := hstep i hi
    have hr : ((t i + 2 : ℤ) : ℝ) ≤ ((t (i + 1) : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hr

/-- **`conj:rounding`, value form, at `(n, d)`**: some floor/ceil rounding
`t` of the Chebyshev targets `(n−1)·sin²(kπ/2d)` (with exact endpoints
`t 0 = 0`, `t d = n − 1`) is an alternation set realizing the exact optimum:
every polynomial of degree `≤ d` misses `OR_n` by at least `2/(1 + B_P)`
somewhere on `{0,…,n}`, and some polynomial of degree `≤ d` achieves error
`2/(1 + B_P)` everywhere, where `P = {t 0, …, t d}`. -/
def RoundingConjectureValue (n d : ℕ) : Prop :=
  ∃ t : ℕ → ℕ, t 0 = 0 ∧ t d + 1 = n ∧
    (∀ k, 0 < k → k < d →
      ((t k : ℤ) = ⌊((n : ℝ) - 1) * Real.sin (k * Real.pi / (2 * d)) ^ 2⌋ ∨
       (t k : ℤ) = ⌈((n : ℝ) - 1) * Real.sin (k * Real.pi / (2 * d)) ^ 2⌉)) ∧
    (∀ q : ℝ[X], q.natDegree ≤ d →
        ∃ z ∈ Finset.range (n + 1),
          2 / (1 + BP n (nodesP d t)) ≤ |ORu n z - q.eval (z : ℝ)|) ∧
    (∃ q : ℝ[X], q.natDegree ≤ d ∧
        ∀ z ∈ Finset.range (n + 1),
          |ORu n z - q.eval (z : ℝ)| ≤ 2 / (1 + BP n (nodesP d t)))

/-- An integer within `1` of a real is one of its two roundings. -/
lemma round_of_abs_lt_one {a : ℤ} {x : ℝ} (h : |(a : ℝ) - x| < 1) :
    a = ⌊x⌋ ∨ a = ⌈x⌉ := by
  rw [abs_lt] at h
  have h1 : ⌊x⌋ ≤ a := by
    have : x < (a : ℝ) + 1 := by linarith [h.1]
    have := (Int.floor_lt (α := ℝ) (z := a + 1)).mpr (by push_cast; linarith [h.1])
    omega
  have h2 : a ≤ ⌈x⌉ := by
    have := (Int.lt_ceil (α := ℝ) (z := a - 1)).mpr (by push_cast; linarith [h.2])
    omega
  have h3 : ⌈x⌉ ≤ ⌊x⌋ + 1 := Int.ceil_le_floor_add_one x
  omega

/-- **Uniqueness of the oscillating interpolant.**  If `E` has degree `≤ d`
and oscillates along the nodes, it *is* `D_P`.  (Used by the small-degree
constructions, which exhibit `D_P` in closed form.) -/
lemma DP_eq_of_natDegree_of_eval {d : ℕ} {t : ℕ → ℝ} {E : ℝ[X]}
    (hadj : ∀ i, i < d → t i < t (i + 1)) (hdeg : E.natDegree ≤ d)
    (hval : ∀ k, k ≤ d → E.eval (t k) = (-1 : ℝ) ^ (d + k)) :
    DP d t = E := by
  have hinj : Set.InjOn t ↑(Finset.range (d + 1)) := injOn_of_adj hadj
  have hsub : DP d t - E = 0 := by
    refine eq_zero_of_forall_eval_zero _ ((Finset.range (d + 1)).image t) ?_ ?_
    · have hcard : ((Finset.range (d + 1)).image t).card = d + 1 := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      rw [hcard]
      have h1 : (DP d t - E).natDegree ≤ d :=
        le_trans (natDegree_sub_le _ _) (max_le (DP_natDegree_le hinj) hdeg)
      omega
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hkd : k ≤ d := by have := Finset.mem_range.mp hk; omega
      rw [eval_sub, DP_eval_node hinj hkd, hval k hkd, sub_self]
  exact sub_eq_zero.mp hsub

/-- **`lem:cert` on `ℕ` nodes.**  If the oscillating interpolant of the nodes
`t 0 < ⋯ < t d < n` certifies (`|D_P(z)| ≤ 1` at every integer `z < n`), then
the best degree-`d` approximation error of `OR_n` is exactly `2/(1 + B_P)`:
`exact_value_of_certificate` plus the identification `B_P = D_P(n)`
(`BP_eq_sum_abs_nodeL` and interpolation exactness).  The nodes need not be a
rounding of anything — that enters only in the callers. -/
theorem value_halves_of_certified {n d : ℕ} {t : ℕ → ℕ}
    (hadj : ∀ k, k < d → t k < t (k + 1)) (htn : ∀ k, k ≤ d → t k < n)
    (hosc : ∀ z : ℕ, z < n → |(DP d (fun i => ((t i : ℕ) : ℝ))).eval ((z : ℕ) : ℝ)| ≤ 1) :
    (∀ q : ℝ[X], q.natDegree ≤ d →
        ∃ z ∈ Finset.range (n + 1),
          2 / (1 + BP n (nodesP d t)) ≤ |ORu n z - q.eval (z : ℝ)|) ∧
    (∃ q : ℝ[X], q.natDegree ≤ d ∧
        ∀ z ∈ Finset.range (n + 1),
          |ORu n z - q.eval (z : ℝ)| ≤ 2 / (1 + BP n (nodesP d t))) := by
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
  -- `B_P = D_P(n)` by interpolation exactness plus the Lagrange sign lemma
  have hBP : BP n (nodesP d t) = (DP d (fun i => ((t i : ℕ) : ℝ))).eval ((n : ℕ) : ℝ) := by
    rw [BP_eq_sum_abs_nodeL hadj, eval_n_eq_interpolation hadj hdeg]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ d := by have := Finset.mem_range.mp hk; omega
    rw [hval k hk']
    exact abs_nodeL hadj htn hk'
  obtain ⟨hlow, hup⟩ := exact_value_of_certificate hadj htn hdeg
    (fun k hk => hval k hk) hosc
  rw [← hBP] at hlow hup
  exact ⟨hlow, hup⟩

set_option maxHeartbeats 1000000 in
-- The single proof assembles the whole certification-to-value chain; the
-- accumulated context needs extra heartbeats.
/-- **From a certifying rounding to the exact value.**  If the integer nodes
`tz 0 = 0 < tz 1 < ⋯ < tz d = n − 1` are a floor/ceil rounding of the
Chebyshev targets whose oscillating interpolant certifies (`|D_P(z)| ≤ 1` at
every integer `z ∈ [0, n−1]`), then `conj:rounding`'s value form holds at
`(n, d)`: `lem:cert` (`exact_value_of_certificate`) converts the certificate
into the exact optimum `α_d = 2/(1 + B_P)`.  Only *strict* monotonicity of the
nodes is needed — no gap hypothesis — so this serves both the threshold
regime (`rounding_conjecture_explicit`) and the small-degree constructions
(`four_conjecture`). -/
theorem value_of_certifying_rounding {n d : ℕ} {tz : ℕ → ℤ}
    (hgapZ : ∀ i, i < d → tz i < tz (i + 1)) (htz0 : tz 0 = 0)
    (htzd : tz d = (n : ℤ) - 1)
    (hroundz : ∀ k, 0 < k → k < d →
      tz k = ⌊((n : ℝ) - 1) * Real.sin (k * Real.pi / (2 * d)) ^ 2⌋ ∨
      tz k = ⌈((n : ℝ) - 1) * Real.sin (k * Real.pi / (2 * d)) ^ 2⌉)
    (hcert : ∀ z : ℤ, 0 ≤ z → z ≤ (n : ℤ) - 1 →
      |(DP d (fun i => (tz i : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1) :
    RoundingConjectureValue n d := by
  set N : ℤ := (n : ℤ) - 1 with hNdef
  have hkey : ∀ i j : ℕ, i + j ≤ d → tz i ≤ tz (i + j) := by
    intro i j
    induction j with
    | zero => intro _; simp
    | succ m ih =>
      intro hij
      have h1 := ih (by omega)
      have h2 := hgapZ (i + m) (by omega)
      rw [show i + (m + 1) = i + m + 1 from by omega]
      omega
  have hnn : ∀ k, k ≤ d → 0 ≤ tz k := by
    intro k hk
    have h := hkey 0 k (by omega)
    rw [htz0] at h
    simpa using h
  -- the `ℕ`-valued node sequence
  set t' : ℕ → ℕ := fun k => (tz k).toNat with ht'def
  have hcast : ∀ k, k ≤ d → ((t' k : ℕ) : ℤ) = tz k := by
    intro k hk
    show ((tz k).toNat : ℤ) = tz k
    exact Int.toNat_of_nonneg (hnn k hk)
  have hadj : ∀ k, k < d → t' k < t' (k + 1) := by
    intro k hk
    have h2 := hgapZ k hk
    have hc1 := hcast k (by omega)
    have hc2 := hcast (k + 1) (by omega)
    omega
  have htn : ∀ k, k ≤ d → t' k < n := by
    intro k hk
    have h1 := hkey k (d - k) (by omega)
    rw [show k + (d - k) = d from by omega] at h1
    have hc := hcast k hk
    omega
  -- the oscillating interpolant, transported to `ℕ` nodes
  have hDeq : DP d (fun i => ((t' i : ℕ) : ℝ)) = DP d (fun i => (tz i : ℝ)) :=
    DP_congr fun i hi => by
      have hid : i ≤ d := by have := Finset.mem_range.mp hi; omega
      exact_mod_cast hcast i hid
  have hosc : ∀ z : ℕ, z < n →
      |(DP d (fun i => ((t' i : ℕ) : ℝ))).eval ((z : ℕ) : ℝ)| ≤ 1 := by
    intro z hz
    rw [hDeq]
    have h1 : (0 : ℤ) ≤ (z : ℤ) := Int.natCast_nonneg z
    have h2 : (z : ℤ) ≤ N := by omega
    simpa using hcert (z : ℤ) h1 h2
  -- `lem:cert`: certification gives the exact optimum
  obtain ⟨hlow, hup⟩ := value_halves_of_certified hadj htn hosc
  -- assemble the witness
  have ht'0 : t' 0 = 0 := by
    show (tz 0).toNat = 0
    rw [htz0]
    rfl
  have ht'd1 : t' d + 1 = n := by
    have hc := hcast d (le_refl d)
    omega
  have hround' : ∀ k, 0 < k → k < d →
      ((t' k : ℕ) : ℤ) = ⌊((n : ℝ) - 1) * Real.sin (k * Real.pi / (2 * d)) ^ 2⌋ ∨
      ((t' k : ℕ) : ℤ) = ⌈((n : ℝ) - 1) * Real.sin (k * Real.pi / (2 * d)) ^ 2⌉ := by
    intro k hk0 hkd
    rw [hcast k hkd.le]
    exact hroundz k hk0 hkd
  exact ⟨t', ht'0, ht'd1, hround', hlow, hup⟩

/-- **The rounding conjecture's value form holds for `n − 1 ≥ (39/10)d²`**
(`cor:explicit` at the `3.9d²` threshold): a certifying rounding exists
(`exists_certifying_rounding`), it is strictly increasing (`rounding_gaps`),
and `value_of_certifying_rounding` converts its certificate into the exact
optimum. -/
theorem rounding_conjecture_explicit {n d : ℕ} (hd : 3 ≤ d)
    (hn : 39 / 10 * (d : ℝ) ^ 2 ≤ (n : ℝ) - 1) :
    RoundingConjectureValue n d := by
  have hNr : (((n : ℤ) - 1 : ℤ) : ℝ) = (n : ℝ) - 1 := by push_cast; ring
  obtain ⟨tz, htz0, htzd, hroundz, hcert⟩ :=
    exists_certifying_rounding (d := d) (N := (n : ℤ) - 1) hd (by rw [hNr]; exact hn)
  -- gaps ≥ 2, hence in particular strict monotonicity
  have hgapZ : ∀ i, i < d → tz i + 2 ≤ tz (i + 1) :=
    rounding_gaps (s := fun k => (((n : ℤ) - 1 : ℤ) : ℝ) *
        Real.sin (k * Real.pi / (2 * d)) ^ 2)
      (fun k => rfl) hd (by rw [hNr]; exact hn) htz0 htzd hroundz
  refine value_of_certifying_rounding (fun i hi => by have := hgapZ i hi; omega)
    htz0 htzd (fun k hk0 hkd => ?_) hcert
  have h := hroundz k hk0 hkd
  rwa [hNr] at h

/-- **`cor:eventual`, value form**: for every fixed degree `d ≥ 3`, the
rounding conjecture's value form holds for all but finitely many `n` —
explicitly, for every `n ≥ 4d² + 2`. -/
theorem eventual_rounding_conjecture {d : ℕ} (hd : 3 ≤ d) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → RoundingConjectureValue n d := by
  refine ⟨4 * d ^ 2 + 2, fun n hn => rounding_conjecture_explicit hd ?_⟩
  have h1 : ((4 * d ^ 2 + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast at h1
  nlinarith [sq_nonneg (d : ℝ)]

end ApproxDegOr
