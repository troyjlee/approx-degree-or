import ApproxDegOr.Rounding.ForcedCells

/-! # Exact half-grid comparisons by the integer Chebyshev recurrence -/

namespace ApproxDegOr.Forced
open Real
structure RankState where
  prev : ℤ
  curr : ℤ
  crossings : ℕ
  deriving Repr

def signChange (j : ℕ) (z : ℤ) : Bool :=
  if Even j then decide (z < 0) else decide (0 < z)

def rankState (N m : ℕ) : ℕ → RankState
  | 0 => ⟨0, 1, 0⟩
  | r + 1 =>
    let s := rankState N m r
    let z := 2 * ((N : ℤ) - m) * s.curr - (N : ℤ) ^ 2 * s.prev
    ⟨s.curr, z, if signChange s.crossings z then s.crossings + 1 else s.crossings⟩

private lemma signChange_iff (j : ℕ) (z : ℤ) :
    signChange j z = true ↔ (-1 : ℝ) ^ j * z < 0 := by
  rw [signChange, neg_one_pow_eq_ite]
  by_cases e : Even j <;> simp [e]

private lemma wave (j : ℕ) (t : ℝ) : sin t = (-1 : ℝ) ^ j * sin (t - j * π) := by
  rw [← sin_add_nat_mul_pi, sub_add_cancel]

private lemma sin_step (r : ℕ) (θ : ℝ) :
    2 * cos θ * sin (((r : ℝ) + 1) * θ) - sin (r * θ) = sin (((r : ℝ) + 2) * θ) := by
  have e := sin_add_sin (((r : ℝ) + 2) * θ) (r * θ)
  rw [show (((r : ℝ) + 2) * θ + r * θ) / 2 = (r + 1) * θ by ring,
    show (((r : ℝ) + 2) * θ - r * θ) / 2 = θ by ring] at e
  linarith

/-- The two integers are scaled U-polynomials, and the crossing count is the index
of the half-open angular interval containing (r+1)θ. A zero at its right end is
assigned to the preceding interval, exactly as when zeros are omitted from the signs. -/
theorem rank_invariant {N m : ℕ} {θ : ℝ} (hN : 0 < N) (hθ : 0 < θ) (hπ : θ < π)
    (cosine : (N : ℝ) * cos θ = N - m) (r : ℕ) :
    let s := rankState N m r
    (s.prev : ℝ) * N * sin θ = (N : ℝ) ^ r * sin (r * θ) ∧
    (s.curr : ℝ) * sin θ = (N : ℝ) ^ r * sin (((r : ℝ) + 1) * θ) ∧
    (s.crossings : ℝ) * π < ((r : ℝ) + 1) * θ ∧ ((r : ℝ) + 1) * θ ≤ (s.crossings + 1 : ℝ) * π := by
  have sinpos := sin_pos_of_pos_of_lt_pi hθ hπ
  induction r with
  | zero => simpa [rankState] using And.intro hθ hπ.le
  | succ r ih =>
    let s := rankState N m r
    let z : ℤ := 2 * ((N : ℤ) - m) * s.curr - (N : ℤ) ^ 2 * s.prev
    let t := ((r : ℝ) + 2) * θ
    obtain ⟨prev, curr, lo, hi⟩ := ih
    change (s.prev : ℝ) * N * sin θ = _ at prev
    change (s.curr : ℝ) * sin θ = _ at curr
    change (s.crossings : ℝ) * π < _ at lo
    change _ ≤ ((s.crossings : ℝ) + 1) * π at hi
    have next : (z : ℝ) * sin θ = (N : ℝ) ^ (r + 1) * sin t := by
      dsimp [z, t]; push_cast; rw [pow_succ, ← sin_step, ← cosine]
      linear_combination 2 * (N : ℝ) * cos θ * curr - (N : ℝ) * prev
    change (s.curr : ℝ) * N * sin θ = _ ∧ (z : ℝ) * sin θ = _ ∧ _
    push_cast
    refine ⟨by rw [pow_succ]; linear_combination (N : ℝ) * curr, ?_, ?_⟩
    · convert next using 2
      dsimp [t]; ring_nf
    have et : ((r : ℝ) + 1 + 1) * θ = t := by dsimp [t]; ring
    rw [et]
    change ((if signChange s.crossings z then s.crossings + 1 else s.crossings : ℕ) : ℝ) * π < t ∧
      t ≤ (((if signChange s.crossings z then s.crossings + 1 else s.crossings : ℕ) : ℝ) + 1) * π
    have sign : (-1 : ℝ) ^ s.crossings * (z : ℝ) * sin θ =
        (N : ℝ) ^ (r + 1) * sin (t - s.crossings * π) := by
      have sq : (-1 : ℝ) ^ s.crossings * (-1 : ℝ) ^ s.crossings = 1 := by
        rcases neg_one_pow_eq_or ℝ s.crossings with ee|ee <;> rw [ee] <;> norm_num
      calc
        _ = (-1 : ℝ) ^ s.crossings * ((N : ℝ) ^ (r + 1) * sin t) := by
          linear_combination (-1 : ℝ) ^ s.crossings * next
        _ = _ := by
          rw [wave s.crossings t]
          linear_combination (N : ℝ) ^ (r + 1) * sin (t - s.crossings * π) * sq
    have ht0 : (s.crossings : ℝ) * π < t := by dsimp [t]; linarith
    have ht2 : t < ((s.crossings : ℝ) + 2) * π := by dsimp [t]; linarith
    have powpos : 0 < (N : ℝ) ^ (r + 1) := by positivity
    by_cases same : t ≤ ((s.crossings : ℝ) + 1) * π
    · have sn := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ t - s.crossings * π)
          (by linarith : t - s.crossings * π ≤ π)
      have sz : 0 ≤ (-1 : ℝ) ^ s.crossings * (z : ℝ) :=
        nonneg_of_mul_nonneg_left (sign ▸ mul_nonneg powpos.le sn) sinpos
      have no : signChange s.crossings z ≠ true := fun hz =>
        (not_lt_of_ge sz) ((signChange_iff ..).mp hz)
      simpa [no] using And.intro ht0 same
    · have sn := sin_pos_of_pos_of_lt_pi (by linarith : 0 < t - ((s.crossings : ℝ) + 1) * π)
          (by linarith : t - ((s.crossings : ℝ) + 1) * π < π)
      have eq : sin (t - s.crossings * π) = -sin (t - ((s.crossings : ℝ) + 1) * π) := by
        rw [← sin_add_pi, show t - ((s.crossings : ℝ) + 1) * π + π = t - s.crossings * π by ring]
      have sz : (-1 : ℝ) ^ s.crossings * (z : ℝ) < 0 :=
        neg_of_mul_neg_left (sign ▸ mul_neg_of_pos_of_neg powpos (by rw [eq]; linarith)) sinpos.le
      have yes := (signChange_iff ..).mpr sz
      simp [yes]; constructor <;> linarith

def halfCompare (N d k m : ℕ) : Ordering :=
  if m = 0 then .gt else if 2 * N ≤ m then .lt else
    let s := rankState N m (d - 1)
    if k ≤ s.crossings then .lt
    else if s.curr = 0 ∧ k = s.crossings + 1 then .eq else .gt

/-- Which side of m/2 contains the kth interior extremum, including equality. -/
theorem halfCompare_correct {n d k m : ℕ} (hn : 1 < n) (hk : 0 < k) (hd : k < d) :
    halfCompare (n - 1) d k m =
      (if sNode n d k < (m : ℝ) / 2 then .lt
        else if sNode n d k = (m : ℝ) / 2 then .eq else .gt) := by
  let N := n - 1
  have hN : 0 < N := by dsimp [N]; omega
  have Nval : (N : ℝ) = n - 1 := by dsimp [N]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have D : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let a := (k : ℝ) * π / d
  have aa : 0 < a := by dsimp [a]; positivity
  have ab : a < π := by
    dsimp [a]; rw [div_lt_iff₀ D, mul_comm π]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hd) pi_pos
  have form : sNode n d k = (N : ℝ) / 2 * (1 - cos a) := by simp only [sNode, Nval, a]
  have cp := strictAntiOn_cos
    (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, pi_pos.le⟩) ⟨aa.le, ab.le⟩ aa
  have cm := strictAntiOn_cos (show a ∈ Set.Icc 0 π from ⟨aa.le, ab.le⟩) ⟨pi_pos.le, le_rfl⟩ ab
  rw [cos_zero] at cp; rw [cos_pi] at cm
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have lower : 0 < sNode n d k := by rw [form]; exact mul_pos (by positivity) (sub_pos.mpr cp)
  have upper : sNode n d k < N := by
    rw [form]; nlinarith [mul_pos hNR (show 0 < 1 + cos a by linarith)]
  change halfCompare N d k m = _
  unfold halfCompare
  by_cases m0 : m = 0
  · subst m; simp [not_lt_of_ge lower.le, lower.ne']
  rw [if_neg m0]
  by_cases endp : 2 * N ≤ m
  · rw [if_pos endp]
    have b : 2 * (N : ℝ) ≤ m := by exact_mod_cast endp
    rw [if_pos (by linarith)]
  · rw [if_neg endp]
    let θ := arccos (1 - (m : ℝ) / N)
    have arg : -1 < 1 - (m : ℝ) / N ∧ 1 - (m : ℝ) / N < 1 := by
      have ml : (m : ℝ) < 2 * N := by exact_mod_cast (lt_of_not_ge endp)
      have mz : (0 : ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero m0)
      constructor
      · have := (div_lt_iff₀ hNR).mpr ml; linarith
      · have := div_pos mz hNR; linarith
    have θ0 := arccos_pos.mpr arg.2
    have θπ := arccos_lt_pi.mpr arg.1
    have cosine : (N : ℝ) * cos θ = N - m := by
      rw [show cos θ = _ from cos_arccos arg.1.le arg.2.le]; field_simp
    let s := rankState N m (d - 1)
    have sub : ((d - 1 : ℕ) : ℝ) + 1 = d := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
    obtain ⟨_, val, lo, hi⟩ := rank_invariant hN θ0 θπ cosine (d - 1)
    rw [sub] at val lo hi
    change (s.curr : ℝ) * sin θ = _ at val
    change (s.crossings : ℝ) * π < d * θ at lo
    change (d : ℝ) * θ ≤ ((s.crossings : ℝ) + 1) * π at hi
    have edge : s.curr = 0 ↔ (d : ℝ) * θ = ((s.crossings : ℝ) + 1) * π := by
      have powpos : 0 < (N : ℝ) ^ (d - 1) := by positivity
      have sn := sin_pos_of_pos_of_lt_pi θ0 θπ
      constructor
      · intro zero
        by_contra ne
        have gap := lt_of_le_of_ne hi ne
        have positive := sin_pos_of_pos_of_lt_pi (by linarith : 0 < d * θ - s.crossings * π)
          (by linarith : d * θ - s.crossings * π < π)
        have nz : sin ((d : ℝ) * θ) ≠ 0 := by
          rw [wave s.crossings]; exact mul_ne_zero (by simp) positive.ne'
        rw [zero, Int.cast_zero, zero_mul] at val
        exact (mul_ne_zero powpos.ne' nz) val.symm
      · intro eq
        have trig : sin ((d : ℝ) * θ) = 0 := by
          rw [eq, show ((s.crossings : ℝ) + 1) * π = π + (s.crossings : ℝ) * π by ring,
            sin_add_nat_mul_pi, sin_pi, mul_zero]
        rw [trig, mul_zero] at val
        exact_mod_cast (mul_eq_zero.mp val).resolve_right sn.ne'
    have same : (m : ℝ) / 2 = (N : ℝ) / 2 * (1 - cos θ) := by linarith only [cosine]
    have ltAngle : sNode n d k < (m : ℝ) / 2 ↔ (k : ℝ) * π < d * θ := by
      rw [form, same, mul_lt_mul_iff_right₀ (by positivity : 0 < (N : ℝ) / 2), sub_lt_sub_iff_left]
      constructor
      · intro e; have e' : a < θ := by
          by_contra! rev
          exact (not_lt_of_ge (strictAntiOn_cos.antitoneOn ⟨θ0.le, θπ.le⟩ ⟨aa.le, ab.le⟩ rev)) e
        simpa [a, mul_comm (d : ℝ) θ] using (div_lt_iff₀ D).mp e'
      · intro e; apply strictAntiOn_cos ⟨aa.le, ab.le⟩ ⟨θ0.le, θπ.le⟩
        exact (div_lt_iff₀ D).mpr (by linarith)
    have eqAngle : sNode n d k = (m : ℝ) / 2 ↔ (k : ℝ) * π = d * θ := by
      rw [form, same, mul_right_inj' (by positivity : (N : ℝ) / 2 ≠ 0), sub_right_inj]
      constructor
      · intro e; have e' := strictAntiOn_cos.injOn ⟨aa.le, ab.le⟩ ⟨θ0.le, θπ.le⟩ e
        exact (div_eq_iff D.ne').mp e' |>.trans (mul_comm ..)
      · intro e; apply congrArg cos; exact (div_eq_iff D.ne').mpr (by linarith)
    change (if k ≤ s.crossings then _ else if s.curr = 0 ∧ k = s.crossings + 1 then _ else _) = _
    simp only [ltAngle, eqAngle, edge]
    by_cases first : k ≤ s.crossings
    · have le : (k : ℝ) * π ≤ s.crossings * π :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast first) pi_pos.le
      simp [first, le.trans_lt lo]
    · have next : s.crossings + 1 ≤ k := by omega
      have le : ((s.crossings : ℝ) + 1) * π ≤ k * π :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast next) pi_pos.le
      rw [if_neg first, if_neg (not_lt_of_ge (hi.trans le))]
      by_cases eq : k = s.crossings + 1
      · subst k; push_cast; simp [eq_comm]
      · have gt : ((s.crossings : ℝ) + 1) * π < k * π :=
          mul_lt_mul_of_pos_right (by exact_mod_cast (show s.crossings + 1 < k by omega)) pi_pos
        simp [eq, (hi.trans_lt gt).ne']

end ApproxDegOr.Forced
