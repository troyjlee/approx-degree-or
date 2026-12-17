#!/usr/bin/env python3
"""Exact check of the face-sign inequalities of [Lee] in degrees 3..6 (`sec:low`).

For each degree d = 3, 4, 5, 6 and interior indices j != k the script takes the closed forms of
`lem:low-closed` of [Lee] (cosines c_j = cos(j pi/d), e = 1 - c_1):

    W_kj  >= e (1 - c_k^2) / ((1 - c_j^2) |c_k - c_j|)                     (weights)
    w_kj  >= (e/2) |3 c_j/(1 - c_j^2) + 2/(c_k - c_j)|                      (cross slopes)
    U_k   >= (e/2) 3|c_k| / (1 - c_k^2)                                     (first reciprocal sums)
    S_k   >= e^2 (12 (d^2-4)(1 - c_k^2) - 99 c_k^2) / (36 (1 - c_k^2)^2)    (second reciprocal sums)

rounds each up to four decimals, and checks in exact rational interval arithmetic (sqrt 2, 3, 5
enclosed in intervals of width 2^-200) that the rounded constants dominate the closed forms.  It
then evaluates the two margins of every row exactly in rational arithmetic:

    upper  r_k - Delta_k - sum_{j<k} W_kj M(w_kj, r_j)    (Delta_k replaced by 0 when k = d-1)
    lower  r_k - Delta_k - sum_{j>k} W_kj M(w_kj, r_j)    (Delta_k replaced by 0 when k = 1)

with M and Delta as in `lem:general` of [Lee], using E(z) = 1+z+z^2/2+z^3/6+5z^4/96.
Every margin must be positive.  These are exactly the inequalities of the Lean structure
PM.LowTable; with --lean PATH the script also writes the Lean file LowDegreeTables.lean that
proves them for the same constants.

Run:  python3 face_signs_small_degree.py [--lean PATH]
"""
import sys

from fractions import Fraction as F
from math import isqrt, ceil, floor

class I:
    def __init__(s, lo, hi=None):
        s.lo = F(lo); s.hi = F(lo if hi is None else hi); assert s.lo <= s.hi
    @staticmethod
    def of(x): return x if isinstance(x, I) else I(x)
    def __add__(s, o): o = I.of(o); return I(s.lo+o.lo, s.hi+o.hi)
    __radd__ = __add__
    def __neg__(s): return I(-s.hi, -s.lo)
    def __sub__(s, o): return s + (-I.of(o))
    def __rsub__(s, o): return I.of(o) - s
    def __mul__(s, o):
        o = I.of(o); p = [s.lo*o.lo, s.lo*o.hi, s.hi*o.lo, s.hi*o.hi]; return I(min(p), max(p))
    __rmul__ = __mul__
    def __pow__(s, n):
        r = I(1)
        for _ in range(n): r = r*s
        return r

def sqrtI(n, bits=200):
    r = isqrt(n << (2*bits)); return I(F(r, 1 << bits), F(r+1, 1 << bits))

def cosines(d):
    if d == 3: return [I(F(1,2)), I(F(-1,2))]
    if d == 4:
        y = sqrtI(2); return [y*F(1,2), I(0), -(y*F(1,2))]
    if d == 5:
        y = sqrtI(5); return [(1+y)*F(1,4), (y-1)*F(1,4), (1-y)*F(1,4), -((1+y)*F(1,4))]
    if d == 6:
        y = sqrtI(3); return [y*F(1,2), I(F(1,2)), I(0), I(F(-1,2)), -(y*F(1,2))]

def radius(mm):
    return F(17,100) if mm <= 1 else F(32,100) if mm == 2 else F(41,100) if mm == 3 else F(44,100)

def expUpper(x): return 1 + x + x**2/2 + x**3/6 + 5*x**4/96
def crossPrimitive(a, x): return x**2/2 + a*x**3/3 + a**2*x**4/8 + a**3*x**5/30 + 5*a**4*x**6/576
def crossMean(A, r): return (crossPrimitive(A, F(1,2)+r) + crossPrimitive(A, F(1,2)-r))/2
def diagError(U, S, r):
    R = F(1,2) + r
    return (expUpper(R*U) - 1)/R/2*(r**2 + F(1,4)) + S/(2*(1 - R/2))/6*(R**3 + (F(1,2)-r)**3)

DEN = 10000
def up(x):  # rational upper bound with slack
    return F(ceil(x*DEN) + 1, DEN)

def table(d):
    m = d - 1
    c = cosines(d)
    cf = [float(ci.lo) for ci in c]
    e = 1 - c[0]; ef = 1 - cf[0]
    rad = [radius(min(j+1, m-j)) for j in range(m)]
    ori = lambda k, j: 1 if k < j else -1
    W = [[F(0)]*m for _ in range(m)]; A = [[F(0)]*m for _ in range(m)]
    U = [F(0)]*m; S = [F(0)]*m
    for k in range(m):
        U[k] = up(ef*3*abs(cf[k])/(2*(1-cf[k]**2)))
        S[k] = up(ef**2*(12*(d*d-4)*(1-cf[k]**2) - 99*cf[k]**2)/(36*(1-cf[k]**2)**2))
        for j in range(m):
            if j == k: continue
            W[k][j] = up(ef*(1-cf[k]**2)/((1-cf[j]**2)*abs(cf[k]-cf[j])))
            num = 3*cf[j]*(cf[k]-cf[j]) + 2*(1-cf[j]**2)
            A[k][j] = up(ef*abs(num)/(2*(1-cf[j]**2)*abs(cf[k]-cf[j])))
    # exact checks of the polynomial fields: lhs <= rhs means (rhs - lhs).lo >= 0
    def ok(lhs, rhs): return (I.of(rhs) - I.of(lhs)).lo > 0
    worst = 1
    for k in range(m):
        assert ok(e*(3*c[k]), 2*U[k]*(1-c[k]**2)) and ok(-(e*(3*c[k])), 2*U[k]*(1-c[k]**2)), (d,k,'U')
        assert ok(e**2*(12*(d*d-4)*(1-c[k]**2) - 99*c[k]**2), 36*S[k]*(1-c[k]**2)**2), (d,k,'S')
        assert (F(1,2)+rad[k])*U[k] <= 1
        for j in range(m):
            if j == k: continue
            D = (1-c[j]**2)*(ori(k,j)*(c[k]-c[j]))
            assert ok(e*(1-c[k]**2), W[k][j]*D), (d,k,j,'W')
            num = 3*c[j]*(c[k]-c[j]) + 2*(1-c[j]**2)
            assert ok(e*num, 2*A[k][j]*D) and ok(-(e*num), 2*A[k][j]*D), (d,k,j,'A')
            assert A[k][j] >= 0 and A[k][j]*(F(1,2)+rad[j]) <= 1
        upv = sum(W[k][j]*crossMean(A[k][j], rad[j]) for j in range(k)) + (0 if k+1 == m else diagError(U[k], S[k], rad[k]))
        lov = sum(W[k][j]*crossMean(A[k][j], rad[j]) for j in range(k+1, m)) + (0 if k == 0 else diagError(U[k], S[k], rad[k]))
        assert upv < rad[k] and lov < rad[k], (d, k, float(rad[k]-upv), float(rad[k]-lov))
        worst = min(worst, rad[k]-upv, rad[k]-lov)
        left = sum(W[k][j]*crossMean(A[k][j], rad[j]) for j in range(k))
        right = sum(W[k][j]*crossMean(A[k][j], rad[j]) for j in range(k+1, m))
        delta = diagError(U[k], S[k], rad[k])
        print(f"{d} {k+1}  {float(rad[k]):.2f}  {fmt_up(delta)}   {fmt_up(left)}   {fmt_up(right)}    "
              f"{fmt_down(rad[k]-upv)}    {fmt_down(rad[k]-lov)}")
    return W, A, U, S, worst

def fr(x):  # a rational as a Lean literal
    x = F(x)
    return f"{x.numerator}" if x.denominator == 1 else f"{x.numerator} / {x.denominator}"
def vec(v): return "![" + ", ".join(fr(x) for x in v) + "]"
def mat(M): return "![" + ",\n    ".join(vec(r) for r in M) + "]"

def write_lean(T, path):
    cosv = {3: "![1 / 2, -(1 / 2)]",
            4: "![√2 / 2, 0, -(√2 / 2)]",
            5: "![(1 + √5) / 4, (√5 - 1) / 4, (1 - √5) / 4, -((1 + √5) / 4)]",
            6: "![√3 / 2, 1 / 2, 0, -(1 / 2), -(√3 / 2)]"}
    evals = {3: "1 / 2", 4: "1 - √2 / 2", 5: "1 - (1 + √5) / 4", 6: "1 - √3 / 2"}
    roots = {4: ("2", "1414213562 / 1000000000", "1414213563 / 1000000000"),
             5: ("5", "2236067977 / 1000000000", "2236067978 / 1000000000"),
             6: ("3", "1732050807 / 1000000000", "1732050808 / 1000000000")}
    radv = {3: "![17 / 100, 17 / 100]", 4: "![17 / 100, 32 / 100, 17 / 100]",
            5: "![17 / 100, 32 / 100, 32 / 100, 17 / 100]",
            6: "![17 / 100, 32 / 100, 41 / 100, 32 / 100, 17 / 100]"}
    names = {3: "three", 4: "four", 5: "five", 6: "six"}
    L = []
    L.append('''import ApproxDegOr.Rounding.LowDegreeFaces

/-!
# Face signs in degrees three to six

For each degree `d = 3, 4, 5, 6` this file gives explicit constants satisfying `LowTable`:
the cosines `cos(jπ/d)` lie in `ℚ`, `ℚ(√2)`, `ℚ(√5)`, `ℚ(√3)`, every table inequality is a
polynomial inequality in one square root, and the margins are rational comparisons. The
constants were generated by a script that rounds the closed forms at `s_1 = 1` up to four
decimals and checks every field in exact rational interval arithmetic.
-/

namespace ApproxDegOr.PairedMoments
open Finset Real
noncomputable section

theorem cos_two_pi_div_three' : cos (2 * π / 3) = -(1 / 2) := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]

theorem cos_two_pi_div_four : cos (2 * π / 4) = 0 := by
  rw [show 2 * π / 4 = π / 2 by ring, cos_pi_div_two]

theorem cos_three_pi_div_four : cos (3 * π / 4) = -(√2 / 2) := by
  rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]

theorem cos_two_pi_div_five' : cos (2 * π / 5) = (√5 - 1) / 4 := by
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul, cos_pi_div_five]
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  ring_nf; rw [h]; ring

theorem cos_three_pi_div_five : cos (3 * π / 5) = (1 - √5) / 4 := by
  rw [show 3 * π / 5 = π - 2 * π / 5 by ring, cos_pi_sub, cos_two_pi_div_five']; ring

theorem cos_four_pi_div_five : cos (4 * π / 5) = -((1 + √5) / 4) := by
  rw [show 4 * π / 5 = π - π / 5 by ring, cos_pi_sub, cos_pi_div_five]

theorem cos_two_pi_div_six : cos (2 * π / 6) = 1 / 2 := by
  rw [show 2 * π / 6 = π / 3 by ring, cos_pi_div_three]

theorem cos_three_pi_div_six : cos (3 * π / 6) = 0 := by
  rw [show 3 * π / 6 = π / 2 by ring, cos_pi_div_two]

theorem cos_four_pi_div_six : cos (4 * π / 6) = -(1 / 2) := by
  rw [show 4 * π / 6 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]

theorem cos_five_pi_div_six : cos (5 * π / 6) = -(√3 / 2) := by
  rw [show 5 * π / 6 = π - π / 6 by ring, cos_pi_sub, cos_pi_div_six]
''')
    for d in range(3, 7):
        m = d - 1; t = T[d]; nm = names[d]
        L.append(f"/-! ## Degree {d} -/\n")
        L.append(f"theorem unitCos_deg_{nm} :\n    unitCos {m} = {cosv[d]} := by\n"
                 f"  funext j; fin_cases j <;> norm_num [unitCos, cos_two_pi_div_three', cos_two_pi_div_four,\n"
                 f"    cos_three_pi_div_four, cos_two_pi_div_five', cos_three_pi_div_five, cos_four_pi_div_five,\n"
                 f"    cos_two_pi_div_six, cos_three_pi_div_six, cos_four_pi_div_six, cos_five_pi_div_six]\n")
        L.append(f"theorem unitE_deg_{nm} : unitE {m} = {evals[d]} := by norm_num [unitE]\n")
        L.append(f"theorem radii_deg_{nm} : radii {m} = {radv[d]} := by\n"
                 f"  funext j; fin_cases j <;> norm_num [radii, radius]\n")
        L.append(f"/-- Weights for degree {d}. -/\ndef lowW{d} : Fin {m} → Fin {m} → ℝ :=\n  {mat(t['W'])}\n")
        L.append(f"/-- Cross slopes for degree {d}. -/\ndef lowA{d} : Fin {m} → Fin {m} → ℝ :=\n  {mat(t['A'])}\n")
        L.append(f"/-- First reciprocal sums for degree {d}. -/\ndef lowU{d} : Fin {m} → ℝ := {vec(t['U'])}\n")
        L.append(f"/-- Second reciprocal sums for degree {d}. -/\ndef lowS{d} : Fin {m} → ℝ := {vec(t['S'])}\n")
        su = {3: "Fin.sum_univ_two", 4: "Fin.sum_univ_three", 5: "Fin.sum_univ_four", 6: "Fin.sum_univ_five"}[d]
        cs = f"unitCos_deg_{nm}"; es = f"unitE_deg_{nm}"; rs = f"radii_deg_{nm}"
        if d in roots:
            a, lo, hi = roots[d]
            L.append(f"""theorem sqrt_facts_deg_{nm} : √{a} ^ 2 = {a} ∧ √{a} ^ 3 = {a} * √{a} ∧ √{a} ^ 4 = {a} ^ 2 ∧
    ({lo} : ℝ) < √{a} ∧ √{a} < {hi} := by
  have h2 : √{a} ^ 2 = {a} := Real.sq_sqrt (by norm_num)
  refine ⟨h2, by rw [pow_succ, h2], by rw [show √{a} ^ 4 = (√{a} ^ 2) ^ 2 by ring, h2], ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num
""")
            facts = f"  obtain ⟨h2, h3, h4, hlo, hhi⟩ := sqrt_facts_deg_{nm}\n"
        else:
            facts = ""
        TT = f"LowTable {m} lowW{d} lowA{d} lowU{d} lowS{d}"
        pre = f"theorem low{d}_"
        def fld(name, typ, body):
            L.append(f"{pre}{name} :\n    {typ} := by\n{body}")
        cw = f"(1 - unitCos {m} j ^ 2) *\n      (ori k j * (unitCos {m} k - unitCos {m} j))"
        fld("weight", f"∀ k j, k ≠ j → unitE {m} * (1 - unitCos {m} k ^ 2) ≤\n      lowW{d} k j * ({cw})",
            facts + f"""  intro k j hkj; rw [{cs}, {es}]
  fin_cases k <;> fin_cases j <;> first | exact absurd rfl hkj |
    (simp [ori, lowW{d}]; linarith)
""")
        fld("cross_up", f"∀ k j, k ≠ j → unitE {m} * crossNum {m} k j ≤\n      2 * lowA{d} k j * ({cw})",
            facts + f"""  intro k j hkj; simp only [crossNum]; rw [{cs}, {es}]
  fin_cases k <;> fin_cases j <;> first | exact absurd rfl hkj |
    (simp [ori, lowA{d}]; linarith)
""")
        fld("cross_lo", f"∀ k j, k ≠ j → -(unitE {m} * crossNum {m} k j) ≤\n      2 * lowA{d} k j * ({cw})",
            facts + f"""  intro k j hkj; simp only [crossNum]; rw [{cs}, {es}]
  fin_cases k <;> fin_cases j <;> first | exact absurd rfl hkj |
    (simp [ori, lowA{d}]; linarith)
""")
        fld("recip_up", f"∀ k, unitE {m} * (3 * unitCos {m} k) ≤ 2 * lowU{d} k * (1 - unitCos {m} k ^ 2)",
            facts + f"""  intro k; rw [{cs}, {es}]
  fin_cases k <;> simp [lowU{d}] <;> linarith
""")
        fld("recip_lo", f"∀ k, -(unitE {m} * (3 * unitCos {m} k)) ≤ 2 * lowU{d} k * (1 - unitCos {m} k ^ 2)",
            facts + f"""  intro k; rw [{cs}, {es}]
  fin_cases k <;> simp [lowU{d}] <;> linarith
""")
        fld("squares", f"∀ k, unitE {m} ^ 2 * (12 * (((({m} : ℕ) : ℝ) + 1) ^ 2 - 4) * (1 - unitCos {m} k ^ 2) -\n      99 * unitCos {m} k ^ 2) ≤ 36 * lowS{d} k * (1 - unitCos {m} k ^ 2) ^ 2",
            facts + f"""  intro k; rw [{cs}, {es}]
  fin_cases k <;> norm_num [lowS{d}]{"" if d == 3 else " <;> linarith"}
""")
        fld("slope_nonneg", f"∀ k j : Fin {m}, k ≠ j → 0 ≤ lowA{d} k j",
            f"""  intro k j hkj
  fin_cases k <;> fin_cases j <;> first | exact absurd rfl hkj |
    (simp only [Fin.reduceFinMk, lowA{d}, Matrix.cons_val]; norm_num)
""")
        fld("slope_le", f"∀ k j : Fin {m}, k ≠ j → lowA{d} k j * (1 / 2 + radii {m} j) ≤ 1",
            f"""  intro k j hkj; rw [{rs}]
  fin_cases k <;> fin_cases j <;> first | exact absurd rfl hkj |
    (simp only [Fin.reduceFinMk, lowA{d}, Matrix.cons_val]; norm_num)
""")
        fld("recip_le", f"∀ k : Fin {m}, (1 / 2 + radii {m} k) * lowU{d} k ≤ 1",
            f"""  intro k; rw [{rs}]
  fin_cases k <;> simp only [Fin.reduceFinMk, lowU{d}, Matrix.cons_val] <;> norm_num
""")
        for nmf, filt, cond in [("upper", "(· < k)", f"k.val + 1 = {m}"), ("lower", "(k < ·)", "k.val = 0")]:
            fld(nmf, f"∀ k, (∑ j ∈ univ.filter {filt}, lowW{d} k j * crossMean (lowA{d} k j) (radii {m} j)) +\n      (if {cond} then 0 else diagError (lowU{d} k) (lowS{d} k) (radii {m} k)) < radii {m} k",
                f"""  intro k; rw [{rs}]
  fin_cases k <;> simp only [Finset.sum_filter, {su}, Fin.reduceFinMk, lowW{d}, lowA{d},
    lowU{d}, lowS{d}, Matrix.cons_val, Fin.lt_def] <;>
    norm_num [crossMean, diagError, crossPrimitive, expUpper]
""")
        L.append(f"""theorem lowTable_deg_{nm} : {TT} :=
  ⟨low{d}_weight, low{d}_cross_up, low{d}_cross_lo, low{d}_recip_up, low{d}_recip_lo,
    low{d}_squares, low{d}_slope_nonneg, low{d}_slope_le, low{d}_recip_le, low{d}_upper,
    low{d}_lower⟩
""")
    L.append('''/-- **Face signs in degrees three to six** for every separated grid. -/
theorem lowDegree_faceSigns {n m : ℕ} (h2 : 2 ≤ m) (h5 : m ≤ 5) (hn : 2 ≤ n)
    (hs : 1 ≤ sNode n (m + 1) 1) : FaceSigns n m := by
  interval_cases m
  · exact faceSigns_of_table le_rfl hn hs lowTable_deg_three
  · exact faceSigns_of_table (by norm_num) hn hs lowTable_deg_four
  · exact faceSigns_of_table (by norm_num) hn hs lowTable_deg_five
  · exact faceSigns_of_table (by norm_num) hn hs lowTable_deg_six

end
end ApproxDegOr.PairedMoments
''')
    open(path, "w").write("\n".join(L))

def fmt_up(x):  # round up to 3 decimals
    return f"{ceil(F(x) * 1000) / 1000:.3f}"

def fmt_down(x):  # round down to 3 decimals
    return f"{floor(F(x) * 1000) / 1000:.3f}"


def main():
    T = {}
    print("d k   r     Delta<=  left<=  right<=  upper>=  lower>=")
    for d in range(3, 7):
        W, A, U, S, worst = table(d)
        T[d] = {"W": W, "A": A, "U": U, "S": S}
    print("all checks passed")
    if "--lean" in sys.argv:
        path = sys.argv[sys.argv.index("--lean") + 1]
        write_lean(T, path)
        print("wrote", path)


if __name__ == "__main__":
    main()
