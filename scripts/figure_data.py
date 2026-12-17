"""Data for the figures of [Lee].

Prints, for pasting into the paper:
  1. n = 200: exact optimal error alpha_d (Remez + exact certificate, from
     or_approx_numerics.py), the upper bound 2/(1+a), the second-order lower
     bound 2(1-eta*)/(1+a-2eta*), the Linial-Nisan bound 2/(1+lambda a), and
     the relative gaps 1 - bound/(2/(1+a)) used in the log-scale panel.
  2. (n, d) = (30, 7): the balanced Chebyshev error, the extrema s_k, and the
     roots of D_P - 1 and D_P + 1 for nearest and for the certifying rounding.
  3. (n, d) = (30, 3): the moment map F of def:moments on a grid of the box of
     centers, and its zero.
Run:  python3 -I figure_data.py
"""
import os
import sys
from fractions import Fraction
from math import acosh, cosh, cos, sin, pi, sqrt, asin, floor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import or_approx_numerics as num  # noqa: E402


def a_of(n, d):
    return cosh(d * acosh((n + 1) / (n - 1)))


def s_of(n, d, k):
    return (n - 1) / 2 * (1 - cos(pi * k / d))


# ----------------------------------------------------------- 1. n = 200
def curve(n=200, dmax=26):
    print(f"% n = {n}; separation s_1 >= 1 holds for d <= "
          f"{pi / (2 * asin(1 / sqrt(n - 1))):.3f}; "
          f"sqrt((n-1)/2) = {sqrt((n - 1) / 2):.3f}; sqrt(n-1) = {sqrt(n - 1):.3f}")
    print("d opt upper sharp analytic gopt gsharp gln gthm")
    for d in range(1, dmax + 1):
        a = a_of(n, d)
        up = 2 / (1 + a)
        alpha, R, is_rounding = num.exact_optimum(n, d)
        opt = float(alpha)
        gopt = 1 - float(alpha * Fraction(1 + a) / 2)
        row = [f"{d}", f"{opt:.6f}", f"{up:.6f}"]
        if d * d < n - 1:
            eta = num.eta_star(n, d)
            sharp = 2 * (1 - eta) / (1 + a - 2 * eta)
            lam = (n - 1) / (n - 1 - d * d)
            ln = 2 / (1 + lam * a)
            row += [f"{sharp:.6f}", f"{ln:.6f}", f"{gopt:.4e}",
                    f"{1 - sharp / up:.4e}", f"{1 - ln / up:.4e}"]
        else:
            row += ["nan", "nan", f"{gopt:.4e}", "nan", "nan"]
        row.append(f"{d**6 / (4 * n**3):.4e}" if 2 * d * d <= n - 1 else "nan")
        print(" ".join(row), f"% rounding={is_rounding}")


# ------------------------------------------------------- 2. (30, 7)
def lagrange_eval(t, vals, x):
    tot = 0.0
    for k, tk in enumerate(t):
        p = 1.0
        for i, ti in enumerate(t):
            if i != k:
                p *= (x - ti) / (tk - ti)
        tot += vals[k] * p
    return tot


def bisect(f, lo, hi, it=200):
    flo = f(lo)
    assert flo * f(hi) <= 0, (lo, hi, flo, f(hi))
    for _ in range(it):
        mid = (lo + hi) / 2
        if f(mid) * flo <= 0:
            hi = mid
        else:
            lo, flo = mid, f(mid)
    return (lo + hi) / 2


def level_roots(n=30, d=7):
    N = n - 1
    a = a_of(n, d)
    print(f"% (n,d)=({n},{d}): a = {a:.6f}, eps = 2/(1+a) = {2 / (1 + a):.6f}")
    s = [s_of(n, d, k) for k in range(d + 1)]
    print("% s_k =", " ".join(f"{x:.4f}" for x in s))
    sig = [(-1) ** (d + k) for k in range(d + 1)]
    for name, t in [("nearest", num.rounded_nodes(n, d)),
                    ("certifying", [0, 1, 6, 11, 18, 23, 28, 29])]:
        D = lambda x, t=t: lagrange_eval(t, sig, x)
        exact = num.interp_vals(n, d, t, exact=True)
        bad = [z for z in range(N + 1) if abs(exact[z]) > 1]
        print(f"% {name}: P = {t}, B_P = {float(exact[n]):.6f}, "
              f"|D_P| > 1 at {bad} with values {[str(exact[z]) for z in bad]}")
        for j in range(1, d):
            lev = sig[j]
            g = lambda x, lev=lev: D(x) - lev
            # second root of D - lev in the unit interval next to the node
            tj = t[j]
            lo_side = g(tj - 0.999) * g(tj - 1e-9) < 0
            hi_side = g(tj + 1e-9) * g(tj + 0.999) < 0
            if hi_side and not lo_side:
                r = bisect(g, tj + 1e-9, tj + 0.999)
            elif lo_side and not hi_side:
                r = bisect(g, tj - 0.999, tj - 1e-9)
            else:
                # search wider (nearest rounding can put the root past an integer)
                cands = []
                for lo, hi in [(tj - 1.5, tj - 1e-9), (tj + 1e-9, tj + 1.5)]:
                    m = 600
                    xs = [lo + (hi - lo) * i / m for i in range(m + 1)]
                    for u, v in zip(xs, xs[1:]):
                        if g(u) * g(v) < 0:
                            cands.append(bisect(g, u, v))
                r = cands
            if isinstance(r, list):
                print(f"%   j={j} level {lev:+d}: node {tj}, other roots {r}")
            else:
                cm, cp = min(r, tj), max(r, tj)
                c = (cm + cp) / 2
                print(f"%   j={j} level {lev:+d}: s_j={s[j]:.4f} pair ({cm:.4f}, {cp:.4f}) "
                      f"center {c:.4f} half-width {(cp - cm) / 2:.4f} "
                      f"|c-s|={abs(c - s[j]):.4f} min over pair of D*lev = "
                      f"{min(D(cm + (cp - cm) * i / 400) * lev for i in range(401)):.5f}")


# ------------------------------------------------------- 3. (30, 3)
def poly_mul(p, q):
    r = [0.0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return r


def cardinal(nodes, k):
    p = [1.0]
    for i, x in enumerate(nodes):
        if i != k:
            p = poly_mul(p, [-x / (nodes[k] - x), 1 / (nodes[k] - x)])
    return p  # coefficients, low degree first


def integral(p, lo, hi):
    return sum(c * (hi ** (i + 1) - lo ** (i + 1)) / (i + 1) for i, c in enumerate(p))


def radius(m):
    return {1: 0.17, 2: 0.32, 3: 0.41}.get(m, 0.44)


def moment_map(n, d, c):
    s = [s_of(n, d, j) for j in range(1, d)]
    q = [cardinal(s, k) for k in range(d - 1)]
    F = []
    for k in range(d - 1):
        tot = 0.0
        for j in range(d - 1):
            w = abs(c[j] - round(c[j]))
            ends = (c[j] - w, c[j] + w)
            avg = sum(integral(q[k], s[j], y) for y in ends) / 2
            tot += (-1) ** (j - k) * avg
        F.append(tot)
    return F


def box_field(n=30, d=3, m=5):
    s = [s_of(n, d, j) for j in range(1, d)]
    r = [radius(min(j, d - j)) for j in range(1, d)]
    print(f"% (n,d)=({n},{d}): s = {s}, radii = {r}")
    print("c1 c2 F1 F2")
    for i in range(m):
        for k in range(m):
            c = [s[0] - r[0] + 2 * r[0] * i / (m - 1), s[1] - r[1] + 2 * r[1] * k / (m - 1)]
            F = moment_map(n, d, c)
            print(f"{c[0]:.4f} {c[1]:.4f} {F[0]:.5f} {F[1]:.5f}")
    # zero by Newton with a numerical Jacobian
    c = s[:]
    for _ in range(50):
        F = moment_map(n, d, c)
        h = 1e-7
        J = [[(moment_map(n, d, [c[0] + h * (i == 0), c[1] + h * (i == 1)])[k] - F[k]) / h
              for i in range(2)] for k in range(2)]
        det = J[0][0] * J[1][1] - J[0][1] * J[1][0]
        dc = [(J[1][1] * F[0] - J[0][1] * F[1]) / det, (-J[1][0] * F[0] + J[0][0] * F[1]) / det]
        c = [c[0] - dc[0], c[1] - dc[1]]
    print(f"% zero c* = ({c[0]:.5f}, {c[1]:.5f}), F(c*) = {moment_map(n, d, c)}")
    for j in range(d - 1):
        w = abs(c[j] - round(c[j]))
        print(f"%   pair {j + 1}: ({c[j] - w:.4f}, {c[j] + w:.4f})")
    # face extrema: min of F_k on the upper face and max on the lower face
    for k in range(d - 1):
        up, lo = [], []
        for i in range(201):
            other = s[1 - k] - r[1 - k] + 2 * r[1 - k] * i / 200
            cu = [0, 0]; cl = [0, 0]
            cu[k], cu[1 - k] = s[k] + r[k], other
            cl[k], cl[1 - k] = s[k] - r[k], other
            up.append(moment_map(n, d, cu)[k]); lo.append(moment_map(n, d, cl)[k])
        print(f"%   F_{k + 1}: min on upper face {min(up):.4f}, max on lower face {max(lo):.4f}")


if __name__ == "__main__":
    which = sys.argv[1:] or ["curve", "levels", "box"]
    if "curve" in which:
        curve()
    if "levels" in which:
        level_roots()
    if "box" in which:
        box_field()
