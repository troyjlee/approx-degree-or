"""Numerical companion to [Lee] on approximating OR_n by low-degree polynomials.

Everything labeled "exact" uses rational arithmetic (fractions.Fraction), so those
results are rigorous computer-verified statements, not floating-point estimates.

Outputs (written next to this script):
  or_approx_table.tex      -- LaTeX table body: exact optimal error vs the bounds
  or_approx_curve.dat      -- pgfplots data: error vs degree for n = 200
  or_approx_threshold.dat  -- pgfplots data: nearest-rounding certificate range

Notation (matching [Lee]):
  s_k  = (n-1)/2 * (1 - cos(pi k / d)),  k = 0..d    (scaled Chebyshev extrema)
  t_k  = nearest integer to s_k, ties rounded UP     (rounded nodes)
  D_d  = degree-d polynomial with D_d(t_k) = (-1)^(d+k)
  b    = D_d(n),   a = T_d(n) = cosh(d arccosh((n+1)/(n-1)))
  beta = (n-1)/(n-1-d^2)
  upper bound on optimal error:  2/(1+a)      (Chebyshev construction)
  dual lower bound:              2/(1+b)      ([Lee])
  analytic lower bound:          2/(1+beta*a) ([Lee])

CERTIFICATE (alternation theorem on the grid {0,...,n}): if |D_d(z)| <= 1 for
every integer z in [0, n-1], then g_d is the unique best degree-d approximation
of OR_n and the optimal error is exactly 2/(1+b).  The same criterion applies to
any other choice of integer nodes.  The discrete Remez exchange below finds the
true optimal alternation set, and exact arithmetic then certifies optimality.

RIGOR OF THE ROUNDING CLASSIFICATION: the certificate check is exact rational
arithmetic once the integer nodes are fixed, but the claim that t_k is a
nearest (or floor/ceil) rounding of the IRRATIONAL point s_k needs care, since
[Lee] is precisely about points that sit extremely close to half-integer
boundaries.  We therefore never trust a floating-point cosine for this:
rounded_nodes() encloses every s_k in a certified rational interval (Taylor
series for cos with an explicit Lagrange remainder, around a 49-digit rational
enclosure of pi) and asserts that the interval determines the rounding.  Exact
half-integer ties are recognized symbolically: by Niven's theorem cos(pi k/d)
is rational for 0 < k < d only when it is in {0, +-1/2}, i.e. k/d in
{1/2, 1/3, 2/3}, and those cases are handled with exact rational values.
"""
import os
from fractions import Fraction
from itertools import product
from math import pi, sqrt, cosh, acosh, ceil, floor, asin, sin

HERE = os.path.dirname(os.path.abspath(__file__))


# ------------------------------------------- certified node classification
# pi to 49 digits, as a certified rational enclosure
_PI_LO = Fraction(31415926535897932384626433832795028841971693993751, 10 ** 49)
_PI_HI = _PI_LO + Fraction(1, 10 ** 49)

# The rational values of cos(pi q) for q in [0, 1] (Niven's theorem): the
# interior ones are the only possible sources of exact half-integer ties.
_RATIONAL_COS = {
    Fraction(0): Fraction(1), Fraction(1, 3): Fraction(1, 2),
    Fraction(1, 2): Fraction(0), Fraction(2, 3): Fraction(-1, 2),
    Fraction(1): Fraction(-1),
}

_cos_cache = {}


def _cos_pi_enclosure(q):
    """Certified rational interval [lo, hi] containing cos(pi q), 0 <= q <= 1.
    Degenerate (exact) at the rational cosines; elsewhere a Taylor enclosure
    with a rigorous remainder, of width < 10**-30."""
    if q in _RATIONAL_COS:
        c = _RATIONAL_COS[q]
        return c, c
    if q not in _cos_cache:
        def taylor(x):  # bounds for cos(x), rational 0 <= x <= 4
            s, p = Fraction(0), Fraction(1)
            for m in range(40):
                s += (-1) ** m * p
                p = p * x * x / ((2 * m + 1) * (2 * m + 2))
            return s - p, s + p  # Lagrange remainder: |cos(x) - s| <= p
        lo1, hi1 = taylor(_PI_LO * q)
        lo2, hi2 = taylor(_PI_HI * q)
        w = (_PI_HI - _PI_LO) * q  # |cos'| <= 1 covers the pi uncertainty
        lo, hi = min(lo1, lo2) - w, max(hi1, hi2) + w
        # widen outward to denominator 10**30 to keep later arithmetic small
        D = 10 ** 30
        _cos_cache[q] = (Fraction(floor(lo * D), D), Fraction(-floor(-hi * D), D))
    return _cos_cache[q]


def node_enclosure(n, d, k):
    """Certified rational interval containing s_k."""
    clo, chi = _cos_pi_enclosure(Fraction(k, d))
    return Fraction(n - 1, 2) * (1 - chi), Fraction(n - 1, 2) * (1 - clo)


def rounded_nodes(n, d):
    """Nearest-integer rounding t_k of the Chebyshev extrema, rounding
    half-integer ties UP (the convention of [Lee]).  Every classification is
    certified: t = floor(s + 1/2) is evaluated on a rational enclosure of s_k
    and must agree at both endpoints (exact ties enter symbolically)."""
    t = []
    for k in range(d + 1):
        slo, shi = node_enclosure(n, d, k)
        tlo, thi = floor(slo + Fraction(1, 2)), floor(shi + Fraction(1, 2))
        assert tlo == thi, f"rounding not certified for n={n} d={d} k={k}"
        t.append(tlo)
    assert t[0] == 0 and t[d] == n - 1
    return t


def certified_in_floor_ceil(t, n, d, k):
    """Certified answer to: is the integer t a floor or ceil of s_k?
    (Equivalently |t - s_k| < 1, or t = s_k when s_k is an integer.)"""
    slo, shi = node_enclosure(n, d, k)
    if shi - 1 < t < slo + 1:
        return True
    if t <= slo - 1 or t >= shi + 1:
        return False
    raise AssertionError(f"enclosure too wide for n={n} d={d} k={k}")


def interp_vals(n, d, t, exact=True):
    """Values at 0..n of the degree-d interpolant of (-1)^(d+k) at nodes t."""
    vals = []
    for z in range(n + 1):
        tot = Fraction(0) if exact else 0.0
        for k in range(d + 1):
            num = Fraction(1) if exact else 1.0
            for i in range(d + 1):
                if i != k:
                    if exact:
                        num *= Fraction(z - t[i], t[k] - t[i])
                    else:
                        num *= (z - t[i]) / (t[k] - t[i])
            tot += (-1) ** (d + k) * num
        vals.append(tot)
    return vals


def certify_nodes(n, d, t):
    """Exact certificate for node set t. Returns b = D(n) if |D| <= 1 on
    {0,...,n-1} (so optimal error is exactly 2/(1+b)), else None."""
    if len(set(t)) != d + 1:
        return None
    vals = interp_vals(n, d, t, exact=True)
    if all(abs(v) <= 1 for v in vals[:n]):
        return vals[n]
    return None


def a_of(n, d):
    return cosh(d * acosh((n + 1) / (n - 1)))


def eta_star(n, d):
    """eta* = (d^2/8)/(G_1^2 - n/2), G_1 = ((n-1)/2) sin(pi/d): the sharp
    rounding penalty of [Lee]; eta* = 0 for d = 1 (no interior nodes)."""
    if d == 1:
        return 0.0
    G1sq = ((n - 1) / 2 * sin(pi / d)) ** 2
    assert G1sq > n / 2, f"eta* undefined for n={n}, d={d}"
    return (d * d / 8) / (G1sq - n / 2)


# ------------------------------------------------------- discrete Remez
def _solve(A, rhs):
    """Gaussian elimination with partial pivoting; works for float/Fraction."""
    m = len(A)
    M = [row[:] + [rhs[i]] for i, row in enumerate(A)]
    for c in range(m):
        p = max(range(c, m), key=lambda r: abs(M[r][c]))
        if M[p][c] == 0:
            raise ZeroDivisionError("singular system")
        M[c], M[p] = M[p], M[c]
        for r in range(m):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]
                for j in range(c, m + 1):
                    M[r][j] -= f * M[c][j]
    return [M[r][m] / M[r][r] for r in range(m)]


def _cheb_row(z, n, d):
    """Chebyshev basis T_0..T_d evaluated at grid point z (well conditioned)."""
    x = 2 * z / n - 1
    row = [1.0, x]
    for _ in range(d - 1):
        row.append(2 * x * row[-1] - row[-2])
    return row[: d + 1]


def remez(n, d, max_iter=200):
    """Best degree-d approximation of OR_n on {0,...,n} by single-point
    exchange. Returns (reference set R of d+2 grid points, eps) -- floats."""
    f = [-1.0] * n + [1.0]
    R = sorted(set(rounded_nodes(n, d) + [n]))
    while len(R) < d + 2:  # degenerate rounding; pad with unused points
        R = sorted(set(R) | {min(set(range(n + 1)) - set(R))})
    for _ in range(max_iter):
        A = [_cheb_row(r, n, d) + [(-1) ** i] for i, r in enumerate(R)]
        sol = _solve(A, [f[r] for r in R])
        coef, eps = sol[:d + 1], abs(sol[d + 1])
        resid = [f[z] - sum(c * v for c, v in zip(coef, _cheb_row(z, n, d)))
                 for z in range(n + 1)]
        zstar = max(range(n + 1), key=lambda z: abs(resid[z]))
        if abs(resid[zstar]) <= eps * (1 + 1e-9) or zstar in R:
            return R, eps
        # single-point exchange preserving sign alternation
        sgn = 1 if resid[zstar] > 0 else -1
        pos = sum(1 for r in R if r < zstar)
        if pos == 0:
            R[0 if sgn * resid[R[0]] > 0 else -1] = zstar
        elif pos == len(R):
            R[-1 if sgn * resid[R[-1]] > 0 else 0] = zstar
        else:
            R[pos if sgn * resid[R[pos]] > 0 else pos - 1] = zstar
        R.sort()
    raise RuntimeError(f"Remez did not converge for n={n}, d={d}")


def exact_optimum(n, d):
    """Exact optimal error as a Fraction, via Remez + exact certificate.
    Also reports whether the optimal alternation set is a floor/ceil rounding
    of the Chebyshev extrema plus the point n."""
    R, _ = remez(n, d)
    assert R[-1] == n, f"alternation set misses n for n={n}, d={d}: {R}"
    b = certify_nodes(n, d, R[:-1])
    assert b is not None, f"exact certificate failed on Remez set n={n} d={d}"
    is_rounding = all(certified_in_floor_ceil(R[k], n, d, k)
                      for k in range(d + 1))
    return Fraction(2, 1) / (1 + b), R, is_rounding


# ------------------------------------------------------------------ main
def main():
    # -- nearest-integer rounding: exhaustive certificate sweep, d <= sqrt(n/2)
    print("=== nearest-rounding certificate, all d <= sqrt(n/2) (exact) ===")
    failures = []
    for n in sorted(set(range(10, 201, 10)) | {90, 300, 500, 1000}):
        for d in range(1, int(sqrt(n / 2)) + 1):
            if certify_nodes(n, d, rounded_nodes(n, d)) is None:
                failures.append((n, d))
    print(f"failures: {failures if failures else 'none'}")

    # -- ties in that sweep: every listed n is even, so for even d the central
    #    node s_{d/2} = (n-1)/2 is a half-integer, rounded up above.  Verify
    #    that BOTH choices certify, with the same b (the optimal error vector
    #    attains its maximum at both central integers).
    ties = 0
    for n in sorted(set(range(10, 201, 10)) | {300, 500, 1000}):
        for d in range(2, int(sqrt(n / 2)) + 1, 2):
            t = rounded_nodes(n, d)
            assert t[d // 2] == n // 2, (n, d)
            dn = t[:]
            dn[d // 2] -= 1
            b_up, b_dn = certify_nodes(n, d, t), certify_nodes(n, d, dn)
            assert b_up is not None and b_dn == b_up, (n, d)
            ties += 1
    print(f"central-node ties: both choices certify with equal b "
          f"at all {ties} tied (n, d) pairs")

    # -- the (90, 5) counterexample: nearest rounding violates the certificate
    #    at BOTH mirror integers 9 and 80; flipping either node alone fails;
    #    only the symmetric pair flip {8 -> 9, 81 -> 80} certifies.
    t = rounded_nodes(90, 5)
    assert t == [0, 8, 31, 58, 81, 89]
    vals = interp_vals(90, 5, t, exact=True)
    assert vals[9] > 1 and vals[80] < -1
    assert certify_nodes(90, 5, [0, 9, 31, 58, 81, 89]) is None
    assert certify_nodes(90, 5, [0, 8, 31, 58, 80, 89]) is None
    assert certify_nodes(90, 5, [0, 9, 31, 58, 80, 89]) is not None
    print("(90,5): symmetric-pair repair verified "
          f"(violation {float(vals[9] - 1):.2e} at z = 9 and z = 80)")

    # -- spot claims of [Lee]: nearest rounding keeps certifying far past
    #    sqrt(n/2) at n = 200 and n = 500
    for n, dmax in [(200, 13), (500, 22)]:
        for d in range(1, dmax + 1):
            assert certify_nodes(n, d, rounded_nodes(n, d)) is not None, (n, d)
    print("nearest rounding certifies for all d <= 13 at n = 200 "
          "and all d <= 22 at n = 500")

    # -- d = 3: nearest rounding certifies for every n (proved in [Lee];
    #    this is a consistency backstop for the proposition)
    for n in range(4, 501):
        assert certify_nodes(n, 3, rounded_nodes(n, 3)) is not None, \
            f"d=3 proposition contradicted at n={n}"
    print("d=3: nearest rounding certified for all 4 <= n <= 500")

    # -- Remez sweep: exact optimum everywhere; alternation set structure
    print("=== Remez + exact certification sweep ===")
    not_rounding = []
    for n in list(range(20, 201, 20)) + [90]:
        dmax = min(int(1.4 * sqrt(n)), 24)
        for d in range(1, dmax + 1):
            opt, R, is_rounding = exact_optimum(n, d)
            if not is_rounding:
                not_rounding.append((n, d, R))
        print(f"n={n}: exact optimum certified for all d <= {dmax}")
    # boundary cases near the node-collision threshold d ~ (pi/2) sqrt(n)
    for n, d in [(50, 10), (50, 11), (80, 13), (100, 15), (150, 18)]:
        opt, R, is_rounding = exact_optimum(n, d)
        if not is_rounding:
            not_rounding.append((n, d, R))
        print(f"boundary n={n} d={d}: certified, rounding={is_rounding}")
    print(f"alternation sets that are NOT roundings of Chebyshev extrema: "
          f"{not_rounding if not_rounding else 'none'}")

    # -- table: exact optimum vs bounds
    print("=== table (exact optimum via certified alternation set) ===")
    with open(os.path.join(HERE, "or_approx_table.tex"), "w") as f:
        f.write("\\begin{tabular}{rrcccc}\n\\toprule\n"
                "$n$ & $d$ & $\\alpha_d(\\OR_n)$ (exact) & "
                "upper $\\frac{2}{1+a}$ & "
                "lower $\\frac{2(1-\\eta^*)}{1+a-2\\eta^*}$ & "
                "lower $\\frac{2}{1+\\lambda a}$ \\\\\n"
                "\\midrule\n")
        for n, d in [(50, 4), (100, 7), (200, 10), (500, 15), (1000, 22)]:
            opt, R, _ = exact_optimum(n, d)
            a = a_of(n, d)
            beta = (n - 1) / (n - 1 - d * d)
            eta = eta_star(n, d)
            sharp = 2 * (1 - eta) / (1 + a - 2 * eta)
            assert sharp <= float(opt) * (1 + 1e-12) and float(opt) <= 2 / (1 + a) * (1 + 1e-12)
            f.write(f"{n} & {d} & {float(opt):.6f} & {2/(1+a):.6f} & "
                    f"{sharp:.6f} & {2/(1+beta*a):.6f} \\\\\n")
            print(f"n={n:5d} d={d:2d} opt={float(opt):.6f} "
                  f"upper={2/(1+a):.6f} sharp-LB={sharp:.6f} "
                  f"lambda-LB={2/(1+beta*a):.6f}")
        f.write("\\bottomrule\n\\end{tabular}\n")

    # -- curve: n = 200, bounds vs degree
    n = 200
    with open(os.path.join(HERE, "or_approx_curve.dat"), "w") as f:
        f.write("d opt upper analytic sharp\n")
        for d in range(1, 15):  # beta needs d^2 < n-1
            opt, _, _ = exact_optimum(n, d)
            a = a_of(n, d)
            beta = (n - 1) / (n - 1 - d * d)
            eta = eta_star(n, d)
            sharp = 2 * (1 - eta) / (1 + a - 2 * eta)
            assert sharp <= float(opt) * (1 + 1e-12) and float(opt) <= 2 / (1 + a) * (1 + 1e-12)
            f.write(f"{d} {float(opt):.6f} {2/(1+a):.6f} "
                    f"{2/(1+beta*a):.6f} {sharp:.6f}\n")
    print("wrote or_approx_curve.dat (n = 200)")

    # -- nearest-rounding validity range (float scan, margin >> observed 1e-4)
    with open(os.path.join(HERE, "or_approx_threshold.dat"), "w") as f:
        f.write("n dmax conj\n")
        for n in range(20, 501, 20):
            dmax = 0
            for d in range(1, int(sqrt(n - 1)) + 1):
                t = rounded_nodes(n, d)
                if len(set(t)) != d + 1:
                    break
                vals = interp_vals(n, d, t, exact=False)
                if max(abs(v) for v in vals[:n]) > 1 + 1e-9:
                    break
                dmax = d
            f.write(f"{n} {dmax} {sqrt(n/2):.4f}\n")
    print("wrote or_approx_threshold.dat")

    # -- map ALL sporadic nearest-rounding failures in a window of the (n,d)
    #    plane.  Float scan for speed, but any case within 1e-6 of the
    #    boundary (float noise is ~1e-12) is settled in exact arithmetic, so
    #    every reported failure -- and every near-boundary pass -- is rigorous.
    failures = []
    with open(os.path.join(HERE, "or_approx_failures.dat"), "w") as f:
        f.write("n d maxD\n")
        for n in range(10, 301, 5):
            for d in range(2, int(1.5 * sqrt(n)) + 1):
                t = rounded_nodes(n, d)
                if len(set(t)) != d + 1:
                    break  # rounded nodes collide; construction undefined
                vals = interp_vals(n, d, t, exact=False)
                mx = max(abs(v) for v in vals[:n])
                if mx <= 1 - 1e-6:
                    continue  # certified pass, with margin >> float error
                exact_mx = max(abs(v)
                               for v in interp_vals(n, d, t, exact=True)[:n])
                if exact_mx > 1:
                    failures.append((n, d, float(exact_mx)))
                    f.write(f"{n} {d} {float(exact_mx):.6f}\n")
    below = [(n, d) for n, d, _ in failures if d <= sqrt(n / 2)]
    print(f"wrote or_approx_failures.dat ({len(failures)} failures; "
          f"below sqrt(n/2): {below})")

    # -- claims of [Lee] about the failure map, verified exactly:
    #    (i) every failure below sqrt(n/2) other than (90,5) is an exact-tie
    #        case (3 | d and n = 3 mod 4), and exactly ONE of the four joint
    #        floor/ceil choices at the tied pair certifies;
    #    (ii) at EVERY failure some floor/ceil rounding certifies (namely the
    #         certified optimal alternation set found by Remez exchange).
    for n, d, _ in failures:
        if d <= sqrt(n / 2) and (n, d) != (90, 5):
            assert d % 3 == 0 and n % 4 == 3, f"non-tie failure below: {n},{d}"
            base = rounded_nodes(n, d)
            good = 0
            for du, dv in product((0, 1), repeat=2):
                P = base[:]
                P[d // 3] -= du
                P[2 * d // 3] -= dv
                good += certify_nodes(n, d, P) is not None
            assert good == 1, f"tie family at ({n},{d}): {good} choices certify"
    for n, d, _ in failures:
        _, _, is_rounding = exact_optimum(n, d)
        assert is_rounding, f"no floor/ceil rounding certifies at ({n},{d})"
    print("failure-map claims verified: every failure below sqrt(n/2) except "
          "(90,5) is a tie with exactly one certifying joint choice, and a "
          "floor/ceil rounding certifies at every failure")

    # -- quantum comparison at n = 200: certified polynomial-method success
    #    ceiling 1 - alpha_{2T}/2 vs Grover's exact success sin^2((2T+1)theta)
    n = 200
    theta = asin(1 / sqrt(n))
    with open(os.path.join(HERE, "or_approx_quantum.dat"), "w") as f:
        f.write("T ceiling grover\n")
        for T in range(1, 11):
            opt, _, _ = exact_optimum(n, 2 * T)
            f.write(f"{T} {1 - float(opt)/2:.6f} "
                    f"{sin((2*T+1)*theta)**2:.6f}\n")
    print("wrote or_approx_quantum.dat")


if __name__ == "__main__":
    main()

