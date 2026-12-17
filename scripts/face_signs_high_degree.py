"""Check the constants in the face-sign estimates of [Lee] for degrees d >= 7 (`sec:high`).

Run with python3 face_signs_high_degree.py.  Every comparison uses exact fractions.
It verifies the table of radii, cross bounds M_m and diagonal bounds beta_m, the
one-sided sums, and the strict face comparisons.  The four rows cover all indices
because the bounds in the last row are monotone in m.  No enumeration of degrees,
grid sizes, or roundings is used.
"""

from fractions import Fraction
from math import factorial


HALF = Fraction(1, 2)
PI_LO = Fraction(314159, 100000)
PI_HI = Fraction(314160, 100000)
RADII = list(map(Fraction, (".17", ".32", ".41", ".44")))
CROSS_BOUNDS = list(map(Fraction, (".191", ".237", ".261", ".261")))
DIAGONAL_BOUNDS = list(map(Fraction, (".024", ".262", ".372", ".418")))
EXP_COEFFICIENTS = [Fraction(1, factorial(i)) for i in range(9)]
EXP_COEFFICIENTS.append(Fraction(10, 9 * factorial(9)))


def check(condition, description):
    if not condition:
        raise ArithmeticError(description)


def exponential_upper(x):
    check(0 <= x <= 1, "exponential majorant outside its proven interval")
    return sum(coefficient * x**i for i, coefficient in enumerate(EXP_COEFFICIENTS))


def integral_upper(slope, length):
    """Integrate t E(slope*t) from zero to length."""
    check(0 <= slope * length <= 1, "integral outside the majorant interval")
    return sum(
        coefficient * slope**i * length ** (i + 2) / (i + 2)
        for i, coefficient in enumerate(EXP_COEFFICIENTS)
    )


def check_moment_bounds():
    for m, radius in enumerate(RADII, 1):
        u = Fraction(3, 4 * m**2)
        gap = Fraction("2.79") if m <= 2 else Fraction(6 * m, 5)
        if m == 1:
            squares = u / gap
        elif m == 2:
            squares = (2 / gap + u) / gap
        else:
            squares = Fraction("2.03") / m**2
        slope = u if m == 1 else u + 1 / gap
        far, near = HALF + radius, HALF - radius
        cross = (integral_upper(slope, far) + integral_upper(slope, near)) / 2
        linear = (exponential_upper(far * u) - 1) / far
        diagonal = (
            radius - linear * (radius**2 + HALF**2) / 2
            - squares * (far**3 + near**3) / (12 * (1 - far / gap))
        )
        check(cross < CROSS_BOUNDS[m - 1], f"cross moment at m={m}")
        check(diagonal > DIAGONAL_BOUNDS[m - 1], f"diagonal moment at m={m}")


def check_face_bounds():
    lam = PI_HI / 2
    zeta = PI_HI**2 / 6
    cross = CROSS_BOUNDS[-1]
    left_bounds = list(map(Fraction, ("0", ".255", ".363", ".389", ".397")))
    check(Fraction(4, 3) * CROSS_BOUNDS[0] < left_bounds[1], "left sum at k=2")
    for k in range(3, 6):
        left = sum(
            CROSS_BOUNDS[min(j, 4) - 1] * (Fraction(1, j**2) + lam / (k**2 - j**2))
            for j in range(1, k)
        )
        check(left < left_bounds[k - 1], f"left sum at k={k}")

    harmonic_11 = sum(Fraction(1, j) for j in range(1, 12))
    check(harmonic_11 - 4 / PI_LO > 1, "monotonicity of the harmonic tail")
    check(zeta + (lam * harmonic_11 / 2 - 1) / 6 < Fraction("1.875"), "harmonic tail")
    first_two_savings = (cross - CROSS_BOUNDS[0]) + (cross - CROSS_BOUNDS[1]) / 4
    left_tail = cross * Fraction("1.875") - first_two_savings
    check(left_tail < Fraction(".414"), "left sum for k >= 6")

    right_bounds = list(map(Fraction, (".156", ".260", ".358", ".411")))
    p_bounds = list(map(Fraction, (".051", ".202", ".4")))
    for k, p in enumerate(p_bounds, 1):
        right = cross * (Fraction(3, 4) + zeta * p - (1 - p) / (k + 1) ** 2)
        check(right < right_bounds[k - 1], f"right sum at k={k}")
    check(cross * (Fraction(3, 4) + zeta / 2) < right_bounds[-1], "right sum for k >= 4")

    left_faces = left_bounds[:3] + [max(left_bounds[3:] + [Fraction(".414")])]
    for index, diagonal in enumerate(DIAGONAL_BOUNDS):
        check(diagonal > left_faces[index], f"upper face in row {index + 1}")
        lower_magnitude = RADII[0] if index == 0 else diagonal
        check(lower_magnitude > right_bounds[index], f"lower face in row {index + 1}")


def main():
    check(PI_HI**4 / 48 < Fraction("2.03"), "squared reciprocal bound")
    check(3 - (PI_HI / 7) ** 2 > Fraction("2.79"), "interior gap bound")
    check((PI_HI / 14) ** 2 < Fraction(".051"), "p at k=1")
    check((PI_HI / 7) ** 2 < Fraction(".202"), "p at k=2")
    check((1 - Fraction(3, 14)) / 2 < Fraction(".4"), "p at k=3")
    check_moment_bounds()
    check_face_bounds()
    print("All moment bounds, one-sided sums, and strict face comparisons verified.")


if __name__ == "__main__":
    main()
