"""Exact optimal approximation to OR on n bits for 0 <= d <= sqrt(n - 1).

Run python3 optimal_or.py n d.  The variable z counts zero bits, so the target
is -1 at 0, ..., n-1 and +1 at n.  Coefficients are in increasing powers of z.
"""

import argparse
import sys
from fractions import Fraction
from math import prod


def _compare_to_half_grid(N, d, k, m):
    """Compare the kth interior extremum with m/2, returning -1, 0, or 1."""
    # Count extrema strictly below m/2 from the signs of U_0, ..., U_{d-1}
    # at 1-m/N.  Multiply U_j by N**j to keep the recurrence integral.
    previous, current = 0, 1
    multiplier, denominator_sq = 2 * (N - m), N * N
    last_sign, changes = 1, 0
    for _ in range(1, d):
        previous, current = current, multiplier * current - denominator_sq * previous
        if current:
            sign = 1 if current > 0 else -1
            changes += sign != last_sign
            last_sign = sign
    if k <= changes:
        return -1
    if current == 0 and k == changes + 1:
        return 0
    return 1


def _rounding_pair(N, d, k):
    """Return (nearest integer, alternative), using None for an integral node."""
    low, high = 0, 2 * N
    while high - low > 1:
        middle = (low + high) // 2
        comparison = _compare_to_half_grid(N, d, k, middle)
        if comparison == 0:
            if middle % 2:
                return middle // 2 + 1, middle // 2  # round ties upward
            return middle // 2, None
        if comparison < 0:
            high = middle
        else:
            low = middle
    # The extremum is strictly between low/2 and high/2.
    if low % 2:
        return high // 2, low // 2
    return low // 2, low // 2 + 1


def _certifying_nodes(n, d):
    N = n - 1
    nodes = [0]
    alternatives = {}
    for k in range(1, d):
        nearest, other = _rounding_pair(N, d, k)
        nodes.append(nearest)
        if other is not None:
            alternatives[k] = other
    nodes.append(N)
    weights = [Fraction(1, prod(abs(t - s) for s in nodes if s != t)) for t in nodes]
    scores = {}
    for k, u in alternatives.items():
        opposite = range(1 - k % 2, d + 1, 2)
        scores[k] = 2 * (u - nodes[k]) * sum(weights[j] / (u - nodes[j]) for j in opposite)

    while scores:
        p = max(scores, key=scores.get)  # iteration order breaks ties by index
        best = scores.pop(p)
        if best <= 0:
            break
        old, new = nodes[p], alternatives[p]
        for k, score in scores.items():
            u = alternatives[k]
            scores[k] = ((u - old) * score - (u - nodes[k]) * best) / (u - new)
        nodes[p] = new
    return nodes


def _alternating_coefficients(nodes):
    """Interpolate the alternating signs in Newton form, then expand in powers of z."""
    d = len(nodes) - 1
    divided = [Fraction((-1) ** (d + k)) for k in range(d + 1)]
    for order in range(1, d + 1):
        for k in range(d, order - 1, -1):
            divided[k] = (divided[k] - divided[k - 1]) / (nodes[k] - nodes[k - order])

    coefficients = [divided[d]]
    for k in range(d - 1, -1, -1):
        expanded = [Fraction(0), *coefficients]
        for j, c in enumerate(coefficients):
            expanded[j] -= nodes[k] * c
        expanded[0] += divided[k]
        coefficients = expanded
    return coefficients


def optimal_or(n, d):
    """Return (contact nodes in [0,n-1], coefficients of g, exact uniform error)."""
    if n < 1 or d < 0 or d * d > n - 1:
        raise ValueError("the construction requires n >= 1, d >= 0, and d*d <= n-1")
    if d == 0:
        return [0], [Fraction(0)], Fraction(1)
    nodes = _certifying_nodes(n, d)
    coefficients = _alternating_coefficients(nodes)
    value = 0
    for c in reversed(coefficients):
        value = value * n + c
    error = 2 / (1 + value)
    coefficients = [error * c for c in coefficients]
    coefficients[0] -= 1
    return nodes, coefficients, error


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        # The coefficients returned to the command line can have thousands of digits.
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("d", type=int)
    args = parser.parse_args()
    try:
        nodes, coefficients, error = optimal_or(args.n, args.d)
    except ValueError as exc:
        parser.error(str(exc))
    print("contact nodes =", nodes)
    print("optimal error =", error)
    print("coefficients (constant first) =", ", ".join(map(str, coefficients)))
