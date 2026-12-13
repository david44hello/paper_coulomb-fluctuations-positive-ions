#!/usr/bin/env python3
"""Coulomb fluctuations | standalone exact checks, Python 3.9 or later.
Version 0.20, 2026-12-13. Bind output to source and detail localization and slope budgets.
All comparison arithmetic uses integers or fractions. A failed check raises an exception.
"""
from argparse import ArgumentParser
from fractions import Fraction as Fr
from hashlib import sha256
from itertools import combinations, product
from math import isqrt
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def reciprocal_distance(squared):
    """Enclose 1/sqrt(squared) on a grid divisible by 2, 3, 4 and 5."""
    require(squared > 0, "nonpositive squared distance")
    scale = 120 * 10**14
    floor = isqrt((scale**2 * squared.denominator) // squared.numerator)
    lower = Fr(floor, scale)
    upper = lower if lower**2 * squared == 1 else Fr(floor + 1, scale)
    require(lower**2 * squared <= 1 <= upper**2 * squared, "square bound")
    return lower, upper


def six_sites():
    """Each (x,y) denotes the point (x/10, y*sqrt(51)/10)."""
    return ((-7, 0), (7, 0), (-17, 0), (17, 0), (0, -1), (0, 1))


def hexagon_edges(points):
    weights = {}
    for left, right in combinations(range(len(points)), 2):
        delta_x = points[left][0] - points[right][0]
        delta_y = points[left][1] - points[right][1]
        squared = Fr(delta_x**2 + 51 * delta_y**2, 100)
        require(squared >= 1, "six-site minimum distance")
        weights[left, right] = reciprocal_distance(squared)
    return weights


def certified_gap(points):
    """Priced energy is minus half the crossing weight for unordered pairs."""
    weights = hexagon_edges(points)
    reference = (1, 1, 0, 0, 0, 0)
    target = (reference, tuple(1 - bit for bit in reference))
    gaps = []
    for mask in product((0, 1), repeat=6):
        crossed = [bounds for (left, right), bounds in weights.items()
                   if mask[left] != mask[right]]
        low = sum(pair[0] for pair in crossed)
        high = sum(pair[1] for pair in crossed)
        if mask in target:
            require(low == high == Fr(41, 6), "reference cut")
        else:
            gaps.append(((Fr(41, 6) - high)/2, (Fr(41, 6) - low)/2))
    require(len(gaps) == 62, "missing masks")
    return min(pair[0] for pair in gaps), min(pair[1] for pair in gaps)


def check_position_errors():
    # L>=10^60, T=L^(2/3). Bound T/L and L/T^2 by the same number.
    base, ratio, inverse = 10**6, Fr(1, 10**20), Fr(1, 10**60)
    near = Fr(1, base)
    require(1/(base-Fr(15, 2)) < 2*near, "dimer separation")
    require(4*ratio + 2*inverse < near, "disjoint cutoffs with displacement")
    partner = 3*ratio/(near*(near-3*ratio))
    require(partner <= 6*Fr(1, 10**8), "partner error")
    shift = 2*near + 4*ratio + 2*inverse
    require(shift < 3*near and shift/(1-shift) < 4*near, "remote error")
    require(Fr(22, 7)**2/8 < 2, "localization constant")
    require(13/Fr(8, 3)**4 < Fr(1, 2), "hydrogen tail, using exp(1)>8/3")
    for name, budget in [("IMS loss", 2*ratio), ("cutoff trial", 4*ratio)]:
        require(partner + 40*near + budget < 50*near, "orbital error with " + name)
    require(6*50*near + 15*4*near < Fr(1, 1000), "total good error")


def check_sectors(gap):
    inverse_t = Fr(1, 10**40)
    # Even dropping the favorable B/L term, include the full 1/L slope tolerance.
    exterior = Fr(1, 2) - Fr(1, 10**60) - 12*inverse_t - 2*inverse_t**2
    require(exterior > Fr(1, 3), "exterior")
    require(Fr(5, 2) + 1 + Fr(5, 10**5) < 4, "ball contribution")
    bad = min(Fr(10**60, 3), Fr(10**6, 3)-4) - 24
    require(bad > 100, "extra-particle exclusion")
    error = Fr(1, 1000)
    require(gap - 2*error > Fr(16, 1000), "energy gap at three")
    slope_error = 2*error/(4-2)
    require(slope_error <= 1, "scaled tying slope inside allowed range")
    require(gap - 2*error - 4*slope_error > 0, "all other counts at tying slope")
    require(Fr(41, 12) + 2*error < Fr(10**60, 2), "decreasing energies")
    require(-Fr(41, 12) + 3*error < bad, "tie below every bad sector")


def window_cost(suffix):
    """Lower bound on backbone excess in F. Only full windows of sizes 2 to 4."""
    cost = Fr(0)
    for width in range(2, len(suffix)+1):
        squared = sum(suffix[-width:])**2
        cost += Fr(squared-width%2, width*(width**2-1))
    return cost


def field_cost(site, sign, centers, height, satellites):
    # Subtract the reference (backbone (-1)^site, satellite -1) edge by edge.
    total = Fr(0)
    for center, other in zip(centers, satellites):
        factor = sign*other + (-1)**site
        low, high = reciprocal_distance((site-center)**2 + height**2)
        total += factor*(low if factor >= 0 else high)
    return total


def prefix_minimum(length, centers, height, satellites):
    """Keep the least lower cost per last three signs and nonreference flag."""
    states = {((), any(other != -1 for other in satellites)): Fr(0)}
    for site in range(1, length+1):
        updates = {}
        for sign in (-1, 1):
            field = field_cost(site, sign, centers, height, satellites)
            for (suffix, changed), old in states.items():
                window = suffix + (sign,)
                key = (window[-3:], changed or sign != (-1)**site)
                cost = old + field + window_cost(window)
                if key not in updates or cost < updates[key]:
                    updates[key] = cost
        states = updates
    return min(cost for (_, changed), cost in states.items() if changed)


def line_gap(length, centers, height):
    """Lower bound in U = (F - total weight)/4, modulo global reversal."""
    require(length % 2 == 0 and height > 0, "line parameters")
    require(all(0 < center <= length and center % 2 == 0 for center in centers),
            "centers must be even positions on the line")
    gaps = []
    for tail in product((-1, 1), repeat=len(centers)-1):
        satellites = (-1,) + tail
        shift = sum(Fr(satellites[left]*satellites[right]-1,
                       abs(centers[left]-centers[right]))
                    for left, right in combinations(range(len(centers)), 2))
        gaps.append((prefix_minimum(length, centers, height, satellites)+shift)/4)
    return min(gaps)


def controls():
    for squared in (Fr(1), Fr(1, 4), Fr(7)):
        low, high = reciprocal_distance(squared)
        require((low == high) == (squared != 7), "exact-root control")
    require(window_cost((-1, 1, -1, 1)) == 0, "alternating reference")
    require(window_cost((1, 1)) == Fr(2, 3), "wall penalty")
    require(line_gap(6, (2, 4), Fr(100)) < 0, "weak-field negative control")


def verify():
    lower, upper = certified_gap(six_sites())
    require(Fr(18, 1000) < lower <= upper < Fr(19, 1000), "discrete gap")
    print("64 masks, unique optimal pair of sizes 2,4 with U = -41/12")
    print(f"priced gap in [{lower}, {upper}], doubled gap > 36/1000")
    check_position_errors()
    check_sectors(lower)
    print("12 protons, L >= 10^60: numerical inequalities PASS, gap > 16/(1000 L)")
    for length, centers, height in [(144, (48, 96), Fr(7, 5)),
                                    (256, (64, 128, 192), Fr(27, 20))]:
        gap = line_gap(length, centers, height)
        require(gap > Fr(1, 1000), f"line {length} failed, bound {gap}")
        print(f"line {length}, centers {centers}, height {height}: "
              f"counts {length//2},{length//2+len(centers)}, priced gap >= {gap}")
    print("PASS")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true", help="also run controls")
    arguments = parser.parse_args()
    print("SHA256", sha256(Path(__file__).read_bytes()).hexdigest(), "coulomb_check.py")
    if arguments.test:
        controls()
        print("controls PASS")
    verify()


if __name__ == "__main__":
    main()
