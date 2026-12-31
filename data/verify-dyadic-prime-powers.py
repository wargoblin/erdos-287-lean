"""Verify the finite exclusion, including optional ratio-5/2 windows."""

import sys
from fractions import Fraction
from math import gcd, isqrt, lcm
from pathlib import Path

if "--stdlib" in sys.argv:
    powmod = pow
else:
    from gmpy2 import powmod


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def check_small(m):
    excluded = set()
    for p in range(2, m + 1):
        if not prime(p):
            continue
        power = p
        while power * p <= m:
            power *= p
        cofactors = range(1, m // power + 1)
        common = lcm(*cofactors)
        if sum(common // j for j in cofactors) < p:
            excluded.update(range(power, m + 1, power))
    if m in excluded:
        return
    first = max([2] + [n + 1 for n in excluded if n - 1 in excluded])
    mass = sum(Fraction(1, n) for n in range(first, m + 1) if n not in excluded)
    if mass >= 1:
        raise ValueError(f"unresolved small endpoint {m}")


def check_pair(q, r):
    if q <= 137 or r < 1 or not prime(q):
        raise ValueError(f"invalid prime power {q}^{r}")
    power = q**r
    p = 2 * power + 1
    # Share the long exponentiation between Fermat and the order test.
    residue = powmod(2, (p - 1) // q, p)
    if power**2 <= p or powmod(residue, q, p) != 1:
        raise ValueError(f"failed size or Fermat test for {q}^{r}")
    if gcd(residue - 1, p) != 1:
        raise ValueError(f"failed order test for {q}^{r}")
    # Twice the rational lower bound on exp(1) from Real.exp_one_gt_d9.
    return p, 27182818283 * power // 5000000000


def check_chain(rows):
    covered = 682
    for index, row in enumerate(rows, start=9):
        i, q, r = map(int, row.split())
        lo, hi = check_pair(q, r)
        if i != index or not 3 * 2**i < 3 * (lo - 1) <= 4 * 2**i:
            raise ValueError(f"bad dyadic witness at {index}")
        if lo > covered + 1 or hi <= covered:
            raise ValueError(f"coverage failure at {index}")
        covered = hi
    if len(rows) != 3491 or covered < 2**3500:
        raise ValueError("incomplete coverage")
    return covered


def check_tail(rows, covered):
    # Keep both ends exact. In particular no floating logarithm enters
    # either the window check or the induction over the exclusion intervals.
    numerator, denominator = 2**3500, 1
    for index, row in enumerate(rows):
        j, q, r = map(int, row.split())
        lo, hi = check_pair(q, r)
        scaled = (lo - 1) * denominator
        if j != index or not 15 * numerator < 15 * scaled <= 16 * numerator:
            raise ValueError(f"bad ratio-5/2 witness at {index}")
        if lo > covered + 1 or hi <= covered:
            raise ValueError(f"tail coverage failure at {index}")
        covered = hi
        numerator *= 5
        denominator *= 2
    return covered


if __name__ == "__main__":
    args = [arg for arg in sys.argv[1:] if arg != "--stdlib"]
    if args and (len(args) != 3 or args[0] != "--tail"):
        raise SystemExit("usage: verify-dyadic-prime-powers.py [--stdlib] [--tail FILE MIN_BITS]")
    for m in range(2, 683):
        check_small(m)
    path = Path(__file__).with_name("2026-12-12-dyadic-prime-powers.txt")
    rows = path.read_text().splitlines()
    limit = check_chain(rows)
    print(f"Verified 2..682 and {len(rows)} pairs through 2^3500.")
    print(f"Last covered integer has {len(str(limit))} digits.")
    if args:
        tail = Path(args[1]).read_text().splitlines()
        limit = check_tail(tail, limit)
        if not tail or limit < 2**int(args[2]):
            raise ValueError("incomplete tail coverage")
        print(f"Verified {len(tail)} additional pairs through 2^{limit.bit_length() - 1}.")
