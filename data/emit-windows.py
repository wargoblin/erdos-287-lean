"""Print a Lean proof of the finite Erdős 287 bound from prime-power rows.

All input values, including the Pratt trees constructed here, must pass
the independent Lean kernel check in the generated file.

With --after BITS OLD, import ThroughBITS (the standalone proof for
the old prefix) and start from the last row of OLD. The kernel checks
that the imported theorem reaches the required starting point.

With --parts DIR, write independent Lean modules for 16 rows apiece
into a new directory. Standard output is the Lean proof joining them.
"""

import argparse
from contextlib import redirect_stdout
from functools import lru_cache
from math import isqrt
from pathlib import Path


def primes(limit):
    sieve = bytearray([1]) * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes(limit // p - p + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def factor(n, trial):
    for p in trial:
        if p*p > n:
            break
        if n % p:
            continue
        e = 0
        while n % p == 0:
            e += 1
            n //= p
        yield p, e
    if n > 1:
        yield n, 1


def pratt(trial):
    @lru_cache(None)
    def tree(q):
        if q == 2:
            return 1, ".one"
        factors = list(factor(q-1, trial))
        for g in range(2, q):
            if (pow(g, q-1, q) == 1
                    and all(pow(g, (q-1)//p, q) != 1 for p, _ in factors)):
                break
        else:
            raise ValueError(f"No Lucas witness for {q}")
        body = ".one"
        for p, e in reversed(factors):
            a, children = tree(p)
            body = f"(.more {p} {a} {e} {children} {body})"
        return g, body
    return tree


def join(names):
    if len(names) == 1:
        return names[0]
    split = len(names) // 2
    return f"(Window.join {join(names[:split])} {join(names[split:])})"


def header(namespace):
    print(f"namespace {namespace}")
    print("set_option maxHeartbeats 8000000\nset_option maxRecDepth 16384")


def endpoint(q, r, following=None):
    # Retain earlier 16/3 handoffs where they already reach the next row.
    # Always claim the full harmonic bound on the final row.
    if following is not None:
        p, e = following
        if 2 * p**e <= 16 * q**r // 3:
            return f"(16 * {q} ^ {r} / 3)"
    return f"(27182818283 * {q} ^ {r} / 5000000000)"


def batches(rows, lo, tree, offset=0, following=None):
    names = []
    for i in range(0, len(rows), 8):
        batch = rows[i:i+8]
        q, r = batch[-1]
        hi = endpoint(q, r, rows[i+8] if i+8 < len(rows) else following)
        name = f"batch{offset + i}"
        names.append(name)
        print(f"private theorem {name} : Window {lo} {hi} := by")
        print("  apply covers_sound [")
        terms = []
        for p, e in batch:
            a, children = tree(p)
            terms.append(f"    ⟨{p},{e},{a},{children}⟩")
        print(",\n".join(terms) + "]")
        print("  decide +kernel")
        if (offset + i) % 256 == 0:
            print(f"#print axioms {name}")
        lo = hi
    return names, lo


def emit(rows, after=None, parts=None):
    if not rows:
        raise ValueError("empty certificate")
    tree = pratt(primes(isqrt(max(q for q, _ in rows))))
    if after is None:
        namespace = "LocalGap287"
        print("import JoinWindows")
        lo = "738"
        names = ["start"]
    else:
        bits, (q0, r0) = after
        namespace = f"LocalGap287.After{bits}"
        print(f"import Through{bits}")
        lo = endpoint(q0, r0, rows[0])
        names = ["prior"]
    if parts is not None:
        parts.mkdir()
        size = 16
        for i in range(0, len(rows), size):
            module = f"WindowBlock{i:05d}"
            print(f"import {module}")
            name = f"block{i}"
            with (parts / f"{module}.lean").open("x") as f, redirect_stdout(f):
                print("import JoinWindows")
                header(namespace)
                following = rows[i+size] if i+size < len(rows) else None
                inner, hi = batches(rows[i:i+size], lo, tree, i, following)
                print(f"theorem {name} : Window {lo} {hi} := {join(inner)}")
                print(f"#print axioms {name}\nend {namespace}")
            names.append(name)
            lo = hi
    header(namespace)
    if after is not None:
        print(f"private theorem prior : Window 0 {lo} := by")
        print("  intro k hk s hs ha hsum _ hmax")
        print("  apply LocalGap287.certified k hk s hs ha hsum")
        print("  exact hmax.trans (by decide +kernel)")
    if parts is None:
        inner, lo = batches(rows, lo, tree)
        names.extend(inner)
    print(f"theorem certified : BoundedQuestion {lo} :=\n  finish {join(names)}")
    print("#print axioms certified")
    q, r = rows[-1]
    bits = (27182818283 * q**r // 5000000000).bit_length() - 1
    print(f"theorem throughPower : BoundedQuestion (2 ^ {bits}) := by")
    print("  intro k hk s hs ha hsum hhi")
    print("  apply certified k hk s hs ha hsum")
    print("  exact hhi.trans (by decide +kernel)")
    print(f"#print axioms throughPower\nend {namespace}")


def parse_row(line):
    _, q, r = map(int, line.split())
    if not (137 < q < 2**44 and 0 < r <= 1000):
        raise ValueError(f"Unexpected size in {line}")
    return q, r


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--after", nargs=2, metavar=("BITS", "OLD"))
    mode.add_argument("--parts", type=Path, metavar="DIR")
    parser.add_argument("files", nargs="+", type=Path)
    args = parser.parse_args()
    after = None
    if args.after:
        bits, path = args.after
        last = parse_row(Path(path).read_text().splitlines()[-1])
        q, r = last
        if int(bits) not in {(16 * q**r // 3).bit_length() - 1,
                             (27182818283 * q**r // 5000000000).bit_length() - 1}:
            parser.error("old endpoint does not match BITS")
        after = int(bits), last
    data = [parse_row(line) for path in args.files for line in path.read_text().splitlines()]
    emit(data, after, args.parts)
