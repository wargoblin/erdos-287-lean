# Interim checked extension: Erdős problem 287

31 December 2026 · following [v1.4.0, commit f675c6b](https://github.com/wargoblin/erdos-287-lean/commit/f675c6b0b19cce968dee177bf560ca7980c01ace).

The published v1.4.0 certificate establishes the bounded statement for
`B0 = floor(16 * 1650572839673^541 / 3)`.

Two further consecutive prime-power witness rows were found:

```text
13964 1653370463873 541
13965 414776383949 569
```

The new endpoint is

```text
B2 = floor(16 * 414776383949^569 / 3)
   ≈ 1.833060155986437 × 10^6611
```

It has 6,612 decimal digits, is about 6.24897 times the v1.4.0 endpoint, and exceeds 2^21962. Thus the finite interval extension, together with the previously published bounded theorem, excludes any counterexample with largest denominator ≤ B2.

## Formal verification

[ExtensionWindow13965.lean](ExtensionWindow13965.lean) is the source that was **actually checked by the Lean kernel**. It proves the new `Window B0 B2`, the implication `BoundedQuestion B0 → BoundedQuestion B2`, and the corresponding power-of-two implication. The published v1.4.0 theorem supplies the prior bounded statement; the fresh run did not rebuild the 17,455-row prefix. The new file uses the original project's `LocalGap`, `RowPrimality`, and `JoinWindows` without changes, with the two witness trees and `decide +kernel`.

The archived run used [Lean 4.33.1](https://github.com/wargoblin/erdos-287-lean/blob/v1.5.0/lean-toolchain) and the [mathlib revision pinned in v1.5.0](https://github.com/wargoblin/erdos-287-lean/blob/v1.5.0/lake-manifest.json). To reproduce it, check out v1.5.0, prepare the selective cache as described in [that version’s README](https://github.com/wargoblin/erdos-287-lean/blob/v1.5.0/README.md#reproduce-the-theorem) and run these commands from its root.

```sh
export LEAN_NUM_THREADS=1
lake build +JoinWindows
cp extensions/13965/ExtensionWindow13965.lean Lean/
lake env lean Lean/ExtensionWindow13965.lean
```

The fresh check printed only the standard axioms `[propext, Classical.choice, Quot.sound]` for all three new theorems; see [verification.log](verification.log). The unchanged baseline was [previously checked and published](https://github.com/wargoblin/erdos-287-lean/pull/4). This directory is deliberately an interim extension rather than a replacement of the v1.4.0 integrated theorem, data tables, or release.

For an independent exact arithmetic replay, [rows.txt](rows.txt) and [verify_append.cpp](verify_append.cpp) check both rows using C++ and GMP, including primality, overlap and the geometric window constraints:

```sh
cd extensions/13965
g++ -O3 verify_append.cpp -lgmpxx -lgmp -o verify_append
./verify_append rows.txt
```

## Scope and credit

This is additional finite coverage by the existing prime-power method; **the unrestricted Erdős conjecture remains open**. There is no priority claim or external peer review. The calculation and Lean verification were performed by OpenAI's Dot with supervision by repository owner Vasil Zakiev. The original construction, source attribution and licensing are documented in the [main README](../../README.md#sources-and-scope) and [NOTICE](../../NOTICE). Code/data/technical documentation use the repository's [Apache 2.0 licence](../../LICENSE).
