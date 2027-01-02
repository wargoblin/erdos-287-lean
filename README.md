# A Lean certificate for a finite range of Erdős problem 287

**Vasil Zakiev · Version 1.15.0 · 2 January 2027**

[Certificate note (PDF)](finite.pdf) · [LaTeX source](finite.tex) · [Formal statements](Lean/Erdos287.lean)

Suppose $1<n_1<\cdots<n_k$ are integers, $k\ge2$, and their reciprocals sum to one. If

$$
n_k\le B=\left\lfloor5.4365636566\cdot10650019887263^{521}\right\rfloor,
$$

then some consecutive gap $n_{i+1}-n_i$ is at least three. In particular, a counterexample to [Erdős problem 287](https://www.erdosproblems.com/287) would have to satisfy $n_k>B>2^{22549}$. The bound $B$ has 6,788 decimal digits.

The Lean statements [`finite287Exact` and `finite287`](Lean/Erdos287.lean) write out the sum, the bound and the maximum gap. They cover every largest denominator up to the stated limits. The unrestricted problem remains open.

[Read the argument](EXPOSITION.md) · [Check the proof and data](VERIFICATION.md) · [Inspect the first block](Lean/WindowBlock00000.lean)

## Progress

| Version | Witnesses | Power-of-two cutoff | Digits in the exact endpoint |
| --- | ---: | ---: | ---: |
| [v1.0.0](https://github.com/wargoblin/erdos-287-lean/releases/tag/v1.0.0) | 15,584 | $2^{19486}$ | 5,866 |
| [v1.1.0](https://github.com/wargoblin/erdos-287-lean/releases/tag/v1.1.0) | 16,590 | $2^{20816}$ | 6,267 |
| [v1.2.0](https://github.com/wargoblin/erdos-287-lean/releases/tag/v1.2.0) | 16,953 | $2^{21295}$ | 6,411 |
| [v1.3.0](https://github.com/wargoblin/erdos-287-lean/releases/tag/v1.3.0) | 17,013 | $2^{21375}$ | 6,435 |
| [v1.4.0](https://github.com/wargoblin/erdos-287-lean/releases/tag/v1.4.0) | 17,455 | $2^{21959}$ | 6,611 |
| [v1.5.0](https://github.com/wargoblin/erdos-287-lean/releases/tag/v1.5.0) | 17,457 | $2^{21962}$ | 6,612 |
| [v1.6.0](https://github.com/wargoblin/erdos-287-lean/releases/tag/v1.6.0) | 17,457 | $2^{21962}$ | 6,612 |
| [v1.7.0](https://github.com/wargoblin/erdos-287-lean/releases/tag/v1.7.0) | 17,482 | $2^{21995}$ | 6,622 |
| [v1.8.0](https://github.com/wargoblin/erdos-287-lean/releases/tag/v1.8.0) | 17,497 | $2^{22015}$ | 6,628 |
| [v1.9.0](https://github.com/wargoblin/erdos-287-lean/releases/tag/v1.9.0) | 17,514 | $2^{22037}$ | 6,634 |
| [v1.10.0](https://github.com/wargoblin/erdos-287-lean/releases/tag/v1.10.0) | 17,612 | $2^{22167}$ | 6,673 |
| [v1.10.1](https://github.com/wargoblin/erdos-287-lean/releases/tag/v1.10.1) | 17,612 | $2^{22167}$ | 6,673 |
| [v1.11.0](https://github.com/wargoblin/erdos-287-lean/releases/tag/v1.11.0) | 17,647 | $2^{22213}$ | 6,687 |
| [v1.12.0](https://github.com/wargoblin/erdos-287-lean/releases/tag/v1.12.0) | 17,703 | $2^{22287}$ | 6,710 |
| [v1.13.0](https://github.com/wargoblin/erdos-287-lean/releases/tag/v1.13.0) | 17,733 | $2^{22327}$ | 6,722 |
| [v1.14.0](https://github.com/wargoblin/erdos-287-lean/releases/tag/v1.14.0) | 17,882 | $2^{22524}$ | 6,781 |
| [v1.15.0](Lean/Erdos287.lean) | 17,901 | $2^{22549}$ | 6,788 |

The [original preprint](https://hexagonmath.org/2612.10577v1) describes the first row. OpenAI Dot supplied [two witnesses in v1.5.0](extensions/13965/README.md). Version 1.6.0 sharpened Chen's harmonic estimate by using $2.7182818283<e$. Dot provided [25 more witnesses in v1.7.0](data/total-14409.txt#L13967-L13991), [15 in v1.8.0](data/total-14409.txt#L13992-L14006) and [17 in v1.9.0](data/total-14409.txt#L14007-L14023).

Dot added [98 witnesses in v1.10.0](data/total-14409.txt#L14024-L14121). Version 1.10.1 updated Lean and mathlib to 4.37.1 without changing the tables.

Dot supplied [35 more witnesses in v1.11.0](data/total-14409.txt#L14122-L14156), [56 in v1.12.0](data/total-14409.txt#L14157-L14212) and [30 in v1.13.0](data/total-14409.txt#L14213-L14242).

Dot contributed [149 witnesses in v1.14.0](data/total-14409.txt#L14243-L14391) and [19 more in v1.15.0](data/total-14409.txt#L14392-L14410). The last 19 raise the endpoint from about $2.6546\times10^{6780}$ to $9.6581\times10^{6787}$. Some 6,788-digit integers still exceed the new endpoint.

## What remains to be proved

The first maximum outside this certificate is $B+1=\lfloor5.4365636566\cdot10650019887263^{521}\rfloor+1$. The argument in [§2 of the exposition](EXPOSITION.md#2-turning-two-omissions-into-an-interval) would cover it with a prime $q>137$ and an integer $r\ge 1$ such that $2q^r+1$ is prime and

$$
2q^r+1\le B+1\le\left\lfloor5.4365636566\,q^r\right\rfloor.
$$

One more pair would only extend the finite range. A proof by this method would need an unbounded chain of overlapping or adjacent intervals, or a separate argument that handles all remaining maxima. Even infinitely many suitable pairs would leave a gap in the proof if their intervals were too far apart.

## Contributing

For a numerical extension, start after index 14409 in [the second table](data/total-14409.txt). Check [open pull requests](https://github.com/wargoblin/erdos-287-lean/pulls) for overlapping work. A small PR with the new rows, the base commit and a reproducible check is enough for review. See the [two-row example](extensions/13965/README.md) and [verification instructions](VERIFICATION.md). For a new argument, state which assumptions it needs and which cases remain open.

## Reproduce the theorem

Install [elan](https://github.com/leanprover/elan) and Git. From the project root, run

```sh
export LEAN_NUM_THREADS=1
lake exe cache get Mathlib.Algebra.BigOperators.Intervals \
  Mathlib.Analysis.Complex.ExponentialBounds Mathlib.Analysis.SpecialFunctions.Log.Basic \
  Mathlib.Data.Nat.Prime.Basic Mathlib.NumberTheory.LucasPrimality \
  Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum \
  Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
lake build
lake env lean Lean/Erdos287.lean
```

[Lean 4.37.1](lean-toolchain) and [mathlib 4.37.1](lake-manifest.json) are pinned. The cache command downloads dependencies. The single-thread setting limits peak memory on large blocks. The local certificate still has to be checked. For both headline theorems the expected axiom list is `[propext, Classical.choice, Quot.sound]`.

## How the proof fits together

1. [LocalGap](Lean/LocalGap.lean) handles $n_k\le738$ and proves that a single pair $2q^r,2q^r+1$ rules out an interval of possible maxima when $q>137$ and $2q^r+1$ are prime.
2. [RowPrimality](Lean/RowPrimality.lean) proves the primality tests used by the certificate. [JoinWindows](Lean/JoinWindows.lean) checks that the intervals leave no gap.
3. [1,119 blocks](Lean) contain 17,901 witnesses. [Through22549](Lean/Through22549.lean) joins them to the small cases and proves the comparison with the power of two.

The [clean build workflow](.github/workflows/certificate.yml) distributes the blocks over 16 Linux jobs and checks the joined theorem in a final job.

The two [data tables](data) suffice to regenerate the blocks. An independent Python arithmetic check uses a different small-case argument and Pocklington's criterion. Neither Python nor a primality oracle is part of the Lean proof.

## Sources and scope

The question comes from P. Erdős and R. L. Graham, *Old and New Problems and Results in Combinatorial Number Theory* (1980), p. 33. See also [T. F. Bloom, Erdős Problem #287](https://www.erdosproblems.com/287) and the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/072572e53e08a232a06d93b08999e79c6414cb0e/FormalConjectures/ErdosProblems/287.lean).

The prime-power construction, the threshold 137 and the use of overlapping intervals are adapted from [Wankang Chen, §10](https://github.com/Usernames686/erdos-287-asymptotic-preprint/blob/46a0a033aaa06c6cfdde90d54b02e5c3a2d116e2/effective_main/erdos287_effective_main.tex#L3024-L3079). We use a slightly shorter interval for each pair. The contribution of this package is a separately generated certificate, joined from the small cases through $B$, with a Lean proof.

Related finite work includes [Woett's good-prime chains](https://www.erdosproblems.com/forum/thread/287#post-6278), [DCYYSOFT's R78](https://github.com/DCYYSOFT/sparse-egyptian-fractions/blob/2b55603e0c9db1ae0030165e6b5667b07b49442e/erdos-287/R78/Erdos287/R78.lean#L146-L202), [sloan111's arithmetic certificate](https://github.com/lefttosolve2/open-math-agents/pull/333331) and [mmayasaurus's continuous Lean proof through High38](https://github.com/mmayasaurus/erdos-287-lean/blob/c22a8f6f8329e6e8b1df9e940616b71451c91a01/experiments/peer-sloan/FullContinuousHigh38.lean). The last of these incorporates work by Sloan and Wandy and reaches a 5,127-digit endpoint at the linked revision. None of these proofs is imported. No priority claim is intended.

## AI use and licence

OpenAI Dot found the last 446 witnesses, including the 19 added in v1.15.0. OpenAI Codex developed the argument and the earlier certificate, integrated the rows, formalized the improved harmonic estimate, ran the checks and drafted the manuscript. Internal AI review, Lean kernel checking and the arithmetic replay have different scopes. There has been no external peer review. The certificate establishes only this finite statement.

The code, data and technical documentation are distributed under the [Apache License 2.0](LICENSE). The certificate note (`finite.tex` and `finite.pdf`) is offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [attribution and changes](NOTICE) and [citation metadata](CITATION.cff).
