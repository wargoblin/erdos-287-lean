# Reproducing the finite bound

## Lean

Follow the [build instructions](README.md#reproduce-the-theorem) from a checkout without a project build directory. The toolchain is Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). The manifest fixes mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. An initial build needs network access for the dependencies. The 1,095 blocks take substantially longer to check than the general lemmas. Rerunning `lake build` reuses finished blocks.

Inspect [Erdos287.lean](Lean/Erdos287.lean). It quantifies over strictly increasing sequences of natural numbers with first term greater than one. The reciprocal sum is in the reals, and the maximum is taken over all $k-1$ adjacent pairs. The exact bound uses natural-number division by $5\,000\,000\,000$. Its coefficient $27182818283/5000000000$ equals $5.4365636566$ exactly.

The final audit should include

```text
'finite287Exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'finite287' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[The row checker](Lean/JoinWindows.lean) reduces every batch with `decide +kernel`. It checks the starting interval, both primality witnesses and the inequality required to join each row. [The primality proof](Lean/RowPrimality.lean) uses recursive factor certificates for $q$ and Lucas's test with base $2$ or $-2$ for $2q^r+1$. The last step of [the joined proof](Lean/Through22037.lean) checks the power-of-two lower bound. No primality claim from the generator is assumed.

## Independent arithmetic check

Use Python 3.9 or later. With [uv](https://docs.astral.sh/uv/) the command below selects Python 3.13 and gmpy2 2.3.2. It can run from a source checkout without Lean.

```sh
uv run --python 3.13 --no-project --with gmpy2==2.3.2 \
  python -uB data/verify-dyadic-prime-powers.py --tail data/total-14022.txt 22037
```

Expected output

```text
Verified 2..682 and 3491 pairs through 2^3500.
Last covered integer has 1054 digits.
Verified 14023 additional pairs through 2^22037.
```

For a slower run using only the standard library, use `python3 -uB data/verify-dyadic-prime-powers.py --stdlib --tail data/total-14022.txt 22037`. Omitting `--tail` checks only the first table.

The Python check starts by ruling out $M\le682$ with exact rational arithmetic. The first prime-power interval starts at 563, so this shorter prefix suffices. For each row the program verifies $q$ by trial division and writes $P=2q^r+1$. It checks

$$
2^{P-1}\equiv1\pmod P,\qquad
\gcd(2^{(P-1)/q}-1,P)=1,\qquad q^{2r}>P.
$$

For every prime factor $\ell$ of $P$, the order of $2$ modulo $\ell$ must then be divisible by $q^r$. Hence $\ell>\sqrt P$, proving primality. The program checks every interval join directly with integers. This replays the arithmetic on the same witnesses. It does not check the Lean proof or establish the mathematical reduction on its own.

## Data and regeneration

Each row holds three decimal integers, the index, $q$ and $r$. In the first table, $9\le i\le3499$ and $2^i<2q^r\le(4/3)2^i$. In the second, $0\le j\le14022$ and $X_j<2q^r\le(16/15)X_j$ for $X_j=2^{3500}(5/2)^j$. These ranges explain how the witnesses were spaced. Lean only needs the actual joins.

SHA-256 digests of the two text files with LF line endings

```text
a312a3d4547ba559610710ac72bca7042942e79c951c5b2b4260cbdbeb352686  data/2026-12-12-dyadic-prime-powers.txt
3cd0a833a3e460a6eae574c9a655db6668c246a075e874ce6a32486779075c43  data/total-14022.txt
```

To reconstruct the 1,095 blocks and their join in a fresh directory, run the following from the root with a POSIX shell and Python 3.9 or later. The comparisons should finish silently with exit status zero.

```sh
out=$(mktemp -d)
python3 -B data/emit-windows.py --parts "$out/Blocks" \
  data/2026-12-12-dyadic-prime-powers.txt data/total-14022.txt \
  > "$out/Through22037.lean"
for f in "$out"/Blocks/*.lean; do cmp "$f" "Lean/${f##*/}" || exit 1; done
cmp "$out/Through22037.lean" Lean/Through22037.lean
```

## Release checks

The dyadic table is unchanged. The first 14,006 rows of the second table reproduce the [v1.8.0 table](https://github.com/wargoblin/erdos-287-lean/blob/be3859edee6f7741565161612f6e6b51074b55d9/data/total-14005.txt) byte for byte. Its SHA-256 digest is `5ede53444716bfada2a1116de88045558c9d3c0482c34de9999ac553cf4515c3`. OpenAI Dot supplied rows 14006 through 14022. The [local harmonic lemma](Lean/LocalGap.lean) uses Mathlib’s `Real.exp_one_gt_d9`. Each row certifies coverage through $\lfloor5.4365636566\,q^r\rfloor$. The Python replay uses the same integer quotient.

For an intermediate batch, the generator keeps the old boundary $\lfloor16q^r/3\rfloor$ when it suffices to reach the next row. Otherwise it uses the larger boundary. The last batch always uses the larger one. Regeneration with CPython 3.13.18 reproduced all 1,093 earlier full block sources byte for byte. Seven new pairs join the final nine from v1.8.0 to complete [block 17488](Lean/WindowBlock17488.lean). The remaining ten form [block 17504](Lean/WindowBlock17504.lean).

The [GitHub Actions workflow](.github/workflows/certificate.yml) starts with no project build directory. It assigns every sixteenth block to the same worker to distribute the cost of the large exponents. Each worker builds its blocks from source. The final job checks for every expected compiled module, runs `lake build` with the outputs from this run and checks both public axiom reports. The [run history](https://github.com/wargoblin/erdos-287-lean/actions/workflows/certificate.yml) records the outcomes.

The Lean and Python checks share input data. They do not constitute independent human verification or peer review.
