# Reproducing the finite bound

## Lean

Follow the [build instructions](README.md#reproduce-the-theorem) from a checkout without a project build directory. The toolchain is Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`). The manifest fixes mathlib 4.37.1 at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. An initial build needs network access for the dependencies. The 1,109 blocks take substantially longer to check than the general lemmas. Rerunning `lake build` reuses finished blocks.

Inspect [Erdos287.lean](Lean/Erdos287.lean). It quantifies over strictly increasing sequences of natural numbers with first term greater than one. The reciprocal sum is in the reals, and the maximum is taken over all $k-1$ adjacent pairs. The exact bound uses natural-number division by $5\,000\,000\,000$. Its coefficient $27182818283/5000000000$ equals $5.4365636566$ exactly.

The final audit should include

```text
'finite287Exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'finite287' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[The row checker](Lean/JoinWindows.lean) reduces every batch with `decide +kernel`. It checks the starting interval, both primality witnesses and the inequality required to join each row. [The primality proof](Lean/RowPrimality.lean) uses recursive factor certificates for $q$ and Lucas's test with base $2$ or $-2$ for $2q^r+1$. The last step of [the joined proof](Lean/Through22327.lean) checks the power-of-two lower bound. No primality claim from the generator is assumed.

## Independent arithmetic check

Use Python 3.9 or later. With [uv](https://docs.astral.sh/uv/) the command below selects Python 3.13 and gmpy2 2.3.2. It can run from a source checkout without Lean.

```sh
uv run --python 3.13 --no-project --with gmpy2==2.3.2 \
  python -uB data/verify-dyadic-prime-powers.py --tail data/total-14241.txt 22327
```

Expected output

```text
Verified 2..682 and 3491 pairs through 2^3500.
Last covered integer has 1054 digits.
Verified 14242 additional pairs through 2^22327.
```

For a slower run using only the standard library, use `python3 -uB data/verify-dyadic-prime-powers.py --stdlib --tail data/total-14241.txt 22327`. Omitting `--tail` checks only the first table.

The Python check starts by ruling out $M\le682$ with exact rational arithmetic. The first prime-power interval starts at 563, so this shorter prefix suffices. For each row the program verifies $q$ by trial division and writes $P=2q^r+1$. It checks

$$
2^{P-1}\equiv1\pmod P,\qquad
\gcd(2^{(P-1)/q}-1,P)=1,\qquad q^{2r}>P.
$$

For every prime factor $\ell$ of $P$, the order of $2$ modulo $\ell$ must then be divisible by $q^r$. Hence $\ell>\sqrt P$, proving primality. The program checks every interval join directly with integers. This replays the arithmetic on the same witnesses. It does not check the Lean proof or establish the mathematical reduction on its own.

## Data and regeneration

Each row holds three decimal integers, the index, $q$ and $r$. In the first table, $9\le i\le3499$ and $2^i<2q^r\le(4/3)2^i$. In the second, $0\le j\le14241$ and $X_j<2q^r\le(16/15)X_j$ for $X_j=2^{3500}(5/2)^j$. These ranges explain how the witnesses were spaced. Lean only needs the actual joins.

SHA-256 digests of the two text files with LF line endings

```text
a312a3d4547ba559610710ac72bca7042942e79c951c5b2b4260cbdbeb352686  data/2026-12-12-dyadic-prime-powers.txt
e6365813f13638fad841230dbbb0495e36fb91e1e814577abe2cf74200c967d5  data/total-14241.txt
```

To reconstruct the 1,109 blocks and their join in a fresh directory, run the following from the root with a POSIX shell and Python 3.9 or later. The comparisons should finish silently with exit status zero.

```sh
out=$(mktemp -d)
python3 -B data/emit-windows.py --parts "$out/Blocks" \
  data/2026-12-12-dyadic-prime-powers.txt data/total-14241.txt \
  > "$out/Through22327.lean"
for f in "$out"/Blocks/*.lean; do cmp "$f" "Lean/${f##*/}" || exit 1; done
cmp "$out/Through22327.lean" Lean/Through22327.lean
```

## Release checks

The dyadic table is unchanged. The first 14,212 rows of the second table reproduce the [v1.12.0 table](https://github.com/wargoblin/erdos-287-lean/blob/72b1eea0c0a740a693828d2fdde8cc3778bdf314/data/total-14211.txt) byte for byte. Its SHA-256 digest is `b1af133aa4482aa2effef6c154255783d945ede38ebe91bdd5a230203230b5c7`. OpenAI Dot supplied [rows 14212 through 14241](data/total-14241.txt#L14213-L14242). The [local harmonic lemma](Lean/LocalGap.lean) uses Mathlib’s `Real.exp_one_gt_d9`. Each row certifies coverage through $\lfloor5.4365636566\,q^r\rfloor$. The Python replay uses the same integer quotient.

For an intermediate batch, the generator keeps the old boundary $\lfloor16q^r/3\rfloor$ when it suffices to reach the next row. Otherwise it uses the larger boundary. The last batch always uses the larger one. Regeneration with CPython 3.13.18 reproduced all 1,106 earlier full block sources byte for byte. Nine new pairs complete [block 17696](Lean/WindowBlock17696.lean). The next 16 fill [block 17712](Lean/WindowBlock17712.lean), and the last five form [block 17728](Lean/WindowBlock17728.lean).

### Clean build

The [GitHub Actions workflow](.github/workflows/certificate.yml) starts with no project build directory. It assigns every sixteenth block to the same worker to distribute the cost of the large exponents. Each worker builds its blocks from source. The final job checks for every expected compiled module, runs `lake build` with the outputs from this run and checks both public axiom reports. The [run history](https://github.com/wargoblin/erdos-287-lean/actions/workflows/certificate.yml) records the outcomes.

The Lean and Python checks share input data. They do not constitute independent human verification or peer review.
