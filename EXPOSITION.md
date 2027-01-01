# Two consecutive denominators that cannot occur

**Erdős problem 287 · A finite result.** The argument below proves that any counterexample has largest denominator greater than $2^{22287}$. The unrestricted problem remains open. See the [certificate note](finite.pdf).

Let $a$ and $M$ be the smallest and largest members of a finite set of distinct integers greater than one whose reciprocals sum to one. The aim is to find two consecutive integers in $[a,M]$ which must both be absent. Since the endpoints are present, this forces a gap of at least three. If the argument excludes an endpoint, that value of $M$ is impossible.

## 1. How to force an omission

Take a prime power $t=q^r\le M$ with $r\ge1$. Write $h=\lfloor M/t\rfloor$ and let $D$ be the least common multiple of $1,\ldots,h$. Suppose

$$
h<q,\qquad \sum_{j=1}^h D/j < q.
$$

Multiply the reciprocal sum by $tD$ and reduce modulo $q$. Every term now has a denominator coprime to $q$ after cancellation, since $M<qt$. Terms from denominators not divisible by $t$ vanish. A selected multiple $jt$ contributes the positive integer $D/j$. The right side $tD$ vanishes. No nonempty set of those positive integers can sum to a multiple of $q$. **Every multiple of $t$ is absent.**

For example, when $h=5$ the weights are $60,30,20,15,12$, with sum 137. For $h=1,2,3,4$ the sums are $1,3,11,25$ respectively.

## 2. Turning two omissions into an interval

The integral of $1/x$ gives

$$
1\le\sum_{n=a}^{M}\frac1n < \log\frac{M}{a-1}.
$$

Thus $a-1<M/e$. Use the exact rational $c=2.7182818283$. Mathlib proves $c<e$ in `Real.exp_one_gt_d9`. Whenever $n+1\le M$ and $M\le cn$, we get $a-1<M/e<n$, so $a\le n$. Excluding $n$ and $n+1$ now suffices.

Let $q>137$ be prime, let $t=q^r$ with $r\ge1$, and suppose $P=2t+1$ is prime. For every integer

$$
P\le M\le\left\lfloor 2ct\right\rfloor
$$

we have $M<6t$ and $M<3P$. Part 1 applied to $t$ excludes $2t$, and applied to $P$ excludes $P$. The preceding paragraph applies with $n=2t$. This is the prime-power argument of [Wankang Chen, §10](https://github.com/Usernames686/erdos-287-asymptotic-preprint/blob/46a0a033aaa06c6cfdde90d54b02e5c3a2d116e2/effective_main/erdos287_effective_main.tex#L3024-L3079). The [Lean proof](Lean/LocalGap.lean) checks $M\le 2ct$ as $5000000000M\le 27182818283t$.

## 3. Starting the chain by hand

At least two denominators require $M\ge3$. At $M=3$ the rule for $t=3$ excludes the maximum. In each following row, the two prime powers in the last column divide the indicated sites in order. Part 1 applies to each power throughout the row, as can be checked at the largest $M$. The pair also satisfies $n+1\le M$ and $3M\le8n$ throughout, which suffices since $8/3<c$.

| Possible $M$ | Excluded $n,n+1$ | Prime powers |
| ---: | ---: | ---: |
| 4–5 | 3, 4 | 3, 4 |
| 6–7 | 4, 5 | 4, 5 |
| 8–15 | 7, 8 | 7, 8 |
| 16–20 | 13, 14 | 13, 7 |
| 21–31 | 16, 17 | 16, 17 |
| 32–63 | 31, 32 | 31, 32 |
| 64–154 | 61, 62 | 61, 31 |
| 155–304 | 121, 122 | 121, 61 |
| 305–738 | 277, 278 | 277, 139 |

For instance, in the last row $738<3\cdot277$ and $738<6\cdot139$. The weight sums are at most 3 and 137. These nine rows correspond to [`small_prefix`](Lean/LocalGap.lean).

## 4. Checking the long chain

Start with $A=738$. For each of the 17,703 entries $(q,r)$, check the two primality claims and $2q^r\le A$. Part 2 covers every new integer from $A+1$ through $\lfloor 2cq^r\rfloor$. Replace $A$ by this endpoint and continue.

The first row has $q=281$, $r=1$, so its interval is $[563,1527]$. The last row has $q=15124486604993$ and $r=509$. The [formal proof](Lean/Erdos287.lean) checks every join and concludes

$$
A=\left\lfloor5.4365636566\cdot15124486604993^{509}\right\rfloor>2^{22287}.
$$

No estimate for the frequency of such prime pairs is needed. The construction gives no guarantee that the chain can be continued indefinitely.

[Reproduction instructions](VERIFICATION.md) · [Sources and AI disclosure](README.md#ai-use-and-licence)
