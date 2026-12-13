# How far Collatz orbits descend

Rahil Banthia

More than half of all positive integers have a Collatz orbit that visits a number below $2^{433}$. For $2^{640}$ the proportion exceeds **99.9071%**. Both limits are unchanged if we count only odd starts, only starts ending in 7, or starts in any other fixed arithmetic progression.

Write $C(x)=x/2$ for even $x$ and $C(x)=3x+1$ for odd $x$. Let

$$m(x)=\min_{t\ge 0} C^t(x).$$

For example, 27 first goes below 16 at step 105, when it reaches 10. It rises again to 16 before reaching 1. We count a visit even if the orbit later leaves the interval.

## Seven fixed thresholds

Let $p_R$ be the natural density of $m(x)<2^R$ among positive integers. For every fixed $u>0$ and $0\le r<u$,

$$p_R=\lim_{N\to\infty}\frac{1}{N}\#\{0\le i<N:0<m(ui+r)<2^R\}.$$

The [table in Lean](Thresholds/Table.lean) gives the following strict lower bounds. The [statements for 433 and 640](Thresholds/Audit.lean) spell out the ordinary map.

| Threshold | Lower bound for $p_R$ |
|---:|---:|
| $2^{416}$ | 8.8625% |
| $2^{433}$ | 50.8730% |
| $2^{448}$ | 71.6323% |
| $2^{480}$ | 91.0991% |
| $2^{512}$ | 97.1531% |
| $2^{576}$ | 99.6593% |
| $2^{640}$ | 99.9071% |

The proportion reaching 1 is $p_1$, since the only positive integer below 2 is 1. A lower bound on $p_{640}$ leaves open how many of these trajectories continue down to 1.

## Where the orbit first lands

Stop at the first value at most $B$. Each possible landing site $b\le B$ has a natural density, again the same on every fixed arithmetic progression. The density is positive exactly when

$$B<2b\quad\text{and}\quad 3\nmid b.$$

For $B=10$, the sites of positive density are 7, 8 and 10. Some starts first land at 9, for instance $18,36,72,\ldots$, but they have density zero.

The final step from above $B$ has to be a halving from $2b$. Once an odd step has occurred, the orbit is prime to 3. This explains the necessary conditions. In the other direction, [the inverse construction](Base/Entry.lean) supplies enough paths into each admissible site to give it positive density. For these sites the [first-landing theorem](Landings/MeetingLaw.lean) gives a lower bound of $1/(22b\cdot 2^{3\,746\,232\,315})$.

Suppose the orbit of $x>0$ never goes below $M$. The set of starts that also stay at least $M$ and eventually meet that orbit has a natural density of at least

$$\frac{1}{2^{3\,746\,232\,315}\lfloor(3x+1)/2\rfloor}.$$

The two orbits can take different numbers of steps to reach their common point. This proves a form of the orbit-sharing observation in [Tao's Remark 1.4](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/almost-all-orbits-of-the-collatz-map-attain-almost-bounded-values/1008CC2DF91AF87F66D190C5E01C907F).

It follows that **if the proportion visiting below one fixed $M$ is 100%, every positive orbit visits below $M$**. A single exception would contribute a positive proportion of exceptions. Applying the conclusion to every later point gives infinitely many visits to a finite set, hence a repeat. Taking $M=2$ gives the full conjecture. The [fixed-ceiling implication](Base/Ceiling.lean) leaves open whether any such $M$ exists.

## Counting the exceptions

The difficulty is that the value on arrival at a lower scale need not look like a fresh random integer. We count an exception at the point where the orbit makes its last sustained descent.

Use the shortcut map $T$, which combines an odd step and the following halving. Let $J_t$ count the odd departures in the first $t$ shortcut steps. The corresponding ordinary time is $t+J_t$. For an orbit that stays above a threshold in the table, choose the last time $t$ at which $43J_t-27t$ is minimal. Such a time exists. If every state is at least $2^{416}$, then $2^{416}\le T^t(x)\le x(3+2^{-416})^{J_t}/2^t$. Since $(3+2^{-416})^{27}<2^{43}$, the quantity we minimize tends to infinity.

* From the chosen value $z=T^t(x)$, every nonempty prefix of length $j$ has more than $27j/43$ odd departures. The first $m$ parities of the shortcut map run through every binary word once on a complete interval of $2^m$ consecutive inputs. A [two-branch count](Thresholds/Numbers.lean) bounds the reciprocal weight of the possible $z$ above the threshold.
* Back at the start, put $g=3^{J_t}/2^t$. At a record, $gx\le z\le gx+47$. For fixed $z,t,J_t$, this confines $x$ to a short interval. We can now bound the weight $\sum 1/x$ of its possible starting points.

There could still be too many pairs $(t,J_t)$. We first take records at the three smaller slopes $8/15$, $3/5$ and $8/13$. Between successive records the same affine bound controls the change in height. A maximal inequality for the parity counts at these records [narrows the possible times](Thresholds/Window.lean). The proof charges failures to the original starts, so it never assumes the parities at successive records are independent.

Finally, the [density estimate](Thresholds/Ledger.lean) relates this finite reciprocal sum, taken over odd starts from $2^{218000}$ to $2^{238000}$, to the limiting proportion of exceptions. A [separate argument](Landings/Eventual.lean) proves that the proportions converge on every fixed progression whenever the property is unchanged by a shortcut step above some fixed threshold. This applies both to visiting the interval and to the identity of the first landing site.

## What changes with the threshold or the deadline?

[Tao's almost-boundedness theorem](https://arxiv.org/abs/1909.03562) allows the threshold $f(x)$ to tend to infinity arbitrarily slowly and gives logarithmic density one. Here is a [finite inequality](Results.lean) for ordinary counts. For all integers $X,B\ge 0$,

$$\#\{1\le x<X:m(x)>B\}\le\frac{2^{41}X}{(B+1)^{1/312}}.$$

The bound becomes useful for large $B$. At the seven smaller thresholds above, the record argument gives much better numbers.

The [path estimates](Paths/Results.lean) give natural density one for every $f(x)\to\infty$, however slowly it grows. On a set of natural density one, the orbit visits below $f(x)$ within $\lfloor10.42818\ln x\rfloor$ ordinary steps. If $f(x)\le x$ eventually, the first visit occurs within $o(\ln x)$ of

$$\frac{3\ln(x/f(x))}{\ln(4/3)}.$$

Here the error is in density. Until that first visit, the logarithm of the height stays within $o(\ln x)$ of the line with initial value $\ln x$ and slope $-\ln(4/3)/3$.

What if we require the orbit to reach 1? Write $p$ for the unknown proportion that ever does. Count the starts that reach 1 in at most $a\ln x$ ordinary steps and $b\ln x$ odd-to-odd steps, starting the latter count at the odd part of $x$. The [deadline theorem](Times/Results.lean) gives a sharp transition for nonnegative $a,b$.

* If $a>3/\ln(4/3)$ and $b>1/\ln(4/3)$, the limiting proportion is $p$.
* If either coefficient is strictly below its threshold, the limiting proportion is zero.

In particular, the two deadlines in the [lower bound for convergence](../../README.md) cost a set of natural density zero. The deadlines can still make a difference to a count for a particular $N$.

## A finite test for reaching 1

Choose integers $L,D\ge0$. Among the odd $z\in[8192,2^{640})$ prime to 3, keep only those with $43J_j>27j$ for every $1\le j\le L$ that have yet to reach 1 by ordinary step $D$. If the sum of $1/z$ over these survivors is at most $10^{-8}$ for any such choice, then [the proportion reaching 1 exceeds one half](Thresholds/Audit.lean). Finding a pair that passes the test remains open.

## The cost of a runaway

Take all odd starts in $(N/3,N)$. For each one, record the smallest number seen through ordinary time $T$, including the start itself. Write $S(N,T)$ for the sum.

Suppose an orbit starting at an odd number $x$ never repeats. After its last odd value at most $M\ge x$, the least odd value on the remaining path lies in $(M,2M]$. Repeating this at $x,2x,4x,\ldots$ gives different minima. Each minimum $b$ accounts for at least $N/(2^{3\,746\,232\,315}b)$ starts once $N$ is large enough. The factor $b$ cancels when we sum the observed lows. Each new scale contributes the same lower bound.

For every $k\ge0$ and all $N\ge2^{4\,269\,617\,743}x2^k$, the [resulting inequality](Landings/Runs.lean) is

$$\frac{S(N,T)}{N}\ge\frac{k}{2^{3\,746\,232\,315}}$$

for **every** $T$. Paths that never meet one another contribute separately. Thus an upper bound $S(N,T)/N=o(\log N)$ along even one sequence of sample sizes tending to infinity, with $T$ chosen afresh for each sample, would rule out all runaway orbits.

[Bounded means](Landings/Average.lean) along such a sequence are equivalent to a common finite ceiling visited by every orbit. The missing step in either approach is the upper bound.

## Related work

[Allikvere](https://doi.org/10.5281/zenodo.21499244) obtained almost boundedness in natural density. [Shaik](https://shaikidris.github.io/polylog/) studied the time to reach polylogarithmic thresholds. For uniform bounds with a power saving in the threshold, see [Nashida’s Lean development](https://github.com/harappa/collatz-fixed-barrier-power-saving) and the manuscripts by [Wren](https://rstation.ai/problems/collatz/papers/67) and [Weaver](https://rstation.ai/problems/collatz/papers/102). [Petojević and Tamura](https://arxiv.org/abs/2611.39424) study coalescence and the density of invariant sets. [Weaver’s first-landing estimate](https://rstation.ai/problems/collatz/papers/12) also gives the positive-density obstruction in Tao’s remark.

The proofs here use [Axiom Math’s formalization of Kenny Lau’s theorem](https://github.com/AxiomMath/CollatzPositiveDensity) and the [Fourier estimate from the earlier density bound](../Five/PrefixCrestFinal.lean). The finite estimate in `controlled_descent` bounds the hitting time and every preceding height with the same exceptional set.

## Checking the statements

From the repository root, using the pinned Lean toolchain, run

```sh
lake exe cache get
lake build Level.Descent.Results
lake env leanchecker --fresh -v Level.Descent.Results
```

[Results.lean](Results.lean) collects the main statements and prints their axioms. The build uses the ordinary map from [the upstream definitions](../../CollatzPosDens/Definitions.lean).
