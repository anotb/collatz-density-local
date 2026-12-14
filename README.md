# An explicit lower bound for Collatz convergence

For every positive integer $N$, at least

$$\left\lfloor\frac{N}{2^{414\,806}}\right\rfloor$$

odd integers $n$ in $(N/3,N)$ reach 1 within both $\lfloor10.42818\ln n\rfloor$ ordinary Collatz steps and $\lfloor3.47606\ln n\rfloor$ Syracuse steps.

[Solution.lean](Solution.lean) proves the theorem as `CollatzLocal.localized_positive_density`. [Challenge.lean](Challenge.lean) gives Comparator the statement and the two maps.

## How far do most orbits descend?

More than **50.8730%** of positive integers visit a number below $2^{433}$, and more than **99.9071%** visit one below $2^{640}$. Both proportions are limiting densities. They are the same on every fixed arithmetic progression.

The [descent note](Level/Descent) gives seven thresholds, the exact set of first landing sites of positive density and a consequence of a single orbit escaping to infinity. [Results.lean](Level/Descent/Results.lean) collects the statements.

## From 259,526,215 digits to 124,870

Work backwards from 5. In the [previous proof](https://github.com/anotb/collatz-density-local/tree/aeca071a5b02e89c5947f41018f67d0acfd660b0#counting-paths-through-5) we stopped every branch after the same number of odd steps. This time we [stop branches as they enter a range of sizes](Level/Count/Tree/TreeCut.lean). One forward path can visit at most one of the stopping points, so we can still [add their counts](Level/Count/Tree/Union.lean).

The larger saving comes from how we find paths into that tree. Previously we had to steer a path through a number with 99,652 prescribed digits in base 3. We now [choose groups of numbers by their last 600 digits](Level/Count/Selection/SelectApply.lean#L33-L41). In each chosen group, at least $511/512$ of the choices for the next 1,800 digits pass the test. That leaves enough freedom to build much shorter paths.

At least $2^{16\,156}$ stopping points survive. Each has a path from an integer $t\le 2^{426\,892+3\,804}$. For $N\ge 2^{830\,618}$, [at least $N/(2^{266}t)$ starts](Level/Count/Tree/Range.lean) pass through that integer and meet both deadlines. This gives the new exponent

$$426\,892+3\,804+266-16\,156=414\,806.$$

A [separate estimate](Level/Count/Tree/Sprout.lean) covers the smaller values of $N$. [AllSizes.lean](Level/Count/AllSizes.lean) combines the estimates. The [final count](Level/Count/Main/FinishGain.lean) also checks the number of decimal digits in $2^{414\,806}$.

## Checking the proof

With [elan](https://github.com/leanprover/elan) installed, run these commands in the repository root.

```sh
lake exe cache get
lake build Challenge Solution
lake build Level.Count.Audit
lake build Level.Descent.Results
```

[Audit.lean](Level/Count/Audit.lean) restates the conclusion with the two maps written out and prints the axioms. The proof uses `propext`, `Classical.choice` and `Quot.sound`. On Linux with [bubblewrap](https://github.com/containers/bubblewrap), `lake comparator` checks the solution against the challenge using [comparator.json](comparator.json).

## Sources

We use the map definitions and 1,039 files under [CollatzPosDens](CollatzPosDens) from [Axiom Math’s formalization](https://github.com/AxiomMath/CollatzPositiveDensity/tree/c2e1f71e5ac8f54292d633cda70d23853c4e2c42) of [Kenny Lau’s theorem](https://hexagonmath.org/2610.00249v2). [The upstream check](scripts/check_upstream.py) verifies the Git blob hashes of the 1,039 files. The [previous proof](https://github.com/anotb/collatz-density-local/tree/0571e7e7dc36bbb10bb3e2e3b3dd17a5909dc60a) is in [Level/Five](Level/Five).

[NOTICE](NOTICE) records attribution. [formalization.yaml](formalization.yaml) describes the dependencies, AI contributions and review.

Rahil Banthia · [Apache-2.0](LICENSE)
