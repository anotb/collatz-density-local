# Counting fast Collatz trajectories in an open interval

Rahil Banthia

Let $D(N)$ count odd integers $x$ strictly between $N/3$ and $N$
whose first visit to $1$ takes at most $\lfloor 10.42818\ln x\rfloor$
ordinary Collatz steps and at most $\lfloor 3.47606\ln x\rfloor$
departures from odd integers. The final $1$ does not count as a departure.

**Theorem.** For every integer $N\ge 4$,

$$
D(N)\ \ge\ \frac{N}{2^{38053}}.
$$

For every natural number $N$, including zero, the integer count
is at least $\lfloor N/2^{38053}\rfloor$, hence at least
$\lfloor N/2^{65536}\rfloor$. The cutoff for the unrounded statement
is sharp because $D(3)=0$.

[Lean theorem](IntervalSolution.lean) · [Statement](IntervalChallenge.lean) · [Build instructions](#building-the-project)

The exponent falls from [54,604](https://github.com/anotb/collatz-density-local/tree/78408337962d97892a766d654872536fb8c7c976) to **38,053** with the same
interval and time limits. The denominator has 11,456 decimal digits.
Both bounds have $K=4$. The [paper](paper/interval.pdf) describes the
earlier result.

## Where the improvement comes from

For large $N$, group trajectories by their last odd value at least
$2^{14{,}233}$. Working backwards from there, a shorter sequence of
inverse steps reaches a residue class where the visit estimate applies.
That change accounts for 16,274 of the 16,551 bits saved.

| Contribution to the exponent | Earlier proof | This proof |
|---|---:|---:|
| [Last high values](D37DeltaIceMeltTransfer.lean) | 771 | 771 |
| [Paired inverse paths](D37DeltaIceMeltFive.lean) | 19,797 | 19,534 |
| [Reaching a suitable residue class](D37DeltaIceHarvestDensity.lean) | 33,902 | 17,628 |
| [Visits within the deadlines](D37DeltaIceAir.lean) | 120 | 120 |
| [Repeated counts](D37DeltaPathUnit.lean) | 14 | 0 |
| **Total** | **54,604** | **38,053** |

The [five-bit comparison](D37DeltaIcePentaCompare.lean) treats all 32
binary endings together. The [final count](D37DeltaIceMeltJoin.lean)
uses the [finite-range estimate](D37DeltaIceOne.lean) for smaller cutoffs
and the inverse paths for larger ones. [IntervalSolution.lean](IntervalSolution.lean)
exposes both bounds as `CollatzInterval.fast_count` and the sharp cutoff
as `CollatzInterval.sharp_cutoff`.

## Building the project

Lake fetches all four proof libraries at the commits specified in
[the manifest](lake-manifest.json). They contain the [Foundation](https://github.com/anotb/collatz-density-foundation/tree/b14a241be34ab9e6a268d5033f3924760f447c22) estimates,
the paired path comparison ([Pairs](https://github.com/anotb/collatz-density-pairs/tree/324fc1d7c4b9c81da40908e73bdc0077183e664f)), the last high values
([Sources](https://github.com/anotb/collatz-density-sources/tree/719847ffd93bd207f18332e17a23322ec017222e)) and the interval estimates ([Visits](https://github.com/anotb/collatz-density-visits/tree/8db39f483552452447c1ced26f0e5463b4777365)).

Run from the project root on a little-endian machine with Lean 4.35.0-rc2,
Python 3.11 or later, a C11 compiler and a C++17 compiler. On Windows,
use the Visual Studio x64 tools prompt.

```sh
lake exe cache get
lake build IntervalSolution
```

The Mathlib revision is [065356127](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55).
The five source checkouts take about 12 GB before Git history. The first
build generates another 34.3 GB of tables, including 120 files for the
[18-trit estimate](witness/produce.py). Allow additional space for
Mathlib, compiled Lean objects and temporary files. The 18-trit generator
alone needs about 10 GB of RAM.

The generators compute candidate tables. The build checks their digests,
and Lean verifies the inequalities on their entries.

For a matching statement build, use `lake build IntervalChallenge`.
This file imports only Mathlib. The two statement placeholders belong
to the comparison template. The solution never imports this template.
[comparator.json](comparator.json) lists both theorem names and the
permitted axioms. The compiled proof of each theorem uses only
`propext`, `Quot.sound` and `Classical.choice`.

## Sources

[Lech Mazur](https://www.proofatlas.ai/formalizations/positive-density-log-time-collatz/)
proved positive density for convergence in logarithmic time. This proof
builds on [Kenny Lau's quantitative refinement](https://hexagonmath.org/2610.00249v2), the
[Lean development by Axiom Math](https://github.com/AxiomMath/CollatzPositiveDensity/tree/c2e1f71e5ac8f54292d633cda70d23853c4e2c42) and the earlier local count.
See [NOTICE](NOTICE) for attribution and [formalization.yaml](formalization.yaml)
for the scope of the proof and the role of AI tools.
