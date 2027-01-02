# Counting fast Collatz trajectories in an open interval

Rahil Banthia

Let $D(N)$ count odd integers $x$ strictly between $N/3$ and $N$
whose first visit to $1$ takes at most $\lfloor 10.42818\ln x\rfloor$
ordinary Collatz steps and at most $\lfloor 3.47606\ln x\rfloor$
departures from odd integers. The final $1$ does not count as a departure.

**Theorem.** For every integer $N\ge 4$,

$$
D(N)\ \ge\ \frac{N}{2^{25715}}.
$$

For every natural number $N$, including zero, the integer count
is at least $\lfloor N/2^{25715}\rfloor$, hence at least
$\lfloor N/2^{65536}\rfloor$. The cutoff for the unrounded statement
is sharp because $D(3)=0$.

[Lean theorem](IntervalSolution.lean) · [Statement](IntervalChallenge.lean) · [Build instructions](#building-the-project)

The [previous proof](https://github.com/anotb/collatz-density-local/tree/4054f88bfe7775b873b2da95805eb8a397bfb1f9) gave exponent 38,053 with the same interval and time limits.
The new exponent is **25,715**. The denominator has 7,741 decimal digits.
Both bounds have $K=4$. The [paper](paper/interval.pdf) covers the earlier
54,604 result.

## Where the improvement comes from

For an odd integer $y$, a backward step with $e$ halvings gives
$(2^e y-1)/3$. Which choices work depends on the last digits of $y$
in base three. A long sequence of choices can cost too much time,
even when every division is exact.

The proof starts from numbers known to reach 1 quickly. It counts
backward paths in groups, allowing a small fraction of ternary endings
to fail at each stage. The [first two comparisons](FanTwinStart.lean)
leave at most one part in $2^{74}$ at 3,762 ternary digits.
[Two more](FanTwinRoute.lean) reduce that fraction to $2^{-338}$ at
8,271 digits and $2^{-2163}$ at 17,757 digits.

The last two comparisons use the binary digits of a number to predict
the choices along a path. The proof records [where the path was earlier](FanTwinView.lean)
and uses [two adjacent digits](FanTwinRead.lean) to refine a prediction.
The correction has opposite effects on two possible continuations.
[Pairing them](FanTwinFold.lean) bounds the total cost without assuming
the starting numbers have uniformly distributed digits.

| Contribution to the exponent | Bits |
|---|---:|
| [Selecting starting values with a common time to 1](FanTideRotateRiver.lean) | 2,179 |
| [Four comparisons, including the initial moves](FanTwinRoute.lean) | 9,679 |
| [531 odd moves in the final part of the path](FanTwinStart.lean) | 13,737 |
| [Counting visits within the two time limits](FanJetEnd.lean) | 120 |
| **[Total](FanTwinGo.lean)** | **25,715** |

[DensityTwin.lean](DensityTwin.lean) combines these estimates with
the finite-range bound. [IntervalSolution.lean](IntervalSolution.lean)
gives the two public statements, `CollatzInterval.fast_count` and
`CollatzInterval.sharp_cutoff`.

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
The five source checkouts take about 13 GB before Git history. The first
build generates another 52 GB of tables. These include the [18-trit estimate](witness/produce.py)
and [the two-digit comparison](witness/january/produce.py). Allow additional space for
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
The path comparison uses [Plasma AI’s stationary reversal](https://github.com/plasma-ai/collatz/blob/71b53079bf1e9524b1e8b6272414136e5109a76c/wiki/theory/models_computation/tao_power_rate/L14009_variable_inversion_density/comparison.md)
with a [new table](FanTideMask.lean) on the 162 units modulo 243.
See [NOTICE](NOTICE) for attribution and [formalization.yaml](formalization.yaml)
for the scope of the proof and the role of AI tools.
