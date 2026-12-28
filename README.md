# Counting fast Collatz trajectories in an open interval

Rahil Banthia

Let $D(N)$ count odd integers $x$ strictly between $N/3$ and $N$
whose first visit to $1$ takes at most $\lfloor 10.42818\ln x\rfloor$
ordinary Collatz steps and at most $\lfloor 3.47606\ln x\rfloor$
departures from odd integers. The final $1$ does not count as a departure.

**Theorem.** For every integer $N\ge 4$,

$$
D(N)\ \ge\ \frac{N}{2^{54604}}.
$$

For every natural number $N$, including zero, the integer count
is at least $\lfloor N/2^{54604}\rfloor$, hence at least
$\lfloor N/2^{65536}\rfloor$. The cutoff for the unrounded statement
is sharp because $D(3)=0$.

The denominator has **16,438 digits**. The [previous bound](https://github.com/anotb/collatz-density-local/tree/11411b546e6fe269463730e0ff381ae435297b89)
had 124,870 digits in the same interval with both time limits unchanged.
The coefficient of $N$ increases by a factor of $2^{360202}$.
In the notation of the [earlier papers](https://github.com/anotb/collatz-density#results),
this takes $K$ from 5 to 4. The Collatz conjecture remains open.

## Proof

[Paper](paper/interval.pdf) · [TeX](paper/interval.tex) ·
[Statement](IntervalChallenge.lean) · [Proof](IntervalSolution.lean)

The odd values on the path from 19 are 19, 29, 11, 17, 13, 5, 1.
The path first drops below 16 at 11, then crosses back. Its last odd
value above 16 is 17.

For large $N$ we use the same idea at height $2^{14233}$. We work
backwards from integers that can serve as this last high value and
assign each a weight that decreases with its size. Some residue classes may
fail the inverse construction. To control the loss, the proof bounds
both the number of failing classes and the weight a single class
can carry. This prevents the entire supply from lying in those classes.

At each remaining value a family of inverse words leads to
trajectories that meet the deadlines. The same last high value
limits the number of times a single start can have been counted.

| Lean file | Role |
|---|---|
| [D37Statement](D37Statement.lean) | First hitting time and number of odd departures |
| [D37Both](D37Both.lean) | Equivalence with accelerated iteration on odd integers |
| [D37Meaning](D37Meaning.lean) | Count and sharp lower cutoff |
| [D37CuspCompare](D37CuspCompare.lean) | All five comparisons for the exception set |
| [D37RidgeComplete](D37RidgeComplete.lean) | Combining the counts and the time bounds |
| [D37RidgeBridge](D37RidgeBridge.lean) | The unrounded theorem and both floor bounds |
| [IntervalSolution](IntervalSolution.lean) | `CollatzInterval.fast_count` and `CollatzInterval.sharp_cutoff` |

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
The first build generates 168 power files and 216 survival files
under the relevant `.lake/build/tables` directories. Budget 14 GB
for these files alone. The five source checkouts total about 11.3 GB,
excluding Git history. Allow additional space for compiled Lean objects,
Mathlib and temporary files. The largest generator uses about 4 GB of working memory on its own.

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
