# Containers for sumsets

Lean 4 proof of the main results of Marcelo Campos, [*On the number of sets with a given doubling
constant*](https://arxiv.org/abs/1811.05793): a bound for the number of sets $J$ with
$\left\lvert J \right\rvert = s$ and $\left\lvert J + J \right\rvert \le K s$ in a finite subset of
an abelian group, and the typical structure of such sets of integers. Here $J + J$ is the set of
sums of two elements of $J$.

## Results

Throughout, $C = 2^{146} / \min(\delta, 1)^{18}$ (`GivenDoubling.C`).

**Theorem 1.1** (`GivenDoubling.card_filter_le_two_pow_mul_choose_int`). Let $Y$ be a finite set of
integers, $\delta > 0$ and $K \ge 2$. If $C K (\log \left\lvert Y \right\rvert)^3 \le s$, then

$$\left\lvert \left\lbrace J \subseteq Y : \left\lvert J \right\rvert = s, \quad
\left\lvert J + J \right\rvert \le K s \right\rbrace \right\rvert \le
2^{\delta s} \binom{\lfloor K s / 2 \rfloor}{s}.$$

**Theorem 1.2** (`GivenDoubling.card_filter_not_exists_progression_le_mul`). Let $\delta > 0$ and
$K \ge 2$, and let $\mathcal{J}$ be the family of sets $J \subseteq \lbrace 1, \dots, n \rbrace$
with $\left\lvert J \right\rvert = s$ and $\left\lvert J + J \right\rvert \le K s$. If
$C K (\log n)^3 \le s$, then

$$\left\lvert \left\lbrace J \in \mathcal{J} : J \text{ is not close to a progression}
\right\rbrace \right\rvert \le \delta \left\lvert \mathcal{J} \right\rvert,$$

where $J$ is close to a progression if there is $T \subseteq J$ with
$\left\lvert T \right\rvert \le \delta s$ such that $J \setminus T$ is contained in an arithmetic
progression with at most $(1 + \delta) K s / 2$ terms.

**Theorem 1.3** (`GivenDoubling.card_filter_le_two_pow_mul_choose`). Let $Y$ be a finite subset of
an abelian group, $\delta > 0$ and $K \ge 2$. If
$C K (\log \left\lvert Y \right\rvert)^3 \le s$, then

$$\left\lvert \left\lbrace J \subseteq Y : \left\lvert J \right\rvert = s, \quad
\left\lvert J + J \right\rvert \le K s \right\rbrace \right\rvert \le
2^{\delta s} \binom{\lfloor (K s + \beta) / 2 \rfloor}{s},$$

where $\beta$ is any natural number that bounds the size of every finite subgroup with at most
$(1 + \delta) K s$ elements.

The library theorems hold with smaller constants in place of $C$:
$2^{38} + 2 (2^9 / \theta^3)^6 + 8 / \theta^2 + 2^7 / \delta^2$ with $\theta = \min(\delta, 1) / 32$
for Theorems 1.1 and 1.3 (`GivenDoubling.Count.C`), and
$2^{120} + (2^{18} / \delta)^6 + 16 / \delta^2$ for Theorem 1.2 (`GivenDoubling.Structure.C`).

[Challenge.lean](ContainersForSumsetsPalomar/Challenge.lean) contains these three statements in
terms of Mathlib, under the library names with a prime and with `sorry` placeholders, together with
the definition of $C$.
[Solution.lean](ContainersForSumsetsPalomar/Solution.lean) proves each statement by the library
theorem. The library and the solution contain no `sorry`, and the theorems depend on no axioms other
than `propext`, `Classical.choice` and `Quot.sound`.

## Files

| Files in `ContainersForSumsets/` | Contents |
| --- | --- |
| `Hypergraph/` | The container lemma for hypergraphs, with the algorithm that proves it |
| `Sumset/` | Containers for sumsets, by iterating the container lemma |
| `DistinctSummands/` | Containers for sums of two different sets |
| `PopularSums/` | Lower bounds for popular sums and the structure of sets with few popular sums |
| `GivenDoubling/Constants.lean` | The constant $C$ of Theorems 1.1, 1.2 and 1.3 |
| `GivenDoubling/Count/`, `Count.lean` | The number of sets with a given doubling |
| `GivenDoubling/CountAsymptotic/` | Estimates for Theorems 1.1 and 1.3 |
| `GivenDoubling/CountAsymptotic.lean` | Theorems 1.1 and 1.3 |
| `GivenDoubling/AlmostInProgression.lean` | Sets that lie in a progression up to a few elements |
| `GivenDoubling/Structure/`, `Structure.lean` | The typical structure, with explicit bounds |
| `GivenDoubling/StructureAsymptotic.lean` | Theorem 1.2 |

[formalization.yaml](formalization.yaml) records the sources, the differences from them, the
scope, and the use of AI coding agents.

## Verification

`Challenge.lean` imports only Mathlib. It contains the definition `GivenDoubling.C` and the three
theorems above with a prime and with `sorry`.
`comparator.json` names these three theorems, `ContainersForSumsetsPalomar.Challenge` and
`ContainersForSumsetsPalomar.Solution` as the modules to compare, and `propext`, `Classical.choice`
and `Quot.sound` as the permitted axioms.

## Build

The Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The default build includes the library and the solution. `lake build Challenge` builds the
challenge, whose `sorry` warnings are expected.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
