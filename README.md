# Containers for sumsets

Lean 4 proof of the results of Marcelo Campos, [*On the number of sets with a given doubling
constant*](https://arxiv.org/abs/1811.05793): the bound for the number of sets $J$ with
$\left\lvert J\right\rvert = s$ and $\left\lvert J + J\right\rvert \le K s$ in a finite subset of an
abelian group (Theorems 1.1, 1.3 and 4.1), the typical structure of such sets of integers (Theorems
1.2 and 5.1), the container theorem for sumsets (Theorem 4.2), the variant of the asymmetric
container lemma of Morris, Samotij and Saxton (Theorem 2.2), and the lower bound for popular sums
(Theorem 3.1). The paper uses a theorem of Przemysław Mazur, [*A structure theorem for sets of small
popular doubling*](https://arxiv.org/abs/1506.00445), Theorem 1.1, which is also proved here.

The repository also proves the container theorem for sumsets $A + B$ of two sets, Theorem 2.2 of
Marcelo Campos, Matthew Coulson, Oriol Serra and Maximilian Wötzel,
[*The typical approximate structure of sets with bounded sumset*](https://arxiv.org/abs/2108.06253),
and the case of three parts of their container lemma (Theorem 2.1).

## Results

Throughout, $Y$ is a finite subset of an abelian group, $J$ ranges over the subsets of $Y$ with $s$
elements, and $x = K^{1/6} s^{5/6} \sqrt{\log \left\lvert Y\right\rvert}$, with $\log n$ in place of
$\log \left\lvert Y\right\rvert$ when $Y = \lbrace1, \dots, n\rbrace$.

**Theorem 4.1** (`GivenDoubling.card_filter_le_exp_mul_choose`). Let
$2 \le K < 2^{-36} s / (\log \left\lvert Y\right\rvert)^3$ and let $\beta$ bound the size of every
finite subgroup with at most $K s + 2^6 K x$ elements. Then

$$\left\lvert \lbrace J : \left\lvert J + J\right\rvert \le K s\rbrace\right\rvert \le
\exp(2^9 \lambda x) \binom{\lfloor (K s + \beta) / 2 \rfloor}{s},
\qquad \lambda = \min\lbrace K / (K - 2), \log s\rbrace.$$

The factor $\lambda$ is `GivenDoubling.lambda`, equal to $\log s$ when $K = 2$.

**Theorem 1.3** (`GivenDoubling.card_filter_le_two_pow_mul_choose`). Let $\delta > 0$, $2 \le K$
and $C K (\log \left\lvert Y\right\rvert)^3 \le s$, where

$$C = C(\delta) = 2^{38} + 2 (2^9 / \theta^3)^6 + 8 / \theta^2 + 2^7 / \delta^2,
\qquad \theta = \min(\delta, 1) / 32$$

(`GivenDoubling.Count.C`), and let $\beta$ bound the size of every finite subgroup with at most
$(1 + \delta) K s$ elements. Then

$$\left\lvert \lbrace J : \left\lvert J + J\right\rvert \le K s\rbrace\right\rvert \le
2^{\delta s} \binom{\lfloor (K s + \beta) / 2 \rfloor}{s}.$$

**Theorem 1.1** (`GivenDoubling.card_filter_le_two_pow_mul_choose_int`). If $Y$ is a finite set of
integers, $\delta > 0$, $2 \le K$ and $C(\delta) K (\log \left\lvert Y\right\rvert)^3 \le s$, then

$$\left\lvert \lbrace J : \left\lvert J + J\right\rvert \le K s\rbrace\right\rvert \le
2^{\delta s} \binom{\lfloor K s / 2 \rfloor}{s}.$$

This was conjectured by Alon, Balogh, Morris and Samotij, with $s \ge C \log n$ and
$K \le s / C$ in place of $C K (\log n)^3 \le s$.

**Theorem 5.1** (`GivenDoubling.card_filter_not_exists_progression_le_exp_mul`). Let
$Y = \lbrace1, \dots, n\rbrace$ and $2 \le K \le 2^{-120} s / (\log n)^3$. Among the $J$ with
$\left\lvert J + J\right\rvert \le K s$, the number of those for which no $T \subseteq J$ with
$\left\lvert T\right\rvert \le 2^{15} x$ leaves $J \setminus T$ inside an arithmetic progression
with at most $K s / 2 + 2^{17} K x$ terms is at most $e^{-x}$ times the number of all of them.

**Theorem 1.2** (`GivenDoubling.card_filter_not_exists_progression_le_mul`). Let
$Y = \lbrace1, \dots, n\rbrace$, $\delta > 0$, $2 \le K$ and $C K (\log n)^3 \le s$ with
$C = 2^{120} + (2^{18} / \delta)^6 + 16 / \delta^2$ (`GivenDoubling.Structure.C`). Among the $J$
with $\left\lvert J + J\right\rvert \le K s$, the number of those for which no $T \subseteq J$ with
$\left\lvert T\right\rvert \le \delta s$ leaves $J \setminus T$ inside an arithmetic progression
with at most $(1 + \delta) K s / 2$ terms is at most $\delta$ times the number of all of them.

**Theorem 4.2** (`SumsetContainers.exists_family_card_le_exp_forall_exists_subset`). Let $m$ be a
natural number and $0 < \varepsilon < 1/4$. There is a family of at most
$\exp(2^{16} \varepsilon^{-2} \sqrt{m} (\log \left\lvert Y\right\rvert)^{3/2})$ pairs $(X, S)$ with
$X \subseteq Y$, $S \subseteq Y + Y$ and $\left\lvert S\right\rvert \le m$ such that

- either $\left\lvert X\right\rvert \le m / \log \left\lvert Y\right\rvert$ or at most
  $\varepsilon^2 \left\lvert X\right\rvert^2$ pairs of elements of $X$ have their sum outside $S$;
- whenever $J \subseteq Y$ and $J + J \subseteq I$ with $\left\lvert I\right\rvert \le m$, some pair
  has $S \subseteq I$ and $J \subseteq X$.

**Theorem 2.2** (`AsymmetricContainers.exists_forall_exists_fingerprint_subset`). Let `H` be a
hypergraph (Mathlib's `Hypergraph`) on the disjoint union $V_0 \cup V_1$ of finite sets, whose edges
have at most $r_0$ vertices in $V_0$ and exactly $r_1$ vertices in $V_1$. Let $R, q > 0$ and
$1 \le b \le \min(m, \left\lvert V_1\right\rvert)$, and suppose that every nonempty
$T \subseteq V(H)$ lies in at most

$$\frac{R \thinspace b^{\left\lvert T\right\rvert - 1}}
{m^{\left\lvert T \cap V_0\right\rvert}
\left\lvert V_1\right\rvert^{\left\lvert T \cap V_1\right\rvert}}
\thinspace e(H)$$

edges, times $m / q$ if $T$ meets $V_0$. Let $\delta = 2^{-(r_0 + r_1 + 1)(r_0 + r_1)} / R$
(`AsymmetricContainers.delta`). Then there is a function $f$ such that every $I \subseteq V_0$ with
$\left\lvert I\right\rvert \le m$ and $J \subseteq V_1$, for which no edge is disjoint from $I$ and
meets $V_1$ inside $J$, has a fingerprint $S \subseteq (V_0 \setminus I) \cup J$ with
$\left\lvert S \cap V_0\right\rvert \le r_0 b$ and $\left\lvert S \cap V_1\right\rvert \le r_1 b$,
whose container $f(S) \subseteq V(H)$ satisfies $f(S) \cap V_0 \subseteq I$, $J \subseteq f(S)$, and
$\left\lvert f(S) \cap V_0\right\rvert \ge \delta q$ or
$\left\lvert f(S) \cap V_1\right\rvert \le (1 - \delta) \left\lvert V_1\right\rvert$. If $S$ meets
$V_0$ then $\left\lvert f(S) \cap V_0\right\rvert \ge \delta q$.

`AsymmetricContainers.exists_forall_exists_fingerprint_subset_of_two_consts` is the same statement
with $\left\lvert f(S) \cap V_0\right\rvert \ge \delta_0 q$ or
$\left\lvert f(S) \cap V_1\right\rvert \le (1 - \delta_1) \left\lvert V_1\right\rvert$, where
$\delta_0 = 2^{-((r_0 + r_1 - 1)(r_0 + r_1 + 2) + 1)} / R$ and
$\delta_1 = 2^{-((r_1 - 1)(r_0 + r_1 + 2) + 1)} / R$. Both are at least $\delta$.

**Theorem 3.1** (`PopularSums.mul_sub_le_sum_min_addConvolution`). Let $U$ and $V$ be finite subsets
of an abelian group and $t$ a positive integer with
$t \le \left\lvert V\right\rvert \le \left\lvert U\right\rvert$. Write $r(x)$ for the number of
pairs $(u, v) \in U \times V$ with $u + v = x$ (`U.addConvolution V x`). Let $\alpha$ be such that
$\left\lvert W\right\rvert \le \alpha$ for every finite set $W$ with
$\left\lvert W\right\rvert \le \left\lvert V\right\rvert$ that generates a finite subgroup with at
most $\left\lvert U\right\rvert + \left\lvert V\right\rvert - \left\lvert W\right\rvert$ elements.
Then

$$t (\left\lvert U\right\rvert + \left\lvert V\right\rvert - t - \alpha) \le \sum_x \min(r(x), t).$$

**Theorem 1.1 of Mazur** (`PopularSums.exists_progression_of_sum_min_addConvolution_le`). Let $S$ be
a finite set of integers, $t$ a positive integer and $\delta \ge 0$ with
$\delta \left\lvert S\right\rvert + 5 t \le \left\lvert S\right\rvert / 4$. Write $r(x)$ for the
number of pairs $(a, b) \in S \times S$ with $a + b = x$. If
$\sum_x \min(r(x), t) \le (2 + \delta) \left\lvert S\right\rvert t$, then all but at most $5 t / 2$
elements of $S$ lie in an arithmetic progression with at most
$(1 + 2 \delta) \left\lvert S\right\rvert + 6 t$ terms. Campos cites it as Theorem 3.3.

**Containers for sumsets with distinct summands**
(`DistinctSummands.exists_family_card_le_exp_forall_exists_subset`, Theorem 2.2 of Campos, Coulson,
Serra and Wötzel). Let $Y_1$ and $Y_2$ be finite subsets of an abelian group,
$n = \left\lvert Y_1\right\rvert + \left\lvert Y_2\right\rvert$, $m \ge 1$ and
$0 < \varepsilon < 1/4$. There is a family of at most
$\exp(2^{24} \varepsilon^{-2} \sqrt{m} (\log n)^{3/2})$ triples $(X_1, X_2, S)$ with
$X_1 \subseteq Y_1$, $X_2 \subseteq Y_2$, $S \subseteq Y_1 + Y_2$ and
$\left\lvert S\right\rvert \le m$ such that

- either $\left\lvert X_1\right\rvert \le m / \log n$ and
  $\left\lvert X_2\right\rvert \le m / \log n$, or at most
  $\varepsilon^2 \left\lvert X_1\right\rvert \left\lvert X_2\right\rvert$ pairs in $X_1 \times X_2$
  have their sum outside $S$;
- whenever $A \subseteq Y_1$ and $B \subseteq Y_2$ have $m \le \left\lvert A\right\rvert^2 \log n$
  and $m \le \left\lvert B\right\rvert^2 \log n$, and $A + B \subseteq I$ with
  $\left\lvert I\right\rvert \le m$, some triple has $S \subseteq I$, $A \subseteq X_1$ and
  $B \subseteq X_2$.

**The container lemma for hypergraphs with two uniform parts**
(`AsymmetricContainers.exists_family_forall_exists_subset_of_two_parts`, the case of three parts of
Theorem 2.1 of Campos, Coulson, Serra and Wötzel). Let `H` be a hypergraph on the disjoint union
$V_0 \cup V_1 \cup V_2$ of finite sets, whose edges have at most $r_0$ vertices in $V_0$ and exactly
one vertex in each of $V_1$ and $V_2$, with the degree condition of Theorem 2.2 normalised by
$\left\lvert V_1\right\rvert^{\left\lvert T \cap V_1\right\rvert} \left\lvert V_2\right\rvert^{\left\lvert T \cap V_2\right\rvert}$,
and let $1 \le b \le \min(m, \left\lvert V_1\right\rvert \left\lvert V_2\right\rvert)$ and
$\delta = 2^{-(r_0 + 3)(r_0 + 2)} / (4R)$. Then there is a family of at most
$(\left\lvert V_0\right\rvert + 1)^{r_0 b} (2 \left\lvert V_1\right\rvert \left\lvert V_2\right\rvert + 1)^{2b}$
containers $C \subseteq V(H)$, each with $\left\lvert C \cap V_0\right\rvert \ge \delta q$,
$\left\lvert C \cap V_1\right\rvert \le (1 - \delta) \left\lvert V_1\right\rvert$ or
$\left\lvert C \cap V_2\right\rvert \le (1 - \delta) \left\lvert V_2\right\rvert$, such that every
$I \subseteq V_0$ with $\left\lvert I\right\rvert \le m$, $J_1 \subseteq V_1$ and
$J_2 \subseteq V_2$, for which no edge is disjoint from $I$ and meets $V_1$ inside $J_1$ and $V_2$
inside $J_2$, has a container with $C \cap V_0 \subseteq I$, $J_1 \subseteq C$ and
$J_2 \subseteq C$.

[Challenge.lean](ContainersForSumsetsPalomar/Challenge.lean) contains these twelve statements in terms of Mathlib, under the
library names with a prime and with `sorry` placeholders, together with the definitions of
`GivenDoubling.lambda`, `GivenDoubling.Count.C`, `GivenDoubling.Structure.C` and
`AsymmetricContainers.delta`. [Solution.lean](ContainersForSumsetsPalomar/Solution.lean) proves each statement by the
library theorem. The library and the solution contain no `sorry`, and the theorems depend on no
axioms other than `propext`, `Classical.choice` and `Quot.sound`.

The library also contains these forms of the results:

| Declaration | Statement |
| --- | --- |
| `GivenDoubling.card_le_exp_log_mul_choose`, `GivenDoubling.card_le_exp_div_mul_choose` | Theorem 4.1 with $\log s$ and with $K / (K - 2)$ in place of $\lambda$ |
| `GivenDoubling.card_not_almostInProgression_le`, `GivenDoubling.card_not_almostInProgression_le_mul` | Theorems 5.1 and 1.2 for the predicate `GivenDoubling.AlmostInProgression` |
| `AsymmetricContainers.exists_container_of_fingerprint`, `AsymmetricContainers.exists_container_of_fingerprint'` | Theorem 2.2 for a finset of edges $(e_0, e_1)$ with $e_0 \subseteq V_0$ and $e_1 \subseteq V_1$, for any two types of vertices |
| `AsymmetricContainers.exists_containers_of_two_parts` | The container lemma with two uniform parts for a finset of edges $(e_0, a, b)$ |
| `PopularSums.card_le_of_card_filter_add_notMem_le` | Corollary 3.2 of Campos: if $\varepsilon \le 1/4$, $\varepsilon \left\lvert B\right\rvert \ge 1$ and at most $\varepsilon^2 \left\lvert B\right\rvert^2$ pairs of elements of $B$ have their sum outside $A$, then $\left\lvert B\right\rvert \le (1/2 + \varepsilon)(\left\lvert A\right\rvert + \beta)$ |
| `PopularSums.exists_addSubgroup_card_filter_add_le` | Proposition 3.1 of Mazur |
| `PopularSums.exists_image_intCast_sum_min_le` | Proposition 2.1 of Mazur |

## Files

| Files in `ContainersForSumsets/` | Contents |
| --- | --- |
| `Constants.lean` | $\lambda$, the constants $C(\delta)$ and the constant $\delta$ of the asymmetric container lemma |
| `Hypergraph/Round.lean`, `RoundInvariant.lean`, `RoundBasic.lean` | One round of the algorithm: degrees, heavy pairs, selected and rejected vertices, the link |
| `Hypergraph/RoundDegree.lean`, `RoundAccounting.lean`, `RoundCount.lean` | The degrees of the link and the count of the edges removed in a round (Lemmas A.3 and A.4) |
| `Hypergraph/Levels.lean`, `LevelBounds.lean` | The parameters, the degree bounds and the constants $\delta_0$, $\delta_1$ |
| `Hypergraph/Construction.lean`, `LevelInvariant.lean`, `Progress.lean`, `Fingerprint.lean` | The rounds, the fingerprint and the container, and the facts that the algorithm stops with many rejected vertices and that the fingerprint determines the container |
| `Hypergraph/Containers.lean` | The asymmetric container lemma for a finset of edges |
| `Hypergraph/BlowUp.lean`, `TwoParts.lean` | The blow-up of a hypergraph with two uniform parts and the container lemma for it |
| `Hypergraph/EdgeParts.lean` | The edges of a Mathlib hypergraph on disjoint parts as tuples of their parts |
| `Hypergraph/HypergraphContainers.lean` | Theorem 2.2 and the container lemma with two uniform parts for Mathlib hypergraphs |
| `Sumset/Hypergraph.lean`, `CardBounded.lean`, `Step.lean`, `Numerics.lean` | The hypergraph of sums, one step of the iteration and the estimates for the size of the family |
| `Sumset/SmallCase.lean`, `Iteration.lean`, `Containers.lean` | Theorem 4.2 for small $m$, for large $m$, and in general |
| `DistinctSummands/` | The same steps for the container theorem for $A + B$ |
| `PopularSums/Convolution.lean`, `LowerBound/`, `LowerBound.lean` | Identities for representation counts and Theorem 3.1 |
| `PopularSums/MissingSums/`, `MissingSums.lean` | Corollary 3.2 |
| `PopularSums/NearSubgroup/`, `NearSubgroup.lean` | Lemma 3.2 and Proposition 3.1 of Mazur |
| `PopularSums/NearProgression/`, `NearProgression.lean` | Proposition 2.1 and Theorem 1.1 of Mazur |
| `GivenDoubling/Count/`, `Count.lean` | Ratios of binomial coefficients, the containers of the sets with given doubling, Theorem 4.1 |
| `GivenDoubling/CountAsymptotic/`, `CountAsymptotic.lean` | Theorems 1.1 and 1.3 |
| `GivenDoubling/AlmostInProgression.lean` | Sets that lie in a progression up to a few elements |
| `GivenDoubling/Structure/`, `Structure.lean` | Theorem 5.1 |
| `GivenDoubling/StructureAsymptotic.lean` | Theorem 1.2 |

[formalization.yaml](formalization.yaml) records the sources, the differences from them, the
scope, and the use of AI coding agents.

## Verification

`Challenge.lean` imports only Mathlib. It states the definitions `GivenDoubling.lambda`,
`GivenDoubling.Count.C`, `GivenDoubling.Structure.C` and `AsymmetricContainers.delta`, in the same
order as `ContainersForSumsets/Constants.lean`, and the twelve theorems above with a prime and
with `sorry`. `comparator.json` names these twelve theorems,
`ContainersForSumsetsPalomar.Challenge` and `ContainersForSumsetsPalomar.Solution` as the modules
to compare, and `propext`, `Classical.choice` and `Quot.sound` as the permitted axioms. The two
modules sit in `ContainersForSumsetsPalomar/` rather than at the root, so that they do not clash
with the `Challenge` and `Solution` modules of other projects.

## Build

The Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The default build includes the library, challenge, and solution. The `sorry` warnings from
`Challenge.lean` are expected.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
