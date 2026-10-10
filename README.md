# Containers for sumsets

Lean 4 proof of the container theorem for sumsets of Marcelo Campos,
[*On the number of sets with a given doubling constant*](https://arxiv.org/abs/1811.05793),
Theorem 4.2. The proof uses a variant of the asymmetric container lemma of Morris, Samotij and
Saxton, Theorem 2.2 of the same paper, which is also formalized.

## Results

**Containers for sumsets**
(`SumsetContainers.exists_family_card_le_exp_forall_exists_subset`). Let `Y` be a finite subset
of an abelian group, `m` a natural number and `0 < ε < 1 / 4`. There is a family of at most
`exp (2 ^ 16 * ε⁻² * √m * (log |Y|) ^ (3 / 2))` pairs `(X, S)` with `X ⊆ Y` and `S ⊆ Y + Y` such
that

- whenever `J ⊆ Y` and `J + J ⊆ I` with `|I| ≤ m`, some pair has `S ⊆ I` and `J ⊆ X`;
- every pair has `|S| ≤ m`, and either `|X| ≤ m / log |Y|` or at most `ε ^ 2 * |X| ^ 2` pairs
  of elements of `X` have their sum outside `S`.

**The asymmetric container lemma**
(`AsymmetricContainers.exists_forall_exists_fingerprint_subset`). Let `H` be a nonempty set of
edges, which are pairs `e` with `e.1 ⊆ V₀`, `e.2 ⊆ V₁`, `|e.1| ≤ r₀` and `|e.2| = r₁`. A pair
`(I, J)` is independent if no edge `e` has `e.1` disjoint from `I` and `e.2 ⊆ J`. Let `R > 0`,
`q > 0` and `1 ≤ b ≤ min m |V₁|`, and suppose that for all `T₀` and `T₁`, not both empty, the
number of edges `e` with `T₀ ⊆ e.1` and `T₁ ⊆ e.2` is at most

`R * b ^ (|T₀| + |T₁| - 1) / (m ^ |T₀| * |V₁| ^ |T₁|) * |H|`,

times `m / q` if `T₀` is nonempty. Let `δ = 2 ^ (-(r₀ + r₁ + 1) * (r₀ + r₁)) / R`. Then there is
a function `f` such that every independent pair `(I, J)` with `|I| ≤ m` and `J ⊆ V₁` has a
fingerprint `S` with `S.1 ⊆ V₀ \ I`, `S.2 ⊆ J`, `|S.1| ≤ r₀ * b` and `|S.2| ≤ r₁ * b`, whose
container `(A, B) = f S` satisfies `A ⊆ I`, `J ⊆ B ⊆ V₁`, and `|A| ≥ δ * q` or
`|B| ≤ (1 - δ) * |V₁|`. If `S.1` is nonempty then `|A| ≥ δ * q`.

`AsymmetricContainers.exists_forall_exists_fingerprint_subset_of_two_consts` is the same
statement with `|A| ≥ δ₀ * q` or `|B| ≤ (1 - δ₁) * |V₁|`, where

- `δ₀ = 2 ^ (-((r₀ + r₁ - 1) * (r₀ + r₁ + 2) + 1)) / R` (`growConst`),
- `δ₁ = 2 ^ (-((r₁ - 1) * (r₀ + r₁ + 2) + 1)) / R` (`shrinkConst`).

Both are at least `δ`.

[Solution.lean](Solution.lean) proves the three statements. [Challenge.lean](Challenge.lean)
contains the same statements in terms of Mathlib, with `sorry` placeholders. The library and the
solution contain no `sorry`, and the theorems depend on no axioms other than `propext`,
`Classical.choice` and `Quot.sound`.

## Proof and files

**The container lemma.** A hypergraph is a multiset of edges. The algorithm runs at most
`r₀ + r₁` rounds; the first `r₁` remove a vertex of `V₁` from every edge they keep and the others
a vertex of `V₀`. A round takes a vertex `v` of maximum degree in the hypergraph of available
edges. For an independent pair `(I, J)`, the vertex is selected if it lies in `J` (in `V₀ \ I`
for the later rounds) and rejected otherwise. When `v` is selected, the available edges through
`v`, with `v` removed, are added to the link; `(I, J)` is independent in the link. In both cases
the edges through `v` stop being available, and so do the edges containing a pair whose degree
in the link reached half its bound. The round stops after `b` selections or when no edge is
available, and the link is the hypergraph of the next round.

Each selected vertex had maximum degree, so after `b` selections the degrees of the remaining
available hypergraph are at most a `b`-th of the size of the link. Counting the edges that
stopped being available shows that the link has many edges unless many vertices were rejected.
The link of the last round would consist of empty edges, which no pair is independent of, so at
some round the link has few edges. If that round removes vertices of `V₁`, the rejected vertices
are at least `δ₁ * |V₁|` vertices of `V₁` outside `J`; otherwise they are at least `δ₀ * q`
vertices of `I`. The fingerprint is the set of selected vertices, and running the algorithm with
the fingerprint in place of `(I, J)` gives the same rounds, so the container depends only on the
fingerprint.

**Containers for sumsets.** For `A ⊆ Y + Y` and `B ⊆ Y`, the hypergraph has `V₀ = (Y + Y) \ A`,
`V₁ = B`, and an edge `({a + b}, {a, b})` for distinct `a, b ∈ B` with `a + b ∉ A`. If `J ⊆ B`,
`A ⊆ I` and `J + J ⊆ I`, then `(I \ A, J)` is independent. If more than `ε ^ 2 * |B| ^ 2` pairs
of elements of `B` have their sum outside `A` and `|B| > m / log |Y|`, the container lemma with
`r₀ = 1`, `r₁ = 2`, `R = 4 / ε ^ 2`, `q = m / log |Y|` and `b = ⌈√q⌉` gives at most
`|Y| ^ (7 * b)` pairs `(B', A')` with `A ⊆ A'` and `B' ⊆ B`, where `A'` has `2 ^ (-13) * ε ^ 2 * q`
more elements than `A` or `B'` has at most `(1 - 2 ^ (-8) * ε ^ 2) * |B|` elements. Starting from
`(Y, ∅)` and repeating this, every pair reached after `(2 ^ 13 + 2 ^ 8) * ε⁻² * log |Y| + 1`
steps has `|A| > m`, or `|B| ≤ m / log |Y|`, or few pairs with sum outside `A`. The pairs with
`|A| ≤ m` form the family. This argument is used when `m > 2 ^ 20 * ε⁻² * log |Y|`; for smaller
`m` the pairs `(J, J + J)` with `|J + J| ≤ m` form the family.

| Files in `ContainersForSumsets/` | Contents |
| --- | --- |
| `Hypergraph/Round.lean` | Degrees, heavy pairs, one round of the algorithm |
| `Hypergraph/RoundInvariant.lean` | Induction along the steps of a round |
| `Hypergraph/RoundBasic.lean` | The selected and rejected vertices, the edges of the link, dependence on the selected vertices only |
| `Hypergraph/RoundDegree.lean` | The degrees of the link (Lemma A.3) |
| `Hypergraph/RoundAccounting.lean` | Where each edge of the hypergraph goes during a round |
| `Hypergraph/RoundCount.lean` | The count of the edges removed in a round (Lemma A.4) |
| `Hypergraph/Levels.lean` | The parameters, the degree bounds and the constants `δ₀`, `δ₁` |
| `Hypergraph/LevelBounds.lean` | Identities and inequalities between the degree bounds |
| `Hypergraph/Construction.lean` | The rounds, the fingerprint and the container |
| `Hypergraph/LevelInvariant.lean` | Edge sizes, independence and degrees of the hypergraph before each round |
| `Hypergraph/Progress.lean` | The algorithm stops, and rejects many vertices when it does |
| `Hypergraph/Fingerprint.lean` | The fingerprint determines the container |
| `Hypergraph/Containers.lean` | The asymmetric container lemma |
| `Sumset/Hypergraph.lean` | The hypergraph of sums: edges, independence, degrees |
| `Sumset/CardBounded.lean` | The number of subsets of bounded size |
| `Sumset/Step.lean` | One step of the iteration for sumsets |
| `Sumset/Numerics.lean` | The estimates for the size of the family |
| `Sumset/SmallCase.lean` | Theorem 4.2 for `m ≤ 2 ^ 20 * ε⁻² * log \|Y\|` |
| `Sumset/Iteration.lean` | Theorem 4.2 for larger `m` |
| `Sumset/Containers.lean` | Theorem 4.2 |

The paper states the container lemma for hypergraphs whose edges have at most `r₁` vertices in
`V₁`. Its proof needs every edge to have a vertex in `V₁` while such vertices are being removed,
so the formalization assumes exactly `r₁`; for sumsets this is why the edges `({2a}, {a})` are
left out. The proof also gives a larger constant for the alternative on `B` than for the one on
`A`, and Theorem 4.2 uses this to absorb the rounding of `b` into the constant `2 ^ 16`.
[formalization.yaml](formalization.yaml) records these and the other differences from the
paper, the scope, and the use of an AI coding agent.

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
