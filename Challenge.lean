/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib

/-!
# The number of sets with a given doubling

The results of Campos, *On the number of sets with a given doubling constant*, arXiv:1811.05793:
the number of sets $J$ with $|J| = s$ and $|J + J| \le K s$ in a finite subset of an abelian
group, the typical structure of such sets of integers, the container theorem for sumsets, the
asymmetric container lemma and the lower bound for popular sums. Also the structure theorem of
Mazur, *A structure theorem for sets of small popular doubling*, arXiv:1506.00445, which the paper
uses, and the container theorem for sumsets $A + B$ and the container lemma for hypergraphs with
two uniform parts of Campos, Coulson, Serra and Wötzel, *The typical approximate structure of
sets with bounded sumset*, arXiv:2108.06253.

The proofs are in `Solution.lean`.
-/

@[expose] public section

open Finset Real
open scoped Pointwise Hypergraph

/-- The factor $\lambda = \min\{K / (K - 2), \log s\}$ of Theorem 4.1. For $K \le 2$ it is
$\log s$, which is the value of the minimum at $K = 2$, where $K / (K - 2)$ is infinite. -/
noncomputable def GivenDoubling.lambda (K : ℝ) (s : ℕ) : ℝ :=
  if 2 < K then min (K / (K - 2)) (log s) else log s

/-- The constant $C(\delta)$ of Theorems 1.1 and 1.3,
$C = 2^{38} + 2 (2^9 / \theta^3)^6 + 8 / \theta^2 + 2^7 / \delta^2$ with
$\theta = \min(\delta, 1) / 32$. -/
noncomputable def GivenDoubling.Count.C (δ : ℝ) : ℝ :=
  2 ^ 38 + 2 * (2 ^ 9 / (min δ 1 / 32) ^ 3) ^ 6 + 8 / (min δ 1 / 32) ^ 2 + 2 ^ 7 / δ ^ 2

/-- The constant $C(\delta) = 2^{120} + (2^{18} / \delta)^6 + 16 / \delta^2$ of Theorem 1.2. -/
noncomputable def GivenDoubling.Structure.C (δ : ℝ) : ℝ :=
  2 ^ 120 + (2 ^ 18 / δ) ^ 6 + 16 / δ ^ 2

/-- The constant $\delta = 2^{-(r_0 + r_1 + 1)(r_0 + r_1)} / R$ of the asymmetric container
lemma. -/
noncomputable def AsymmetricContainers.delta (r₀ r₁ : ℕ) (R : ℝ) : ℝ :=
  2⁻¹ ^ ((r₀ + r₁ + 1) * (r₀ + r₁)) / R

namespace GivenDoubling

/-- **Theorem 4.1**. Let $Y$ be a finite subset of an abelian group and
$2 \le K < 2^{-36} s / (\log |Y|)^3$, and let $\beta$ bound the size of every finite subgroup
with at most $K s + 2^6 K^{7/6} s^{5/6} \sqrt{\log |Y|}$ elements. Then the number of sets
$J \subseteq Y$ with $|J| = s$ and $|J + J| \le K s$ is at most
$\exp(2^9 \lambda K^{1/6} s^{5/6} \sqrt{\log |Y|}) \binom{\lfloor (K s + \beta) / 2 \rfloor}{s}$,
where $\lambda = \min\{K / (K - 2), \log s\}$. -/
theorem card_filter_le_exp_mul_choose' {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Y : Finset G) {s β : ℕ} {K : ℝ} (hK : 2 ≤ K) (hs : 2 ^ 36 * K * log #Y ^ 3 < s)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite →
      (Nat.card H : ℝ) ≤ K * s + 2 ^ 6 * (K ^ (7 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log #Y)) →
      Nat.card H ≤ β) :
    (#{J ∈ Y.powersetCard s | (#(J + J) : ℝ) ≤ K * s} : ℝ) ≤
      exp (2 ^ 9 * lambda K s * (K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log #Y))) *
        (⌊(K * s + β) / 2⌋₊.choose s : ℝ) := by
  sorry

/-- **Theorem 1.3**. Let $Y$ be a finite subset of an abelian group, $\delta > 0$, $2 \le K$ and
$C K (\log |Y|)^3 \le s$ with $C = C(\delta)$ (`Count.C`), and let $\beta$ bound the size of every
finite subgroup with at most $(1 + \delta) K s$ elements. Then the number of sets $J \subseteq Y$
with $|J| = s$ and $|J + J| \le K s$ is at most
$2^{\delta s} \binom{\lfloor (K s + \beta) / 2 \rfloor}{s}$. -/
theorem card_filter_le_two_pow_mul_choose' {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Y : Finset G) {s β : ℕ} {δ K : ℝ} (hδ : 0 < δ) (hK : 2 ≤ K)
    (hs : Count.C δ * K * log #Y ^ 3 ≤ s)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite →
      (Nat.card H : ℝ) ≤ (1 + δ) * (K * s) → Nat.card H ≤ β) :
    (#{J ∈ Y.powersetCard s | (#(J + J) : ℝ) ≤ K * s} : ℝ) ≤
      2 ^ (δ * s) * (⌊(K * s + β) / 2⌋₊.choose s : ℝ) := by
  sorry

/-- **Theorem 1.1**. Let $Y$ be a finite set of integers, $\delta > 0$, $2 \le K$ and
$C K (\log |Y|)^3 \le s$ with $C = C(\delta)$ (`Count.C`). Then the number of sets
$J \subseteq Y$ with $|J| = s$ and $|J + J| \le K s$ is at most
$2^{\delta s} \binom{\lfloor K s / 2 \rfloor}{s}$. -/
theorem card_filter_le_two_pow_mul_choose_int' (Y : Finset ℤ) {s : ℕ} {δ K : ℝ} (hδ : 0 < δ)
    (hK : 2 ≤ K) (hs : Count.C δ * K * log #Y ^ 3 ≤ s) :
    (#{J ∈ Y.powersetCard s | (#(J + J) : ℝ) ≤ K * s} : ℝ) ≤
      2 ^ (δ * s) * (⌊K * s / 2⌋₊.choose s : ℝ) := by
  sorry

open Classical in
/-- **Theorem 5.1**. Let $2 \le K \le 2^{-120} s / (\log n)^3$ and
$x = K^{1/6} s^{5/6} \sqrt{\log n}$. Among the sets $J \subseteq \{1, \dots, n\}$ with $|J| = s$
and $|J + J| \le K s$, the number of those for which no $T \subseteq J$ with $|T| \le 2^{15} x$
leaves $J \setminus T$ inside an arithmetic progression with at most $K s / 2 + 2^{17} K x$ terms
is at most $e^{-x}$ times the number of all of them. -/
theorem card_filter_not_exists_progression_le_exp_mul' {n s : ℕ} {K : ℝ} (hK : 2 ≤ K)
    (hs : 2 ^ 120 * K * log n ^ 3 ≤ s) :
    (#{J ∈ (Icc (1 : ℤ) n).powersetCard s | (#(J + J) : ℝ) ≤ K * s ∧
        ¬∃ T ⊆ J, (#T : ℝ) ≤ 2 ^ 15 * (K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log n)) ∧
          ∃ (a d : ℤ) (L : ℕ),
            (L : ℝ) ≤ K * s / 2 + 2 ^ 17 * (K ^ (7 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log n)) ∧
            J \ T ⊆ (range L).image fun i : ℕ ↦ a + i * d} : ℝ) ≤
      exp (-(K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log n))) *
        #{J ∈ (Icc (1 : ℤ) n).powersetCard s | (#(J + J) : ℝ) ≤ K * s} := by
  sorry

open Classical in
/-- **Theorem 1.2**. Let $\delta > 0$, $2 \le K$ and $C K (\log n)^3 \le s$ with
$C = C(\delta)$ (`Structure.C`). Among the sets $J \subseteq \{1, \dots, n\}$ with $|J| = s$ and
$|J + J| \le K s$, the number of those for which no $T \subseteq J$ with $|T| \le \delta s$
leaves $J \setminus T$ inside an arithmetic progression with at most $(1 + \delta) K s / 2$ terms
is at most $\delta$ times the number of all of them. -/
theorem card_filter_not_exists_progression_le_mul' {n s : ℕ} {δ K : ℝ} (hδ : 0 < δ)
    (hK : 2 ≤ K) (hs : Structure.C δ * K * log n ^ 3 ≤ s) :
    (#{J ∈ (Icc (1 : ℤ) n).powersetCard s | (#(J + J) : ℝ) ≤ K * s ∧
        ¬∃ T ⊆ J, (#T : ℝ) ≤ δ * s ∧
          ∃ (a d : ℤ) (L : ℕ), (L : ℝ) ≤ (1 + δ) * (K * s / 2) ∧
            J \ T ⊆ (range L).image fun i : ℕ ↦ a + i * d} : ℝ) ≤
      δ * #{J ∈ (Icc (1 : ℤ) n).powersetCard s | (#(J + J) : ℝ) ≤ K * s} := by
  sorry

end GivenDoubling

namespace SumsetContainers

/-- **Theorem 4.2**, the container theorem for sumsets. Let $Y$ be a finite subset of an abelian
group, $m$ a natural number and $0 < \varepsilon < 1/4$. There is a family of at most
$\exp(2^{16} \varepsilon^{-2} \sqrt{m} (\log |Y|)^{3/2})$ pairs $(X, S)$ with $X \subseteq Y$,
$S \subseteq Y + Y$ and $|S| \le m$, such that either $|X| \le m / \log |Y|$ or at most
$\varepsilon^2 |X|^2$ pairs of elements of $X$ have their sum outside $S$, and such that
whenever $J \subseteq Y$ and $J + J \subseteq I$ with $|I| \le m$, some pair has
$S \subseteq I$ and $J \subseteq X$. -/
theorem exists_family_card_le_exp_forall_exists_subset' {G : Type*} [AddCommGroup G]
    [DecidableEq G] (m : ℕ) (Y : Finset G) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) :
    ∃ 𝒜 : Finset (Finset G × Finset G),
      (#𝒜 : ℝ) ≤ exp (2 ^ 16 / ε ^ 2 * √m * log #Y ^ (3 / 2 : ℝ)) ∧
      (∀ X S, (X, S) ∈ 𝒜 → X ⊆ Y ∧ S ⊆ Y + Y ∧ #S ≤ m ∧
        (#X * log #Y ≤ m ∨
          (#((X ×ˢ X).filter fun (a, b) ↦ a + b ∉ S) : ℝ) ≤ ε ^ 2 * #X ^ 2)) ∧
      ∀ J ⊆ Y, ∀ I : Finset G, J + J ⊆ I → #I ≤ m → ∃ X S, (X, S) ∈ 𝒜 ∧ S ⊆ I ∧ J ⊆ X := by
  sorry

end SumsetContainers

namespace DistinctSummands

/-- **Containers for sumsets with distinct summands**, Theorem 2.2 of Campos, Coulson, Serra and
Wötzel. Let $Y_1$ and $Y_2$ be finite subsets of an abelian group, $n = |Y_1| + |Y_2|$,
$m \ge 1$ and $0 < \varepsilon < 1/4$. There is a family of at most
$\exp(2^{24} \varepsilon^{-2} \sqrt{m} (\log n)^{3/2})$ triples $(X_1, X_2, S)$ with
$X_1 \subseteq Y_1$, $X_2 \subseteq Y_2$, $S \subseteq Y_1 + Y_2$ and $|S| \le m$, such that
either $|X_1| \le m / \log n$ and $|X_2| \le m / \log n$, or at most
$\varepsilon^2 |X_1| |X_2|$ pairs in $X_1 \times X_2$ have their sum outside $S$, and such that
whenever $A \subseteq Y_1$ and $B \subseteq Y_2$ have $m \le |A|^2 \log n$ and
$m \le |B|^2 \log n$, and $A + B \subseteq I$ with $|I| \le m$, some triple has
$S \subseteq I$, $A \subseteq X_1$ and $B \subseteq X_2$. -/
theorem exists_family_card_le_exp_forall_exists_subset' {G : Type*} [AddCommGroup G]
    [DecidableEq G] {m : ℕ} (hm : m ≠ 0) (Y₁ Y₂ : Finset G) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε < 1 / 4) :
    ∃ 𝒜 : Finset (Finset G × Finset G × Finset G),
      (#𝒜 : ℝ) ≤ exp (2 ^ 24 / ε ^ 2 * √m * log (#Y₁ + #Y₂ : ℕ) ^ (3 / 2 : ℝ)) ∧
      (∀ X₁ X₂ S, (X₁, X₂, S) ∈ 𝒜 → X₁ ⊆ Y₁ ∧ X₂ ⊆ Y₂ ∧ S ⊆ Y₁ + Y₂ ∧ #S ≤ m ∧
        ((#X₁ * log (#Y₁ + #Y₂ : ℕ) ≤ m ∧ #X₂ * log (#Y₁ + #Y₂ : ℕ) ≤ m) ∨
          (#((X₁ ×ˢ X₂).filter fun (a, b) ↦ a + b ∉ S) : ℝ) ≤ ε ^ 2 * (#X₁ * #X₂))) ∧
      ∀ A ⊆ Y₁, ∀ B ⊆ Y₂, (m : ℝ) ≤ #A ^ 2 * log (#Y₁ + #Y₂ : ℕ) →
        (m : ℝ) ≤ #B ^ 2 * log (#Y₁ + #Y₂ : ℕ) → ∀ I : Finset G, A + B ⊆ I → #I ≤ m →
        ∃ X₁ X₂ S, (X₁, X₂, S) ∈ 𝒜 ∧ S ⊆ I ∧ A ⊆ X₁ ∧ B ⊆ X₂ := by
  sorry

end DistinctSummands

namespace AsymmetricContainers

variable {α : Type*}

open scoped Classical in
/-- **Theorem 2.2**, the asymmetric container lemma. Let `H` be a hypergraph on the disjoint
union $V_0 \cup V_1$ of finite sets whose edges have at most $r_0$ vertices in $V_0$ and exactly
$r_1$ vertices in $V_1$. Let $R, q > 0$ and $1 \le b \le \min(m, |V_1|)$, and suppose that every
nonempty $T \subseteq V(H)$ lies in at most
$R b^{|T| - 1} / (m^{|T \cap V_0|} |V_1|^{|T \cap V_1|}) \, e(H)$ edges, times $m / q$ if $T$
meets $V_0$. Then there is a function $f$ such that every $I \subseteq V_0$ with $|I| \le m$ and
$J \subseteq V_1$ for which no edge is disjoint from $I$ and meets $V_1$ inside $J$ has a
fingerprint $S \subseteq (V_0 \setminus I) \cup J$ with $|S \cap V_0| \le r_0 b$ and
$|S \cap V_1| \le r_1 b$, whose container $f(S) \subseteq V(H)$ satisfies
$f(S) \cap V_0 \subseteq I$, $J \subseteq f(S)$, and $|f(S) \cap V_0| \ge \delta q$ or
$|f(S) \cap V_1| \le (1 - \delta) |V_1|$, the first if $S$ meets $V_0$. -/
theorem exists_forall_exists_fingerprint_subset' {H : Hypergraph α} {V₀ V₁ : Set α}
    {r₀ r₁ b m : ℕ} {R q : ℝ} (hV : V(H) = V₀ ∪ V₁) (hV₀₁ : Disjoint V₀ V₁)
    (hfin : V(H).Finite) (hH : E(H).Nonempty)
    (hr : ∀ e ∈ E(H), (e ∩ V₀).ncard ≤ r₀ ∧ (e ∩ V₁).ncard = r₁) (hR : 0 < R) (hq : 0 < q)
    (hb : 0 < b) (hbm : b ≤ m) (hbV : b ≤ V₁.ncard)
    (hdeg : ∀ T ⊆ V(H), T.Nonempty →
      ({e ∈ E(H) | T ⊆ e}.ncard : ℝ) ≤
        R * b ^ (T.ncard - 1) / (m ^ (T ∩ V₀).ncard * V₁.ncard ^ (T ∩ V₁).ncard) *
          E(H).ncard * if (T ∩ V₀).Nonempty then m / q else 1) :
    ∃ f : Set α → Set α, ∀ I ⊆ V₀, ∀ J ⊆ V₁, I.ncard ≤ m →
      (∀ e ∈ E(H), ¬(Disjoint e I ∧ e ∩ V₁ ⊆ J)) →
      ∃ S ⊆ V₀ \ I ∪ J, (S ∩ V₀).ncard ≤ r₀ * b ∧ (S ∩ V₁).ncard ≤ r₁ * b ∧
        f S ∩ V₀ ⊆ I ∧ J ⊆ f S ∧ f S ⊆ V(H) ∧
        (delta r₀ r₁ R * q ≤ (f S ∩ V₀).ncard ∨
          ((f S ∩ V₁).ncard : ℝ) ≤ (1 - delta r₀ r₁ R) * V₁.ncard) ∧
        ((S ∩ V₀).Nonempty → delta r₀ r₁ R * q ≤ (f S ∩ V₀).ncard) := by
  sorry

open scoped Classical in
/-- The asymmetric container lemma with the constant
$\delta_0 = 2^{-((r_0 + r_1 - 1)(r_0 + r_1 + 2) + 1)} / R$ for the alternative on $V_0$ and
$\delta_1 = 2^{-((r_1 - 1)(r_0 + r_1 + 2) + 1)} / R$ for the alternative on $V_1$, both at least
the constant $\delta$ of Theorem 2.2. -/
theorem exists_forall_exists_fingerprint_subset_of_two_consts' {H : Hypergraph α}
    {V₀ V₁ : Set α} {r₀ r₁ b m : ℕ} {R q : ℝ} (hV : V(H) = V₀ ∪ V₁) (hV₀₁ : Disjoint V₀ V₁)
    (hfin : V(H).Finite) (hH : E(H).Nonempty)
    (hr : ∀ e ∈ E(H), (e ∩ V₀).ncard ≤ r₀ ∧ (e ∩ V₁).ncard = r₁) (hR : 0 < R) (hq : 0 < q)
    (hb : 0 < b) (hbm : b ≤ m) (hbV : b ≤ V₁.ncard)
    (hdeg : ∀ T ⊆ V(H), T.Nonempty →
      ({e ∈ E(H) | T ⊆ e}.ncard : ℝ) ≤
        R * b ^ (T.ncard - 1) / (m ^ (T ∩ V₀).ncard * V₁.ncard ^ (T ∩ V₁).ncard) *
          E(H).ncard * if (T ∩ V₀).Nonempty then m / q else 1) :
    ∃ f : Set α → Set α, ∀ I ⊆ V₀, ∀ J ⊆ V₁, I.ncard ≤ m →
      (∀ e ∈ E(H), ¬(Disjoint e I ∧ e ∩ V₁ ⊆ J)) →
      ∃ S ⊆ V₀ \ I ∪ J, (S ∩ V₀).ncard ≤ r₀ * b ∧ (S ∩ V₁).ncard ≤ r₁ * b ∧
        f S ∩ V₀ ⊆ I ∧ J ⊆ f S ∧ f S ⊆ V(H) ∧
        (2⁻¹ ^ ((r₀ + r₁ - 1) * (r₀ + r₁ + 2) + 1) / R * q ≤ (f S ∩ V₀).ncard ∨
          ((f S ∩ V₁).ncard : ℝ) ≤ (1 - 2⁻¹ ^ ((r₁ - 1) * (r₀ + r₁ + 2) + 1) / R) * V₁.ncard) ∧
        ((S ∩ V₀).Nonempty →
          2⁻¹ ^ ((r₀ + r₁ - 1) * (r₀ + r₁ + 2) + 1) / R * q ≤ (f S ∩ V₀).ncard) := by
  sorry

open scoped Classical in
/-- **The container lemma for hypergraphs with two uniform parts**, the case of three parts of
Theorem 2.1 of Campos, Coulson, Serra and Wötzel, with $\delta = 2^{-(r_0 + 3)(r_0 + 2)} / (4R)$.
Let `H` be a hypergraph on the disjoint union $V_0 \cup V_1 \cup V_2$ of finite sets whose edges
have at most $r_0$ vertices in $V_0$ and exactly one vertex in each of $V_1$ and $V_2$, with the
degree condition of Theorem 2.2 normalised by $|V_1|^{|T \cap V_1|} |V_2|^{|T \cap V_2|}$, and
$1 \le b \le \min(m, |V_1| |V_2|)$. Then there is a family of at most
$(|V_0| + 1)^{r_0 b} (2 |V_1| |V_2| + 1)^{2b}$ containers $C \subseteq V(H)$, each with
$|C \cap V_0| \ge \delta q$, $|C \cap V_1| \le (1 - \delta) |V_1|$ or
$|C \cap V_2| \le (1 - \delta) |V_2|$, such that every $I \subseteq V_0$ with $|I| \le m$,
$J_1 \subseteq V_1$ and $J_2 \subseteq V_2$ for which no edge is disjoint from $I$ and meets
$V_1$ inside $J_1$ and $V_2$ inside $J_2$ has a container with $C \cap V_0 \subseteq I$,
$J_1 \subseteq C$ and $J_2 \subseteq C$. -/
theorem exists_family_forall_exists_subset_of_two_parts' {H : Hypergraph α}
    {V₀ V₁ V₂ : Set α} {r₀ b m : ℕ} {R q : ℝ} (hV : V(H) = V₀ ∪ V₁ ∪ V₂)
    (hV₀₁ : Disjoint V₀ V₁) (hV₀₂ : Disjoint V₀ V₂) (hV₁₂ : Disjoint V₁ V₂) (hfin : V(H).Finite)
    (hH : E(H).Nonempty)
    (hr : ∀ e ∈ E(H), (e ∩ V₀).ncard ≤ r₀ ∧ (e ∩ V₁).ncard = 1 ∧ (e ∩ V₂).ncard = 1)
    (hR : 0 < R) (hq : 0 < q) (hb : 0 < b) (hbm : b ≤ m) (hbV : b ≤ V₁.ncard * V₂.ncard)
    (hdeg : ∀ T ⊆ V(H), T.Nonempty →
      ({e ∈ E(H) | T ⊆ e}.ncard : ℝ) ≤
        R * b ^ (T.ncard - 1) /
            (m ^ (T ∩ V₀).ncard * V₁.ncard ^ (T ∩ V₁).ncard * V₂.ncard ^ (T ∩ V₂).ncard) *
          E(H).ncard * if (T ∩ V₀).Nonempty then m / q else 1) :
    ∃ 𝒞 : Set (Set α), 𝒞.Finite ∧
      𝒞.ncard ≤ (V₀.ncard + 1) ^ (r₀ * b) * (2 * (V₁.ncard * V₂.ncard) + 1) ^ (2 * b) ∧
      (∀ C ∈ 𝒞, C ⊆ V(H) ∧
        (2⁻¹ ^ ((r₀ + 3) * (r₀ + 2)) / (4 * R) * q ≤ (C ∩ V₀).ncard ∨
          ((C ∩ V₁).ncard : ℝ) ≤ (1 - 2⁻¹ ^ ((r₀ + 3) * (r₀ + 2)) / (4 * R)) * V₁.ncard ∨
          ((C ∩ V₂).ncard : ℝ) ≤ (1 - 2⁻¹ ^ ((r₀ + 3) * (r₀ + 2)) / (4 * R)) * V₂.ncard)) ∧
      ∀ I ⊆ V₀, ∀ J₁ ⊆ V₁, ∀ J₂ ⊆ V₂, I.ncard ≤ m →
        (∀ e ∈ E(H), ¬(Disjoint e I ∧ e ∩ V₁ ⊆ J₁ ∧ e ∩ V₂ ⊆ J₂)) →
        ∃ C ∈ 𝒞, C ∩ V₀ ⊆ I ∧ J₁ ⊆ C ∧ J₂ ⊆ C := by
  sorry

end AsymmetricContainers

namespace PopularSums

/-- **Theorem 3.1**. Let $U$ and $V$ be finite subsets of an abelian group and $t$ a positive
integer with $t \le |V| \le |U|$. Let $\alpha$ be such that $|W| \le \alpha$ for every finite
set $W$ with $|W| \le |V|$ that generates a finite subgroup with at most $|U| + |V| - |W|$
elements. Then the sum over $x$ of the minimum of $t$ and the number of representations
$x = u + v$ with $u \in U$ and $v \in V$ is at least $t (|U| + |V| - t - \alpha)$. -/
theorem mul_sub_le_sum_min_addConvolution' {G : Type*} [AddCommGroup G] [DecidableEq G]
    {U V : Finset G} {t α : ℕ} (ht : 0 < t) (htV : t ≤ #V) (hVU : #V ≤ #U)
    (hα : ∀ W : Finset G, #W ≤ #V → (AddSubgroup.closure (W : Set G) : Set G).Finite →
      Nat.card (AddSubgroup.closure (W : Set G)) + #W ≤ #U + #V → #W ≤ α) :
    (t : ℤ) * (#U + #V - t - α) ≤ (∑ x ∈ U + V, min (U.addConvolution V x) t : ℕ) := by
  sorry

/-- **Theorem 1.1 of Mazur**. Let $S$ be a finite set of integers, $t$ a positive integer and
$\delta \ge 0$ with $\delta |S| + 5 t \le |S| / 4$. If the sum over $x$ of the minimum of $t$
and the number of representations $x = a + b$ with $a, b \in S$ is at most
$(2 + \delta) |S| t$, then all but at most $5 t / 2$ elements of $S$ lie in an arithmetic
progression $a, a + d, \dots, a + (L - 1) d$ with $L \le (1 + 2 \delta) |S| + 6 t$. -/
theorem exists_progression_of_sum_min_addConvolution_le' {S : Finset ℤ} {t : ℕ} {δ : ℝ}
    (ht : 0 < t) (hδ : 0 ≤ δ) (hS : δ * #S + 5 * t ≤ #S / 4)
    (h : ((∑ x ∈ S + S, min (S.addConvolution S x) t : ℕ) : ℝ) ≤ (2 + δ) * #S * t) :
    ∃ (a d : ℤ) (L : ℕ), (L : ℝ) ≤ (1 + 2 * δ) * #S + 6 * t ∧
      2 * #(S \ (range L).image fun i : ℕ ↦ a + i * d) ≤ 5 * t := by
  sorry

end PopularSums
