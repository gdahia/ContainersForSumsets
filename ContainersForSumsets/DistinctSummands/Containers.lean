/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ContainersForSumsets.DistinctSummands.Iteration
import ContainersForSumsets.DistinctSummands.SmallCase
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity.Finset

/-!
# Containers for sumsets with distinct summands

The container theorem for sumsets $A + B$ of two sets, Theorem 2.2 of Campos, Coulson, Serra and
Wötzel, *The typical approximate structure of sets with bounded sumset*, for abelian groups.

Write $n = |Y_1| + |Y_2|$. If $n \le 1$ then $\log n = 0$, no pair $(A, B)$ satisfies the
hypotheses, and the family is empty. If $m \le 2^{20} \varepsilon^{-2} \log n$ the family
consists of the triples $(A, B, A + B)$. Otherwise it is given by the container iteration, which
applies the container lemma for hypergraphs with two uniform parts to the hypergraph of sums.
-/

public section

open Finset Real
open scoped Pointwise

namespace DistinctSummands

/-- The logarithm of a natural number $n \le 1$ is $0$. -/
private lemma log_natCast_eq_zero {n : ℕ} (hn : n ≤ 1) : log n = 0 := by
  obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 hn <;> simp

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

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
theorem exists_family_card_le_exp_forall_exists_subset {m : ℕ} (hm : m ≠ 0) (Y₁ Y₂ : Finset G)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) :
    ∃ 𝒜 : Finset (Finset G × Finset G × Finset G),
      (#𝒜 : ℝ) ≤ exp (2 ^ 24 / ε ^ 2 * √m * log (#Y₁ + #Y₂ : ℕ) ^ (3 / 2 : ℝ)) ∧
      (∀ X₁ X₂ S, (X₁, X₂, S) ∈ 𝒜 → X₁ ⊆ Y₁ ∧ X₂ ⊆ Y₂ ∧ S ⊆ Y₁ + Y₂ ∧ #S ≤ m ∧
        ((#X₁ * log (#Y₁ + #Y₂ : ℕ) ≤ m ∧ #X₂ * log (#Y₁ + #Y₂ : ℕ) ≤ m) ∨
          (#((X₁ ×ˢ X₂).filter fun (a, b) ↦ a + b ∉ S) : ℝ) ≤ ε ^ 2 * (#X₁ * #X₂))) ∧
      ∀ A ⊆ Y₁, ∀ B ⊆ Y₂, (m : ℝ) ≤ #A ^ 2 * log (#Y₁ + #Y₂ : ℕ) →
        (m : ℝ) ≤ #B ^ 2 * log (#Y₁ + #Y₂ : ℕ) → ∀ I : Finset G, A + B ⊆ I → #I ≤ m →
        ∃ X₁ X₂ S, (X₁, X₂, S) ∈ 𝒜 ∧ S ⊆ I ∧ A ⊆ X₁ ∧ B ⊆ X₂ := by
  obtain hY | hY := le_or_gt (#Y₁ + #Y₂) 1
  · refine ⟨∅, by simp [exp_nonneg], by simp, ?_⟩
    intro A _ B _ hA
    rw [log_natCast_eq_zero hY, mul_zero] at hA
    exact absurd (Nat.cast_nonpos.1 hA) hm
  obtain hm' | hm' := le_or_gt (m : ℝ) (2 ^ 20 / ε ^ 2 * log (#Y₁ + #Y₂ : ℕ))
  · exact exists_containers_of_le hε hε' hY le_rfl hm hm'
  · exact exists_containers_of_lt hε hε' hY le_rfl hm'

end DistinctSummands
