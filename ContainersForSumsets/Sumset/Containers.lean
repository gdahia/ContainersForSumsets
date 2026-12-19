/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ContainersForSumsets.Sumset.Iteration
import ContainersForSumsets.Sumset.SmallCase
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Containers for sumsets

Theorem 4.2 of Campos, *On the number of sets with a given doubling constant*. Let `Y` be a finite
subset of an abelian group, `m` a natural number, `0 < ε` and `ε < 1 / 4`. There is a family of at
most `exp (2 ^ 16 / ε ^ 2 * √m * log #Y ^ (3 / 2))` pairs `(X, S)` with `X ⊆ Y` and `S ⊆ Y + Y` such
that

* whenever `J ⊆ Y` and `J + J ⊆ I` with `#I ≤ m`, some pair has `S ⊆ I` and `J ⊆ X`;
* every pair has `#S ≤ m`, and either `#X * log #Y ≤ m` or at most `ε ^ 2 * #X ^ 2` pairs of
  elements of `X` have their sum outside `S`.

## Main statements

* `SumsetContainers.exists_family_card_le_exp_forall_exists_subset`: Theorem 4.2.
-/

public section

open Finset Real
open scoped Pointwise

namespace SumsetContainers

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Theorem 4.2 when `#Y ≤ 1`. The family consists of the pair `(Y, ∅)`. -/
private lemma exists_containers_of_card_le_one (m : ℕ) {Y : Finset G} (ε : ℝ) (hY : #Y ≤ 1) :
    ∃ 𝒜 : Finset (Finset G × Finset G),
      #𝒜 ≤ exp (2 ^ 16 / ε ^ 2 * √m * log #Y ^ (3 / 2 : ℝ)) ∧
      (∀ X S, (X, S) ∈ 𝒜 → X ⊆ Y ∧ S ⊆ Y + Y ∧ #S ≤ m ∧
        (#X * log #Y ≤ m ∨ #((X ×ˢ X).filter fun (a, b) ↦ a + b ∉ S) ≤ ε ^ 2 * #X ^ 2)) ∧
      ∀ J ⊆ Y, ∀ I : Finset G, J + J ⊆ I → #I ≤ m → ∃ X S, (X, S) ∈ 𝒜 ∧ S ⊆ I ∧ J ⊆ X := by
  have hL : log #Y = 0 := by
    rw [log_eq_zero]
    norm_cast
    grind
  refine ⟨{(Y, ∅)}, by simp [hL], by simp [hL], ?_⟩
  intro J hJ I _ _
  exact ⟨Y, ∅, mem_singleton_self _, empty_subset _, hJ⟩

/-- **Theorem 4.2**, the container theorem for sumsets. Let `Y` be a finite subset of an abelian
group, `m` a natural number, `0 < ε` and `ε < 1 / 4`. There is a family of at most
`exp (2 ^ 16 / ε ^ 2 * √m * log #Y ^ (3 / 2))` pairs `(X, S)` with `X ⊆ Y`, `S ⊆ Y + Y` and
`#S ≤ m`, such that either `#X * log #Y ≤ m` or at most `ε ^ 2 * #X ^ 2` pairs of elements of `X`
have their sum outside `S`, and such that whenever `J ⊆ Y` and `J + J ⊆ I` with `#I ≤ m`, some pair
has `S ⊆ I` and `J ⊆ X`. -/
theorem exists_family_card_le_exp_forall_exists_subset (m : ℕ) (Y : Finset G) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1 / 4) :
    ∃ 𝒜 : Finset (Finset G × Finset G),
      #𝒜 ≤ exp (2 ^ 16 / ε ^ 2 * √m * log #Y ^ (3 / 2 : ℝ)) ∧
      (∀ X S, (X, S) ∈ 𝒜 → X ⊆ Y ∧ S ⊆ Y + Y ∧ #S ≤ m ∧
        (#X * log #Y ≤ m ∨ #((X ×ˢ X).filter fun (a, b) ↦ a + b ∉ S) ≤ ε ^ 2 * #X ^ 2)) ∧
      ∀ J ⊆ Y, ∀ I : Finset G, J + J ⊆ I → #I ≤ m → ∃ X S, (X, S) ∈ 𝒜 ∧ S ⊆ I ∧ J ⊆ X := by
  obtain hY | hY := le_or_gt #Y 1
  · exact exists_containers_of_card_le_one m ε hY
  obtain hm | hm := le_or_gt (m : ℝ) (2 ^ 20 / ε ^ 2 * log #Y)
  · exact exists_containers_of_le hε hε' hY hm
  · exact exists_containers_of_lt hε hε' hY hm

end SumsetContainers
