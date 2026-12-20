/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ContainersForSumsets.Sumset.CardBounded
import ContainersForSumsets.Sumset.Numerics
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Containers for sumsets when `m` is small

The proof of Theorem 4.2 of Campos, *On the number of sets with a given doubling constant*, when
`2 ≤ #Y` and `m ≤ 2 ^ 20 / ε ^ 2 * log #Y`. The family consists of the pairs `(J, J + J)` with
`J ⊆ Y` and `#(J + J) ≤ m`. Such a `J` has at most `m` elements, so there are at most
`(#Y + 1) ^ m` pairs, which is at most `exp (2 * m * log #Y)`.
-/

public section

open Finset Real
open scoped Pointwise

namespace SumsetContainers

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {Y : Finset G} {m : ℕ} {ε : ℝ}

/-- A set `Y` with `2 ≤ #Y` has at most `#Y ^ (2 * m)` subsets `J` with `#(J + J) ≤ m`. -/
private lemma card_filter_card_add_le_pow (hY : 2 ≤ #Y) (m : ℕ) :
    #{J ∈ Y.powerset | #(J + J) ≤ m} ≤ #Y ^ (2 * m) := by
  have h : {J ∈ Y.powerset | #(J + J) ≤ m} ⊆ {J ∈ Y.powerset | #J ≤ m} :=
    monotone_filter_right _ fun J _ hJ ↦ card_le_card_add_self.trans hJ
  grw [h, card_filter_card_le_powerset Y m, pow_mul, (by nlinarith : #Y + 1 ≤ #Y ^ 2)]

/-- The number of pairs `(J, J + J)` with `J ⊆ Y` and `#(J + J) ≤ m` is at most the bound of
Theorem 4.2 when `m` is small. -/
private lemma cast_card_image_le_exp (hε : 0 < ε) (hε' : ε < 1 / 4) (hY : 2 ≤ #Y)
    (hm : m ≤ 2 ^ 20 / ε ^ 2 * log #Y) :
    #({J ∈ Y.powerset | #(J + J) ≤ m}.image fun J ↦ (J, J + J)) ≤
      exp (2 ^ 16 / ε ^ 2 * √m * log #Y ^ (3 / 2 : ℝ)) := by
  refine natCast_le_exp_of_le_pow (by grind)
    (card_image_le.trans (card_filter_card_add_le_pow hY m)) ?_
  push_cast
  exact two_mul_mul_le hε hε' (by linarith [half_le_log_natCast hY]) (by positivity) hm

/-- Theorem 4.2 when `2 ≤ #Y` and `m ≤ 2 ^ 20 / ε ^ 2 * log #Y`. -/
lemma exists_containers_of_le (hε : 0 < ε) (hε' : ε < 1 / 4) (hY : 2 ≤ #Y)
    (hm : m ≤ 2 ^ 20 / ε ^ 2 * log #Y) :
    ∃ 𝒜 : Finset (Finset G × Finset G),
      #𝒜 ≤ exp (2 ^ 16 / ε ^ 2 * √m * log #Y ^ (3 / 2 : ℝ)) ∧
      (∀ X S, (X, S) ∈ 𝒜 → X ⊆ Y ∧ S ⊆ Y + Y ∧ #S ≤ m ∧
        (#X * log #Y ≤ m ∨ #((X ×ˢ X).filter fun (a, b) ↦ a + b ∉ S) ≤ ε ^ 2 * #X ^ 2)) ∧
      ∀ J ⊆ Y, ∀ I : Finset G, J + J ⊆ I → #I ≤ m → ∃ X S, (X, S) ∈ 𝒜 ∧ S ⊆ I ∧ J ⊆ X := by
  refine ⟨_, cast_card_image_le_exp hε hε' hY hm, ?_, ?_⟩
  · simp only [mem_image, mem_filter, mem_powerset, Prod.mk.injEq, forall_exists_index, and_imp]
    rintro X S J hJ hJm rfl rfl
    refine ⟨hJ, add_subset_add hJ hJ, hJm, .inr ?_⟩
    rw [filter_false_of_mem (by simp +contextual [add_mem_add]), card_empty, Nat.cast_zero]
    positivity
  · intro J hJ I hI hIm
    refine ⟨J, J + J, mem_image_of_mem _ ?_, hI, Subset.rfl⟩
    exact mem_filter.2 ⟨mem_powerset.2 hJ, (card_le_card hI).trans hIm⟩

end SumsetContainers
