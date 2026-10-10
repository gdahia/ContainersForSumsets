/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import ContainersForSumsets.Sumset.Numerics

/-!
# Containers for sumsets when `m` is small

The proof of Theorem 4.2 of Campos, *On the number of sets with a given doubling constant*, when
`2 ≤ #Y` and `m ≤ 2 ^ 20 / ε ^ 2 * log #Y`. The family consists of the pairs `(J, J + J)` with
`J ⊆ Y` and `#(J + J) ≤ m`. Such a `J` has at most `m` elements, so there are at most
`(#Y + 1) ^ m ≤ exp (2 * m * log #Y)` pairs.
-/

public section

open Finset Real
open scoped Pointwise

namespace SumsetContainers

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {Y : Finset G} {m : ℕ} {ε : ℝ}

/-- A set `Y` has at most `(#Y + 1) ^ k` subsets with at most `k` elements. -/
private lemma card_filter_card_le_pow {α : Type*} (Y : Finset α) (k : ℕ) :
    #{J ∈ Y.powerset | #J ≤ k} ≤ (#Y + 1) ^ k := by
  classical
  have h : {J ∈ Y.powerset | #J ≤ k} ⊆ (range (k + 1)).biUnion fun i ↦ powersetCard i Y := by
    intro J hJ
    rw [mem_filter, mem_powerset] at hJ
    exact mem_biUnion.2 ⟨#J, mem_range.2 (by grind), mem_powersetCard.2 ⟨hJ.1, rfl⟩⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  rw [add_pow]
  refine sum_le_sum fun i hi ↦ ?_
  rw [card_powersetCard, one_pow, mul_one]
  exact (Nat.choose_le_pow _ _).trans
    (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by grind)))

/-- The number of pairs `(J, J + J)` with `J ⊆ Y` and `#(J + J) ≤ m` is at most the bound of
Theorem 4.2 when `m` is small. -/
private lemma cast_card_image_le_exp (hε : 0 < ε) (hε' : ε < 1 / 4) (hY : 2 ≤ #Y)
    (hm : m ≤ 2 ^ 20 / ε ^ 2 * log #Y) :
    (#({J ∈ Y.powerset | #(J + J) ≤ m}.image fun J ↦ (J, J + J)) : ℝ) ≤
      exp (2 ^ 16 / ε ^ 2 * √m * log #Y ^ (3 / 2 : ℝ)) := by
  have h : #{J ∈ Y.powerset | #(J + J) ≤ m} ≤ #{J ∈ Y.powerset | #J ≤ m} :=
    card_le_card (monotone_filter_right _ fun J _ hJ ↦ card_le_card_add_self.trans hJ)
  refine natCast_le_exp_of_le_pow (n := #Y) (k := 2 * m) (by grind) ?_ ?_
  · refine card_image_le.trans (h.trans ((card_filter_card_le_pow Y m).trans ?_))
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) m
  · push_cast
    exact two_mul_mul_le hε hε' (by grind [half_le_log_natCast hY]) (by positivity) hm

/-- Theorem 4.2 when `2 ≤ #Y` and `m ≤ 2 ^ 20 / ε ^ 2 * log #Y`. -/
lemma exists_containers_of_le (hε : 0 < ε) (hε' : ε < 1 / 4) (hY : 2 ≤ #Y)
    (hm : m ≤ 2 ^ 20 / ε ^ 2 * log #Y) :
    ∃ 𝒜 : Finset (Finset G × Finset G),
      (#𝒜 : ℝ) ≤ exp (2 ^ 16 / ε ^ 2 * √m * log #Y ^ (3 / 2 : ℝ)) ∧
      (∀ p ∈ 𝒜, p.1 ⊆ Y ∧ p.2 ⊆ Y + Y) ∧
      (∀ J ⊆ Y, ∀ I : Finset G, J + J ⊆ I → #I ≤ m → ∃ p ∈ 𝒜, p.2 ⊆ I ∧ J ⊆ p.1) ∧
      ∀ p ∈ 𝒜, #p.2 ≤ m ∧
        (#p.1 * log #Y ≤ m ∨
          (#{b ∈ p.1 ×ˢ p.1 | b.1 + b.2 ∉ p.2} : ℝ) ≤ ε ^ 2 * #p.1 ^ 2) := by
  refine ⟨_, cast_card_image_le_exp hε hε' hY hm, fun p hp ↦ ?_, fun J hJ I hI hIm ↦ ?_,
    fun p hp ↦ ?_⟩
  · obtain ⟨J, hJ, rfl⟩ := mem_image.1 hp
    rw [mem_filter, mem_powerset] at hJ
    exact ⟨hJ.1, add_subset_add hJ.1 hJ.1⟩
  · exact ⟨(J, J + J), mem_image_of_mem _ (mem_filter.2
      ⟨mem_powerset.2 hJ, (card_le_card hI).trans hIm⟩), hI, Subset.rfl⟩
  · obtain ⟨J, hJ, rfl⟩ := mem_image.1 hp
    refine ⟨(mem_filter.1 hJ).2, .inr ?_⟩
    rw [filter_false_of_mem fun b hb ↦
      not_not.2 (add_mem_add (mem_product.1 hb).1 (mem_product.1 hb).2), card_empty,
      Nat.cast_zero]
    positivity

end SumsetContainers
