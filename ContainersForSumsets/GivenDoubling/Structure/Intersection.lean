/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Counting subsets by the size of their intersection with a fixed set

Let `T` and `B` be finite sets. The number of subsets `J` of `B` with `#J = s` and `#(J ∩ T) = j` is
at most `(#T).choose j * (#B).choose (s - j)`. Summing over `j`, this bounds the number of subsets
of `B` with `s` elements that meet `T` in more than `θ` elements. It is used in the proof of
Theorem 5.1 of Campos, *On the number of sets with a given doubling constant*.
-/

public section

open Finset

namespace GivenDoubling

variable {α : Type*} [DecidableEq α] {B T : Finset α} {s θ : ℕ}

/-- The number of subsets of `B` with `s` elements that meet `T` in exactly `j` elements is at most
`(#T).choose j * (#B).choose (s - j)`. -/
private lemma card_filter_card_inter_eq_le (B T : Finset α) (s j : ℕ) :
    #{J ∈ B.powersetCard s | #(J ∩ T) = j} ≤ (#T).choose j * (#B).choose (s - j) := by
  rw [← card_powersetCard, ← card_powersetCard, ← card_product]
  apply card_le_card_of_injOn fun J ↦ (J ∩ T, J \ T)
  · intro J hJ
    obtain ⟨hJs, rfl⟩ := mem_filter.1 hJ
    obtain ⟨hJB, rfl⟩ := mem_powersetCard.1 hJs
    exact mem_product.2 ⟨mem_powersetCard.2 ⟨inter_subset_right, rfl⟩,
      mem_powersetCard.2 ⟨sdiff_subset.trans hJB, by grind [card_sdiff_add_card_inter J T]⟩⟩
  · intro J _ J' _ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    rw [← sdiff_union_inter J T, ← sdiff_union_inter J' T, h₁, h₂]

/-- The number of subsets of `B` with `s` elements that meet `T` in more than `θ` elements is at
most the sum of `(#T).choose j * (#B).choose (s - j)` over `j ∈ Ioc θ s`. -/
lemma card_le_sum_choose_mul_choose {ℬ : Finset (Finset α)}
    (h : ∀ J ∈ ℬ, J ⊆ B ∧ #J = s ∧ θ < #(J ∩ T)) :
    #ℬ ≤ ∑ j ∈ Ioc θ s, (#T).choose j * (#B).choose (s - j) := by
  have hℬ : ℬ ⊆ (Ioc θ s).biUnion fun j ↦ {J ∈ B.powersetCard s | #(J ∩ T) = j} := by
    intro J hJ
    obtain ⟨hJB, hJs, hJT⟩ := h J hJ
    exact mem_biUnion.2 ⟨#(J ∩ T), mem_Ioc.2 ⟨hJT, hJs ▸ card_le_card inter_subset_left⟩,
      mem_filter.2 ⟨mem_powersetCard.2 ⟨hJB, hJs⟩, rfl⟩⟩
  grw [hℬ, card_biUnion_le]
  gcongr with j
  exact card_filter_card_inter_eq_le B T s j

end GivenDoubling
