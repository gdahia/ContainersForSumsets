/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting subsets by the size of their intersection with a fixed set

Let $T$ and $B$ be finite sets. The number of $s$-element subsets $J$ of $B$ with
$|J \cap T| = j$ is at most $\binom{|T|}{j} \binom{|B|}{s - j}$. Summing over $j$, this bounds the
number of $s$-element subsets of $B$ that meet $T$ in more than $\theta$ elements. It is used in
the proof of Theorem 5.1 of Campos, *On the number of sets with a given doubling constant*.
-/

public section

open Finset

namespace GivenDoubling

variable {α : Type*} [DecidableEq α] {B T : Finset α} {s θ : ℕ}

/-- The number of $s$-element subsets of $B$ that meet $T$ in exactly $j$ elements is at most
$\binom{|T|}{j} \binom{|B|}{s - j}$. -/
lemma card_filter_card_inter_eq_le (B T : Finset α) (s j : ℕ) :
    #{J ∈ B.powersetCard s | #(J ∩ T) = j} ≤ (#T).choose j * (#B).choose (s - j) := by
  rw [← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_le_card_of_injOn (fun J ↦ (J ∩ T, J \ T)) ?_ ?_
  · intro J hJ
    obtain ⟨hJs, rfl⟩ := mem_filter.1 hJ
    obtain ⟨hJB, rfl⟩ := mem_powersetCard.1 hJs
    exact mem_product.2 ⟨mem_powersetCard.2 ⟨inter_subset_right, rfl⟩,
      mem_powersetCard.2 ⟨sdiff_subset.trans hJB, by grind [card_sdiff_add_card_inter J T]⟩⟩
  · intro J _ J' _ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    rw [← sdiff_union_inter J T, ← sdiff_union_inter J' T, h₁, h₂]

/-- The number of $s$-element subsets of $B$ that meet $T$ in more than $\theta$ elements is at
most $\sum_{\theta < j \le s} \binom{|T|}{j} \binom{|B|}{s - j}$. -/
lemma card_le_sum_choose_mul_choose {ℬ : Finset (Finset α)}
    (h : ∀ J ∈ ℬ, J ⊆ B ∧ #J = s ∧ θ < #(J ∩ T)) :
    #ℬ ≤ ∑ j ∈ Ioc θ s, (#T).choose j * (#B).choose (s - j) := by
  have hℬ : ℬ ⊆ (Ioc θ s).biUnion fun j ↦ {J ∈ B.powersetCard s | #(J ∩ T) = j} := by
    intro J hJ
    obtain ⟨hJB, hJs, hJT⟩ := h J hJ
    exact mem_biUnion.2 ⟨#(J ∩ T), mem_Ioc.2 ⟨hJT, hJs ▸ card_le_card inter_subset_left⟩,
      mem_filter.2 ⟨mem_powersetCard.2 ⟨hJB, hJs⟩, rfl⟩⟩
  refine (card_le_card hℬ).trans (card_biUnion_le.trans ?_)
  gcongr with j
  exact card_filter_card_inter_eq_le B T s j

end GivenDoubling
