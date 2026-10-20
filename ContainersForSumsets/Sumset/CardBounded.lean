/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Counting subsets of bounded size

A finite set $V$ has at most $(|V| + 1)^k$ subsets with at most $k$ elements.
-/

public section

open Finset

namespace SumsetContainers

variable {α β : Type*}

/-- A finite set $V$ has at most $(|V| + 1)^k$ subsets with at most $k$ elements. -/
lemma card_filter_card_le_powerset (V : Finset α) (k : ℕ) :
    #{s ∈ V.powerset | #s ≤ k} ≤ (#V + 1) ^ k := by
  classical
  have h : {s ∈ V.powerset | #s ≤ k} ⊆ (range (k + 1)).biUnion fun i ↦ powersetCard i V := by
    intro s
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    rintro ⟨hs, hsk⟩
    exact ⟨#s, by grind, hs, rfl⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  rw [add_pow]
  gcongr with i hi
  rw [card_powersetCard, one_pow, mul_one]
  exact (Nat.choose_le_pow _ _).trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by grind)))

/-- The number of pairs of a subset of $V$ with at most $k$ elements and a subset of $W$ with at
most $l$ elements is at most $(|V| + 1)^k (|W| + 1)^l$. -/
lemma card_product_filter_card_le_powerset (V : Finset α) (W : Finset β) (k l : ℕ) :
    #({s ∈ V.powerset | #s ≤ k} ×ˢ {s ∈ W.powerset | #s ≤ l}) ≤
      (#V + 1) ^ k * (#W + 1) ^ l := by
  rw [card_product]
  exact Nat.mul_le_mul (card_filter_card_le_powerset V k) (card_filter_card_le_powerset W l)

end SumsetContainers
