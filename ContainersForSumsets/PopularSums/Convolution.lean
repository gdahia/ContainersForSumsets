/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Additive.Convolution
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Identities for the number of representations as a sum

For finite subsets `A` and `B` of an abelian group, `A.addConvolution B x` is the number of pairs
`(a, b) ∈ A ×ˢ B` with `a + b = x`. This file proves that it is symmetric in `A` and `B`, additive
over disjoint unions in each argument, and that its values add up to `#A * #B`.

## Main statements

* `PopularSums.addConvolution_eq_sdiff_add_union_inter`: the number of representations for `(U, V)`
  is the sum of the numbers for `(U \ V, V \ U)` and `(U ∪ V, U ∩ V)`.
* `PopularSums.sum_addConvolution_eq_card_mul_card`: the numbers of representations add up to
  `#A * #B`.
-/

public section

open Finset
open scoped Pointwise

namespace PopularSums

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A A' B B' S : Finset G}

/-- The sum map sends `A ×ˢ B` into `A + B`. -/
lemma mapsTo_add_product (A B : Finset G) :
    Set.MapsTo (fun ((a, b) : G × G) ↦ a + b) (A ×ˢ B : Finset (G × G)) (A + B : Finset G) := by
  rintro ⟨a, b⟩ hab
  obtain ⟨ha, hb⟩ := mem_product.1 hab
  exact add_mem_add ha hb

/-- The number of representations `x = a + b` with `a ∈ A` and `b ∈ B` is symmetric in `A` and
`B`. -/
lemma addConvolution_comm (A B : Finset G) (x : G) :
    A.addConvolution B x = B.addConvolution A x :=
  card_equiv (Equiv.prodComm G G) (by simp [add_comm, and_comm])

/-- The number of representations is additive over disjoint unions in the first set. -/
private lemma addConvolution_union_left (h : Disjoint A A') (B : Finset G) (x : G) :
    (A ∪ A').addConvolution B x = A.addConvolution B x + A'.addConvolution B x := by
  rw [addConvolution, union_product, filter_union, card_union_of_disjoint]
  · rfl
  · exact disjoint_filter_filter (disjoint_product.2 (.inl h))

/-- The number of representations is additive over disjoint unions in the second set. -/
private lemma addConvolution_union_right (A : Finset G) (h : Disjoint B B') (x : G) :
    A.addConvolution (B ∪ B') x = A.addConvolution B x + A.addConvolution B' x := by
  simp [addConvolution_comm A, addConvolution_union_left h]

/-- Translating the second set by `s` translates the number of representations by `s`. -/
lemma addConvolution_vadd_right (U V : Finset G) (s x : G) :
    U.addConvolution (s +ᵥ V) x = U.addConvolution V (-s + x) := by
  rw [addConvolution_comm, vadd_addConvolution_eq_addConvolution_neg_add, addConvolution_comm]

/-- The representations of `x` as a sum of an element of `U` and an element of `V` split into those
with summands in `U \ V` and `V \ U`, and those with one summand in `U ∪ V` and the other in
`U ∩ V`. -/
lemma addConvolution_eq_sdiff_add_union_inter (U V : Finset G) (x : G) :
    U.addConvolution V x =
      (U \ V).addConvolution (V \ U) x + (U ∪ V).addConvolution (U ∩ V) x := by
  rw [← sdiff_union_self_eq_union, addConvolution_union_left sdiff_disjoint, ← add_assoc,
    inter_comm U V, ← addConvolution_union_right _ (disjoint_sdiff_inter V U), sdiff_union_inter,
    addConvolution_comm V, inter_comm V U, ← addConvolution_union_left (disjoint_sdiff_inter U V),
    sdiff_union_inter]

/-- The number of representations as a sum of an element of `U ∪ V` and an element of `U ∩ V` is at
most the number of representations as a sum of an element of `U` and an element of `V`. -/
lemma addConvolution_union_inter_le (U V : Finset G) (x : G) :
    (U ∪ V).addConvolution (U ∩ V) x ≤ U.addConvolution V x := by
  grind [addConvolution_eq_sdiff_add_union_inter]

/-- The sumset of `U ∪ V` and `U ∩ V` is contained in the sumset of `U` and `V`. -/
lemma union_add_inter_subset (U V : Finset G) : (U ∪ V) + (U ∩ V) ⊆ U + V := fun _ hx ↦
  addConvolution_pos.1 ((addConvolution_pos.2 hx).trans_le (addConvolution_union_inter_le U V _))

/-- The numbers of representations `x = a + b` with `a ∈ A` and `b ∈ B` add up to `#A * #B`. -/
lemma sum_addConvolution_eq_card_mul_card (h : A + B ⊆ S) :
    ∑ x ∈ S, A.addConvolution B x = #A * #B := by
  rw [← card_product]
  exact (card_eq_sum_card_fiberwise ((mapsTo_add_product A B).mono_right (coe_subset.2 h))).symm

end PopularSums
