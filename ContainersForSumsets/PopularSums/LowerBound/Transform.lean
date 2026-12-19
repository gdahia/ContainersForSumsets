/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Additive.Convolution
import ContainersForSumsets.PopularSums.Convolution
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The truncated sum of representations under translation and intersection

For finite subsets `U` and `V` of an abelian group and a natural number `t`, the truncated sum is
the sum over `x ∈ U + V` of the minimum of `t` and the number of pairs `(u, v) ∈ U ×ˢ V` with
`u + v = x`. This file proves the three facts about it used in the induction for Theorem 3.1 of
Campos, *On the number of sets with a given doubling constant*.

## Main statements

* `PopularSums.sum_min_addConvolution_vadd_right`: translating `V` does not change the truncated
  sum.
* `PopularSums.sum_min_addConvolution_union_inter_le`: replacing `(U, V)` by `(U ∪ V, U ∩ V)` does
  not increase it.
* `PopularSums.sum_min_addConvolution_sdiff_add_le`: if `#(U ∩ V) ≤ t`, then the sum for `(U, V)`
  and `t` is at least the sum for `(U \ V, V \ U)` and `t - #(U ∩ V)` plus `#(U ∪ V) * #(U ∩ V)`.
-/

public section

open Finset
open scoped Pointwise

namespace PopularSums

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Translating `V` does not change the sum over `x` of the minimum of `t` and the number of
representations `x = u + v` with `u ∈ U` and `v ∈ V`. -/
lemma sum_min_addConvolution_vadd_right (U V : Finset G) (s : G) (t : ℕ) :
    ∑ x ∈ U + (s +ᵥ V), min (U.addConvolution (s +ᵥ V) x) t =
      ∑ x ∈ U + V, min (U.addConvolution V x) t := by
  rw [add_vadd_comm, ← image_vadd, sum_image (AddAction.injective s).injOn]
  simp [addConvolution_vadd_right]

/-- Replacing `(U, V)` by `(U ∪ V, U ∩ V)` does not increase the sum truncated at `t`. -/
lemma sum_min_addConvolution_union_inter_le (U V : Finset G) (t : ℕ) :
    ∑ x ∈ (U ∪ V) + (U ∩ V), min ((U ∪ V).addConvolution (U ∩ V) x) t ≤
      ∑ x ∈ U + V, min (U.addConvolution V x) t := by
  grw [← sum_le_sum_of_subset (union_add_inter_subset U V)]
  gcongr
  exact addConvolution_union_inter_le U V _

/-- If `#(U ∩ V) ≤ t`, then the sum truncated at `t` for `(U, V)` is at least the sum truncated at
`t - #(U ∩ V)` for `(U \ V, V \ U)` plus `#(U ∪ V) * #(U ∩ V)`. -/
lemma sum_min_addConvolution_sdiff_add_le (U V : Finset G) {t : ℕ} (ht : #(U ∩ V) ≤ t) :
    ∑ x ∈ U \ V + V \ U, min ((U \ V).addConvolution (V \ U) x) (t - #(U ∩ V)) +
      #(U ∪ V) * #(U ∩ V) ≤ ∑ x ∈ U + V, min (U.addConvolution V x) t := by
  grw [← sum_addConvolution_eq_card_mul_card (union_add_inter_subset U V),
    sum_le_sum_of_subset (add_subset_add (sdiff_subset (s := U) (t := V)) sdiff_subset),
    ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  grind [addConvolution_eq_sdiff_add_union_inter U V x,
    addConvolution_le_card_right (A := U ∪ V) (B := U ∩ V) (x := x)]

end PopularSums
