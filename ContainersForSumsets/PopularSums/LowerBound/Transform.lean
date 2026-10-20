/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Additive.Convolution
import ContainersForSumsets.PopularSums.Convolution

/-!
# The truncated sum of representations under translation and intersection

For finite subsets $U$ and $V$ of an abelian group and a natural number $t$, write $r_{U, V}(x)$
for the number of pairs $(u, v) \in U \times V$ with $u + v = x$, and
$F(U, V, t) = \sum_{x \in U + V} \min(r_{U, V}(x), t)$. This file proves the three facts about
$F$ used in the induction for Theorem 3.1 of Campos, *On the number of sets with a given doubling
constant*:

* $F(U, s + V, t) = F(U, V, t)$;
* $F(U \cup V, U \cap V, t) \le F(U, V, t)$;
* $F(U \setminus V, V \setminus U, t - d) + |U \cup V| d \le F(U, V, t)$ when
  $d = |U \cap V| \le t$.
-/

public section

open Finset
open scoped Pointwise

namespace PopularSums

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Translating $V$ does not change the sum of $\min(r(x), t)$, where $r(x)$ is the number of
representations $x = u + v$ with $u \in U$ and $v \in V$. -/
lemma sum_min_addConvolution_vadd_right (U V : Finset G) (s : G) (t : ℕ) :
    ∑ x ∈ U + (s +ᵥ V), min (U.addConvolution (s +ᵥ V) x) t =
      ∑ x ∈ U + V, min (U.addConvolution V x) t := by
  rw [add_vadd_comm, ← image_vadd, sum_image (AddAction.injective s).injOn]
  simp [addConvolution_vadd_right]

/-- Replacing $(U, V)$ by $(U \cup V, U \cap V)$ does not increase the sum of $\min(r(x), t)$. -/
lemma sum_min_addConvolution_union_inter_le (U V : Finset G) (t : ℕ) :
    ∑ x ∈ (U ∪ V) + (U ∩ V), min ((U ∪ V).addConvolution (U ∩ V) x) t ≤
      ∑ x ∈ U + V, min (U.addConvolution V x) t := by
  refine le_trans ?_ (sum_le_sum_of_subset (union_add_inter_subset U V))
  gcongr
  exact addConvolution_union_inter_le U V _

/-- If $d = |U \cap V| \le t$, then the sum of $\min(r(x), t)$ for $(U, V)$ is at least the sum
of $\min(r(x), t - d)$ for $(U \setminus V, V \setminus U)$ plus $|U \cup V| d$. -/
lemma sum_min_addConvolution_sdiff_add_le (U V : Finset G) {t : ℕ} (ht : #(U ∩ V) ≤ t) :
    ∑ x ∈ U \ V + V \ U, min ((U \ V).addConvolution (V \ U) x) (t - #(U ∩ V)) +
      #(U ∪ V) * #(U ∩ V) ≤ ∑ x ∈ U + V, min (U.addConvolution V x) t := by
  rw [← sum_addConvolution_eq_card_mul_card (union_add_inter_subset U V)]
  refine (add_le_add_left (sum_le_sum_of_subset (add_subset_add sdiff_subset sdiff_subset))
    _).trans ?_
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  grind [addConvolution_eq_sdiff_add_union_inter U V x,
    addConvolution_le_card_right (A := U ∪ V) (B := U ∩ V) (x := x)]

end PopularSums
