/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.Convolution
import ContainersForSumsets.PopularSums.Convolution
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Truncated sums of the number of representations

Let `A` and `B` be finite subsets of an abelian group and write `r x` for the number of pairs
`(a, b) ∈ A ×ˢ B` with `a + b = x`. This file collects the properties of the truncated sums
`∑ x ∈ A + B, min (r x) τ` used in the proof of Proposition 3.1 of Mazur, *A structure theorem for
sets of small popular doubling*.

## Main statements

* `PopularSums.sum_filter_le_add_sum_min`: the sum of `f` over the points where `τ ≤ f x` is
  determined by the number of these points and the truncated sum.
* `PopularSums.card_le_sum_min_addConvolution`: a set of pairs in which every sum has at most `t`
  representations is no larger than the sum truncated at `t`.
* `PopularSums.sum_min_addConvolution_le`: a bound proportional to the threshold for one threshold
  gives the same bound for all larger thresholds.
-/

public section

open Finset
open scoped Pointwise

namespace PopularSums

section Sum

variable {ι : Type*} {s S : Finset ι} {f : ι → ℕ}

/-- The sum of `f` over the points where `τ ≤ f x`, plus the sum of `min (f x) τ`, equals `τ` times
the number of such points plus the sum of `f`. -/
lemma sum_filter_le_add_sum_min (s : Finset ι) (f : ι → ℕ) (τ : ℕ) :
    ∑ x ∈ s with τ ≤ f x, f x + ∑ x ∈ s, min (f x) τ =
      τ * #{x ∈ s | τ ≤ f x} + ∑ x ∈ s, f x := by
  rw [sum_filter, card_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  congr 1 with x
  grind

/-- Raising the threshold from `τ` to `τ'` multiplies the truncated sum by at most `τ' / τ`. -/
private lemma sum_min_le_div_mul_sum_min {τ τ' : ℝ} (hτ : 0 < τ) (hττ' : τ ≤ τ') :
    ∑ x ∈ s, min (f x : ℝ) τ' ≤ τ' / τ * ∑ x ∈ s, min (f x : ℝ) τ := by
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rcases le_total (f x : ℝ) τ with h | h
  · rw [min_eq_left h, min_eq_left (h.trans hττ')]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) ((one_le_div hτ).2 hττ')
  · rw [min_eq_right h, div_mul_cancel₀ _ hτ.ne']
    exact min_le_right _ _

/-- A set on which `τ ≤ f x` contributes at least `τ` per element to the truncated sum. -/
lemma mul_card_le_sum_min {τ : ℝ} (hτ : 0 ≤ τ) (hS : S ⊆ s) (h : ∀ x ∈ S, τ ≤ f x) :
    τ * #S ≤ ∑ x ∈ s, min (f x : ℝ) τ := by
  grw [← sum_le_sum_of_subset_of_nonneg hS fun x _ _ ↦ le_min (Nat.cast_nonneg _) hτ, mul_comm,
    ← nsmul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun x hx ↦ le_min (h x hx) le_rfl

end Sum

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A B S : Finset G} {t : ℕ} {η : ℝ}

/-- The truncated sum is symmetric in `A` and `B`. -/
lemma sum_min_addConvolution_comm (A B : Finset G) (t : ℕ) :
    ∑ x ∈ B + A, min (B.addConvolution A x) t = ∑ x ∈ A + B, min (A.addConvolution B x) t := by
  simp_rw [add_comm B A, addConvolution_comm B A]

/-- The number of pairs in `A ×ˢ B` with sum in `S` is the sum over `S` of the number of
representations. -/
lemma card_filter_add_mem (A B S : Finset G) :
    #((A ×ˢ B).filter fun (a, b) ↦ a + b ∈ S) = ∑ x ∈ S, A.addConvolution B x :=
  (sum_card_fiberwise_eq_card_filter _ _ _).symm

/-- A set of pairs in `A ×ˢ B` in which every sum has at most `t` representations is no larger than
the sum truncated at `t`. -/
lemma card_le_sum_min_addConvolution {Q : Finset (G × G)} (hQ : Q ⊆ A ×ˢ B)
    (h : ∀ z, #(Q.filter fun (a, b) ↦ a + b = z) ≤ t) :
    #Q ≤ ∑ z ∈ A + B, min (A.addConvolution B z) t := by
  rw [card_eq_sum_card_fiberwise ((mapsTo_add_product A B).mono_left (coe_subset.2 hQ))]
  apply sum_le_sum
  intro z _
  exact le_min (card_le_card (filter_subset_filter _ hQ)) (h z)

/-- A bound `(1 + η) * #A * t` for the sum truncated at `t` gives the bound `(1 + η) * #A * τ` for
the sum truncated at any `τ` with `t ≤ τ`. -/
lemma sum_min_addConvolution_le {τ : ℝ} (ht : 0 < t) (hτ : t ≤ τ)
    (h : (∑ x ∈ A + B, min (A.addConvolution B x) t : ℕ) ≤ (1 + η) * #A * t) :
    ∑ x ∈ A + B, min (A.addConvolution B x : ℝ) τ ≤ (1 + η) * #A * τ := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.2 ht
  push_cast at h
  grw [sum_min_le_div_mul_sum_min ht' hτ, h]
  · exact le_of_eq (by field_simp)
  · exact div_nonneg (ht'.le.trans hτ) ht'.le

/-- The bound of `sum_min_addConvolution_le` for a natural threshold. -/
lemma cast_sum_min_addConvolution_le {τ : ℕ} (ht : 0 < t) (hτ : t ≤ τ)
    (h : (∑ x ∈ A + B, min (A.addConvolution B x) t : ℕ) ≤ (1 + η) * #A * t) :
    (∑ x ∈ A + B, min (A.addConvolution B x) τ : ℕ) ≤ (1 + η) * #A * τ := by
  push_cast
  exact sum_min_addConvolution_le ht (Nat.cast_le.2 hτ) h

end PopularSums
