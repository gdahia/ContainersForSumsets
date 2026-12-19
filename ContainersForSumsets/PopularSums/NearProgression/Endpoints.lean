/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Additive.Convolution
import ContainersForSumsets.PopularSums.Convolution
import ContainersForSumsets.PopularSums.NearProgression.Parts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.TypeStar

/-!
# Translates of the middle part that carry most popular sums

Let `A`, `B`, `C` be ordered parts of a finite set `S` of integers with `#A = t` and `#C = t`, and
write `r x` for the number of representations of `x` as a sum of two elements of `S`. There are
`a ∈ A` and `c ∈ C` such that the sum of `min (r x) t` over the `x ∈ S + S` outside the translates
`a + B` and `c + B` is at most `2 * ∑ x ∈ S + S, min (r x) t - 4 * t * #B`.

The argument counts additive quadruples. Write `f x` for the number of representations `x = a + b`
with `a ∈ A` and `b ∈ B`. Then `∑ x, f x ^ 2` equals `∑ a ∈ A, ∑ b ∈ B, f (a + b)`, so some `a ∈ A`
has `∑ x, f x ^ 2 ≤ #A * ∑ b ∈ B, f (a + b)`, and `f x ^ 2` is bounded below in terms of
`min (2 * f x) #A`.

## Main statements

* `PopularSums.exists_sum_sdiff_image_add_le`: the existence of `a` and `c`.
-/

public section

open Finset
open scoped Pointwise

namespace PopularSums

section AddCommGroup

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A B U : Finset G}

/-- Summing a weight `w x` over the representations `x = a + b` with `a ∈ A` and `b ∈ B` is the same
as summing `w (a + b)` over the pairs `(a, b)`. -/
private lemma sum_addConvolution_mul (h : A + B ⊆ U) (w : G → ℕ) :
    ∑ x ∈ U, A.addConvolution B x * w x = ∑ a ∈ A, ∑ b ∈ B, w (a + b) := by
  rw [← sum_product', ← sum_fiberwise_of_maps_to'
    ((mapsTo_add_product A B).mono_right (coe_subset.2 h))]
  congr 1 with x
  rw [sum_const, smul_eq_mul, card_add_eq]

private lemma two_mul_mul_le_sq_add (s t : ℕ) : 2 * t * s ≤ s ^ 2 + t * min (2 * s) t := by
  obtain h | h := le_total (2 * s) t
  · rw [min_eq_left h]
    grind
  · rw [min_eq_right h]
    nlinarith [sq_nonneg ((s : ℤ) - t)]

/-- Write `f x` for the number of representations `x = a + b` with `a ∈ A` and `b ∈ B`. If `A` is
nonempty, then some `a ∈ A` satisfies
`2 * #A * #B ≤ ∑ b ∈ B, f (a + b) + ∑ x ∈ U, min (2 * f x) #A`. -/
private lemma exists_two_mul_card_mul_card_le (hA : A.Nonempty) (h : A + B ⊆ U) :
    ∃ a ∈ A, 2 * #A * #B ≤ ∑ b ∈ B, A.addConvolution B (a + b) +
      ∑ x ∈ U, min (2 * A.addConvolution B x) #A := by
  obtain ⟨a, ha, hmax⟩ := exists_max_image A (fun a ↦ ∑ b ∈ B, A.addConvolution B (a + b)) hA
  refine ⟨a, ha, Nat.le_of_mul_le_mul_left ?_ hA.card_pos⟩
  have h₁ : ∑ x ∈ U, A.addConvolution B x ^ 2 ≤ #A * ∑ b ∈ B, A.addConvolution B (a + b) := by
    simp_rw [sq]
    rw [sum_addConvolution_mul h]
    exact (sum_le_card_nsmul _ _ _ hmax).trans_eq (smul_eq_mul _ _)
  have h₂ := sum_le_sum fun x (_ : x ∈ U) ↦ two_mul_mul_le_sq_add (A.addConvolution B x) #A
  rw [← mul_sum, sum_addConvolution_eq_card_mul_card h, sum_add_distrib, ← mul_sum] at h₂
  grind

end AddCommGroup

variable {S A B C : Finset ℤ} {t : ℕ}

/-- For ordered parts `A`, `B`, `C` of `S` with `A` and `C` of size at most `t`, the representations
in `A + B` along `a + B` and those in `B + C` along `c + B` are at most the sum of the truncated
numbers of representations in `S + S` over the two translates. -/
private lemma sum_addConvolution_add_le_sum_union (hA : A ⊆ S) (hB : B ⊆ S) (hC : C ⊆ S)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b) (hBC : ∀ b ∈ B, ∀ c ∈ C, b < c) (hAt : #A ≤ t)
    (hCt : #C ≤ t) (a c : ℤ) :
    ∑ b ∈ B, A.addConvolution B (a + b) + ∑ b ∈ B, B.addConvolution C (c + b) ≤
      ∑ x ∈ B.image (a + ·) ∪ B.image (c + ·), min (S.addConvolution S x) t := by
  grw [← sum_image (s := B) (g := (a + ·)) (f := A.addConvolution B) (by simp),
    ← sum_image (s := B) (g := (c + ·)) (f := B.addConvolution C) (by simp),
    sum_le_sum_of_subset (f := A.addConvolution B) (subset_union_left (s₂ := B.image (c + ·))),
    sum_le_sum_of_subset (f := B.addConvolution C) (subset_union_right (s₁ := B.image (a + ·))),
    ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  exact addConvolution_add_le_min hA hB hC hAB hBC hAt hCt x

/-- For ordered parts `A`, `B`, `C` of `S` with `#A = t` and `#C = t`, there are `a ∈ A` and `c ∈ C`
such that the translates `a + B` and `c + B` carry all but
`2 * ∑ x ∈ S + S, min (r x) t - 4 * t * #B` of the sum of the truncated numbers of representations
`r x` in `S + S`. -/
lemma exists_sum_sdiff_image_add_le (ht : 0 < t) (hA : A ⊆ S) (hB : B ⊆ S) (hC : C ⊆ S)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b) (hBC : ∀ b ∈ B, ∀ c ∈ C, b < c) (hAt : #A = t)
    (hCt : #C = t) :
    ∃ a ∈ A, ∃ c ∈ C,
      ∑ x ∈ (S + S) \ (B.image (a + ·) ∪ B.image (c + ·)), min (S.addConvolution S x) t +
        4 * t * #B ≤ 2 * ∑ x ∈ S + S, min (S.addConvolution S x) t := by
  obtain ⟨a, ha, h₁⟩ := exists_two_mul_card_mul_card_le (card_pos.1 (hAt ▸ ht))
    (add_subset_add hA hB)
  obtain ⟨c, hc, h₂⟩ := exists_two_mul_card_mul_card_le (card_pos.1 (hCt ▸ ht))
    (add_subset_add hC hB)
  simp_rw [addConvolution_comm C B] at h₂
  rw [hAt] at h₁
  rw [hCt] at h₂
  have h₃ := sum_addConvolution_add_le_sum_union hA hB hC hAB hBC hAt.le hCt.le a c
  have h₄ := sum_le_sum fun x (_ : x ∈ S + S) ↦
    min_two_mul_addConvolution_add_le hA hB hC hAB hBC t x
  rw [sum_add_distrib] at h₄
  have h₅ := sum_sdiff (f := fun x ↦ min (S.addConvolution S x) t)
    (union_subset (image_subset_iff.2 fun b hb ↦ add_mem_add (hA ha) (hB hb))
      (image_subset_iff.2 fun b hb ↦ add_mem_add (hC hc) (hB hb)))
  exact ⟨a, ha, c, hc, by grind⟩

end PopularSums
