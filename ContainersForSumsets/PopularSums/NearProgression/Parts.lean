/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.Additive.Convolution
import ContainersForSumsets.PopularSums.Convolution
import Mathlib.Algebra.Ring.Nat
import Mathlib.Tactic.Bound.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Three ordered parts of a finite set of integers

A finite set `S` of integers with at least `2 * t` elements splits into the set `A` of its `t`
smallest elements, the set `C` of its `t` largest elements and the set `B` of the remaining ones.
Every element of `A + B` is less than every element of `B + C`, so no integer has both a
representation as a sum in `A + B` and one in `B + C`. This file compares the numbers of these
representations with the number of representations in `S + S`.

## Main statements

* `PopularSums.exists_ordered_parts`: the existence of the three parts.
* `PopularSums.min_two_mul_addConvolution_add_le`: the comparison for truncations of twice the
  numbers of representations.
* `PopularSums.addConvolution_add_le_min`: the comparison for the numbers of representations.
-/

public section

open Finset
open scoped Pointwise

namespace PopularSums

section LinearOrder

variable {α : Type*} [LinearOrder α]

/-- A finite set `S` in a linear order has, for each `k ≤ #S`, a subset with `k` elements that are
less than all the other elements of `S`. -/
private lemma exists_subset_card_eq_forall_lt (S : Finset α) {k : ℕ} (hk : k ≤ #S) :
    ∃ A ⊆ S, #A = k ∧ ∀ a ∈ A, ∀ b ∈ S \ A, a < b := by
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨A, hAS, hA, hlt⟩ := ih (by grind)
    have hne : (S \ A).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hAS]
      grind
    have hmin := (S \ A).min'_mem hne
    refine ⟨insert ((S \ A).min' hne) A, by grind, by grind, ?_⟩
    intro a ha b hb
    have hle := (S \ A).min'_le b (by grind)
    grind

/-- A finite set `S` in a linear order with at least `2 * t` elements splits into sets `A`, `B` and
`C` with `#A = t` and `#C = t` such that the elements of `A` are less than those of `B`, which are
less than those of `C`. -/
lemma exists_ordered_parts (S : Finset α) {t : ℕ} (ht : 2 * t ≤ #S) :
    ∃ A B C : Finset α, A ⊆ S ∧ B ⊆ S ∧ C ⊆ S ∧ #A = t ∧ #B + 2 * t = #S ∧ #C = t ∧
      (∀ a ∈ A, ∀ b ∈ B, a < b) ∧ (∀ b ∈ B, ∀ c ∈ C, b < c) ∧ ∀ a ∈ A, ∀ c ∈ C, a < c := by
  obtain ⟨D, hDS, hD, hDC⟩ := exists_subset_card_eq_forall_lt S (k := #S - t) (by grind)
  obtain ⟨A, hAD, hA, hAB⟩ := exists_subset_card_eq_forall_lt D (k := t) (by grind)
  refine ⟨A, D \ A, S \ D, hAD.trans hDS, sdiff_subset.trans hDS, sdiff_subset, hA, ?_, ?_, hAB,
    fun b hb c hc ↦ hDC b (sdiff_subset hb) c hc, fun a ha c hc ↦ hDC a (hAD ha) c hc⟩
  · rw [card_sdiff_of_subset hAD]
    grind
  · rw [card_sdiff_of_subset hDS]
    grind

end LinearOrder

section AddCommGroup

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- If `A` and `B` are disjoint subsets of `S`, then each `x` has at least twice as many
representations as a sum of two elements of `S` as representations `x = a + b` with `a ∈ A` and
`b ∈ B`. -/
private lemma two_mul_addConvolution_le_of_disjoint {S A B : Finset G} (hA : A ⊆ S)
    (hB : B ⊆ S) (hAB : Disjoint A B) (x : G) :
    2 * A.addConvolution B x ≤ S.addConvolution S x := by
  rw [two_mul]
  nth_rw 2 [addConvolution_comm]
  rw [← card_add_eq, ← card_add_eq, ← card_add_eq, ← card_union_of_disjoint]
  · exact card_le_card (union_subset (filter_subset_filter _ (product_subset_product hA hB))
      (filter_subset_filter _ (product_subset_product hB hA)))
  · simp only [disjoint_left, mem_filter, mem_product]
    grind [disjoint_left]

end AddCommGroup

variable {S A B C : Finset ℤ}

private lemma two_mul_addConvolution_le (hA : A ⊆ S) (hB : B ⊆ S)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b) (x : ℤ) :
    2 * A.addConvolution B x ≤ S.addConvolution S x :=
  two_mul_addConvolution_le_of_disjoint hA hB
    (disjoint_left.2 fun a ha hb ↦ (hAB a ha a hb).false) x

/-- If the elements of `A` are less than those of `B`, which are less than those of `C`, then no
integer is both in `A + B` and in `B + C`. -/
private lemma addConvolution_eq_zero_or (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b < c) (x : ℤ) :
    A.addConvolution B x = 0 ∨ B.addConvolution C x = 0 := by
  simp only [addConvolution_eq_zero, mem_add]
  by_contra! h
  obtain ⟨⟨a, ha, b, hb, rfl⟩, b', hb', c, hc, h⟩ := h
  grind

/-- For ordered parts `A`, `B`, `C` of `S`, the truncations at `t` of twice the numbers of
representations in `A + B` and in `B + C` add up to at most the truncation at `t` of the number of
representations in `S + S`. -/
lemma min_two_mul_addConvolution_add_le (hA : A ⊆ S) (hB : B ⊆ S) (hC : C ⊆ S)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b) (hBC : ∀ b ∈ B, ∀ c ∈ C, b < c) (t : ℕ) (x : ℤ) :
    min (2 * A.addConvolution B x) t + min (2 * B.addConvolution C x) t ≤
      min (S.addConvolution S x) t := by
  obtain h | h := addConvolution_eq_zero_or hAB hBC x <;>
    grind [two_mul_addConvolution_le hA hB hAB x, two_mul_addConvolution_le hB hC hBC x]

/-- For ordered parts `A`, `B`, `C` of `S` with `A` and `C` of size at most `t`, the numbers of
representations in `A + B` and in `B + C` add up to at most the truncation at `t` of the number of
representations in `S + S`. -/
lemma addConvolution_add_le_min (hA : A ⊆ S) (hB : B ⊆ S) (hC : C ⊆ S)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b) (hBC : ∀ b ∈ B, ∀ c ∈ C, b < c) {t : ℕ} (hAt : #A ≤ t)
    (hCt : #C ≤ t) (x : ℤ) :
    A.addConvolution B x + B.addConvolution C x ≤ min (S.addConvolution S x) t := by
  obtain h | h := addConvolution_eq_zero_or hAB hBC x <;>
    grind [two_mul_addConvolution_le hA hB hAB x, two_mul_addConvolution_le hB hC hBC x,
      addConvolution_le_card_left (A := A) (B := B) (x := x),
      addConvolution_le_card_right (A := B) (B := C) (x := x)]

end PopularSums
