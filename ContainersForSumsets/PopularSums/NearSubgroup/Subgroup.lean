/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.Convolution
import ContainersForSumsets.PopularSums.Convolution
import ContainersForSumsets.PopularSums.NearSubgroup.Truncation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Rify
import Mathlib.Tactic.TypeStar

/-!
# The subgroup of popular differences

Lemma 3.2 of Mazur, *A structure theorem for sets of small popular doubling*. Let `A` and `B` be
finite subsets of an abelian group with `#A = #B`, let `t` be a positive integer and `0 < η` with
`η * #A + t ≤ #A / 2`, and suppose that the sum over `x ∈ A + B` of the minimum of `t` and the
number of pairs `(a, b) ∈ A ×ˢ B` with `a + b = x` is at most `(1 + η) * #A * t`. Then the set of
`h` with `2 * t ≤ #(A ∩ (h +ᵥ A))` is a finite subgroup, and `(1 - η) * #A ≤ #(A ∩ (h +ᵥ A))` for
each of its elements `h`.

## Main statements

* `PopularSums.exists_addSubgroup_forall_mem_iff`: Lemma 3.2 of Mazur.
-/

public section

open Finset
open scoped Pointwise

namespace PopularSums

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A B D E : Finset G} {t : ℕ} {η : ℝ}

/-- The triangle inequality for symmetric differences, in terms of intersections. -/
lemma card_inter_add_card_inter_le {α : Type*} [DecidableEq α] (U V W : Finset α) :
    #(U ∩ V) + #(U ∩ W) ≤ #U + #(V ∩ W) := by
  rw [← card_union_add_card_inter (U ∩ V) (U ∩ W)]
  exact add_le_add (card_le_card (union_subset inter_subset_left inter_subset_left))
    (card_le_card (by grind))

/-- The sets `A ∩ (-h +ᵥ A)` and `A ∩ (h +ᵥ A)` have the same size. -/
private lemma card_inter_neg_vadd (A : Finset G) (h : G) :
    #(A ∩ (-h +ᵥ A)) = #(A ∩ (h +ᵥ A)) := by
  rw [← card_vadd_finset h, vadd_finset_inter, vadd_neg_vadd, inter_comm]

/-- The triangle inequality for the translates `a +ᵥ B` and `(h + a) +ᵥ B` and a set `D`. -/
private lemma card_inter_vadd_add_card_inter_vadd_le (B D : Finset G) (a h : G) :
    #(D ∩ (a +ᵥ B)) + #(D ∩ ((h + a) +ᵥ B)) ≤ #D + #(B ∩ (h +ᵥ B)) := by
  grw [card_inter_add_card_inter_le, add_comm h a, ← vadd_vadd, ← vadd_finset_inter,
    card_vadd_finset]

/-- The sizes of `A ∩ (h₁ +ᵥ A)` and `A ∩ (h₂ +ᵥ A)` bound the size of `A ∩ ((h₂ - h₁) +ᵥ A)` from
below. -/
private lemma card_inter_vadd_add_card_inter_vadd_le_sub (A : Finset G) (h₁ h₂ : G) :
    #(A ∩ (h₁ +ᵥ A)) + #(A ∩ (h₂ +ᵥ A)) ≤ #A + #(A ∩ ((h₂ - h₁) +ᵥ A)) := by
  simpa using card_inter_vadd_add_card_inter_vadd_le A A h₁ (h₂ - h₁)

/-- The number of pairs in `A ×ˢ B` with sum in `D`, counted by the first coordinate. -/
private lemma sum_card_inter_vadd (A B D : Finset G) :
    ∑ a ∈ A, #(D ∩ (a +ᵥ B)) = ∑ x ∈ D, A.addConvolution B x := by
  simp_rw [← card_inter_vadd_neg, ← filter_mem_eq_inter, card_filter]
  rw [sum_comm]
  simp [← neg_vadd_mem_iff, mem_neg', add_comm]

/-- The pairs with first coordinate outside `E` contribute at most `(#A - #E) * #B`. -/
private lemma sum_card_inter_vadd_le (B D : Finset G) (hE : E ⊆ A) :
    ∑ a ∈ A, #(D ∩ (a +ᵥ B)) ≤ ∑ a ∈ E, #(D ∩ (a +ᵥ B)) + (#A - #E) * #B := by
  rw [← sum_sdiff hE, add_comm, ← card_sdiff_of_subset hE, ← smul_eq_mul]
  apply Nat.add_le_add_left
  apply sum_le_card_nsmul
  intro a _
  grw [inter_subset_right, card_vadd_finset]

/-- If `E` and `h +ᵥ E` are subsets of `A`, then twice the number of pairs in `A ×ˢ B` with sum in
`D` is at most `#E * (#D + #(B ∩ (h +ᵥ B))) + 2 * ((#A - #E) * #B)`. -/
private lemma two_mul_sum_addConvolution_le (B D : Finset G) {h : G} (hE : E ⊆ A)
    (hEh : h +ᵥ E ⊆ A) :
    2 * ∑ x ∈ D, A.addConvolution B x ≤
      #E * (#D + #(B ∩ (h +ᵥ B))) + 2 * ((#A - #E) * #B) := by
  have h₁ := sum_card_inter_vadd_le B D hE
  have h₂ := sum_card_inter_vadd_le B D hEh
  rw [sum_card_inter_vadd] at h₁ h₂
  rw [card_vadd_finset, ← image_vadd, sum_image (AddAction.injective h).injOn] at h₂
  have h₃ := sum_le_card_nsmul E _ _ fun a _ ↦ card_inter_vadd_add_card_inter_vadd_le B D a h
  rw [sum_add_distrib, smul_eq_mul] at h₃
  simp only [vadd_eq_add] at h₂
  grind

private lemma one_sub_mul_le {N t c ρ S M η : ℝ} (ht : 0 < t)
    (h₁ : 2 * S ≤ 2 * t * (c + ρ) + 2 * ((N - 2 * t) * N)) (h₂ : S + M = t * c + N * N)
    (h₃ : M ≤ (1 + η) * N * t) : (1 - η) * N ≤ ρ := by
  refine le_of_mul_le_mul_left ?_ ht
  grind

/-- If `2 * t ≤ #(A ∩ (h +ᵥ A))`, then `(1 - η) * #A ≤ #(B ∩ (h +ᵥ B))`. -/
private lemma one_sub_mul_card_le_card_inter_vadd (hAB : #A = #B) (ht : 0 < t)
    (hM : (∑ x ∈ A + B, min (A.addConvolution B x) t : ℕ) ≤ (1 + η) * #A * t) {h : G}
    (hh : 2 * t ≤ #(A ∩ (h +ᵥ A))) : (1 - η) * #A ≤ #(B ∩ (h +ᵥ B)) := by
  rw [← card_inter_neg_vadd] at hh
  obtain ⟨E, hE, hEt⟩ := exists_subset_card_eq hh
  have h₁ := two_mul_sum_addConvolution_le B {x ∈ A + B | t ≤ A.addConvolution B x} (h := h)
    (hE.trans inter_subset_left) (vadd_finset_subset_iff.2 (hE.trans inter_subset_right))
  have h₂ := sum_filter_le_add_sum_min (A + B) (A.addConvolution B) t
  rw [sum_addConvolution_eq_card_mul_card Subset.rfl, ← hAB] at h₂
  rw [hEt, ← hAB] at h₁
  rify [(hEt ▸ card_le_card (hE.trans inter_subset_left) : 2 * t ≤ #A)] at h₁ h₂
  exact one_sub_mul_le (Nat.cast_pos.2 ht) h₁ h₂ (mod_cast hM)

/-- If `2 * t ≤ #(A ∩ (h +ᵥ A))`, then `(1 - η) * #A ≤ #(A ∩ (h +ᵥ A))`. -/
private lemma one_sub_mul_card_le_card_inter_vadd_self (hAB : #A = #B) (ht : 0 < t) (hη : 0 < η)
    (hηt : η * #A + t ≤ #A / 2)
    (hM : (∑ x ∈ A + B, min (A.addConvolution B x) t : ℕ) ≤ (1 + η) * #A * t) {h : G}
    (hh : 2 * t ≤ #(A ∩ (h +ᵥ A))) : (1 - η) * #A ≤ #(A ∩ (h +ᵥ A)) := by
  have hB : 2 * t ≤ #(B ∩ (h +ᵥ B)) := by
    rify
    linarith [one_sub_mul_card_le_card_inter_vadd hAB ht hM hh,
      mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) #A)]
  rw [hAB]
  refine one_sub_mul_card_le_card_inter_vadd hAB.symm ht ?_ hB
  rwa [sum_min_addConvolution_comm, ← hAB]

/-- The set of `h` with `2 * t ≤ #(A ∩ (h +ᵥ A))` is closed under subtraction. -/
private lemma two_mul_le_card_inter_sub_vadd (hAB : #A = #B) (ht : 0 < t) (hη : 0 < η)
    (hηt : η * #A + t ≤ #A / 2)
    (hM : (∑ x ∈ A + B, min (A.addConvolution B x) t : ℕ) ≤ (1 + η) * #A * t)
    {h₁ h₂ : G} (hh₁ : 2 * t ≤ #(A ∩ (h₁ +ᵥ A))) (hh₂ : 2 * t ≤ #(A ∩ (h₂ +ᵥ A))) :
    2 * t ≤ #(A ∩ ((h₂ - h₁) +ᵥ A)) := by
  have h := card_inter_vadd_add_card_inter_vadd_le_sub A h₁ h₂
  rify at h ⊢
  linarith [one_sub_mul_card_le_card_inter_vadd_self hAB ht hη hηt hM hh₁,
    one_sub_mul_card_le_card_inter_vadd_self hAB ht hη hηt hM hh₂]

/-- If `A ∩ (h +ᵥ A)` is nonempty, then `h` is a difference of two elements of `A`. -/
private lemma mem_sub_of_card_inter_vadd_pos {h : G} (hh : 0 < #(A ∩ (h +ᵥ A))) : h ∈ A - A := by
  obtain ⟨a, ha⟩ := card_pos.1 hh
  obtain ⟨ha, ha'⟩ := mem_inter.1 ha
  obtain ⟨b, hb, rfl⟩ := mem_vadd_finset.1 ha'
  exact mem_sub.2 ⟨_, ha, b, hb, by simp⟩

/-- **Lemma 3.2 of Mazur**. The set of `h` with `2 * t ≤ #(A ∩ (h +ᵥ A))` is a finite subgroup, and
`(1 - η) * #A ≤ #(A ∩ (h +ᵥ A))` for each of its elements. -/
lemma exists_addSubgroup_forall_mem_iff (hAB : #A = #B) (ht : 0 < t) (hη : 0 < η)
    (hηt : η * #A + t ≤ #A / 2)
    (hM : (∑ x ∈ A + B, min (A.addConvolution B x) t : ℕ) ≤ (1 + η) * #A * t) :
    ∃ H : AddSubgroup G, (H : Set G).Finite ∧ (∀ h, h ∈ H ↔ 2 * t ≤ #(A ∩ (h +ᵥ A))) ∧
      ∀ h ∈ H, (1 - η) * #A ≤ #(A ∩ (h +ᵥ A)) := by
  have h₀ : 2 * t ≤ #A := by
    rify
    linarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) #A)]
  refine ⟨.ofSub {h | 2 * t ≤ #(A ∩ (h +ᵥ A))} ⟨0, by simpa using h₀⟩ fun x hx y hy ↦
    sub_eq_add_neg x y ▸ two_mul_le_card_inter_sub_vadd hAB ht hη hηt hM hy hx, ?_,
    fun h ↦ Iff.rfl, fun h hh ↦ one_sub_mul_card_le_card_inter_vadd_self hAB ht hη hηt hM hh⟩
  exact (A - A).finite_toSet.subset fun h hh ↦
    mem_sub_of_card_inter_vadd_pos (lt_of_lt_of_le (by grind) hh)

end PopularSums
