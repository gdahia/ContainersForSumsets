/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Additive.Convolution
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Defs
import ContainersForSumsets.PopularSums.NearProgression.Endpoints
import ContainersForSumsets.PopularSums.NearProgression.Parts
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Wrapping a set of integers with few popular sums around a cyclic group

Proposition 2.1 of Mazur, *A structure theorem for sets of small popular doubling*. Let `S` be a
finite set of integers with at least `2 * t` elements and write `r x` for the number of
representations of `x` as a sum of two elements of `S`. There are an integer `a`, a positive integer
`n` and a subset `S₀` of `S` in the interval `Ico a (a + n)` that misses fewer than `2 * t` elements
of `S`, such that the sum of `min (r' y) t` over `y` is at most
`2 * ∑ x ∈ S + S, min (r x) t - 3 * t * #S + 6 * t ^ 2`, where `r' y` is the number of
representations of `y` as a sum of two elements of the image of `S₀` in `ZMod n`.

The first part of the file bounds the truncated numbers of representations in the image of a set
under an additive map. The second part applies it to the reduction modulo `c - a`, where `a` and `c`
are the endpoints chosen in `exists_sum_sdiff_image_add_le`.

## Main statements

* `PopularSums.exists_image_intCast_sum_min_le`: Proposition 2.1 of Mazur.
-/

public section

open Finset
open scoped Pointwise

namespace PopularSums

section Image

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
  {φ : G → H} {S S₀ V W : Finset G}

/-- The number of representations of `y` as a sum of two elements of the image of `S₀ ⊆ S` under an
additive map is at most the number of representations in `S + S` of the preimages of `y`. -/
private lemma addConvolution_image_le (hφ : ∀ u v, φ (u + v) = φ u + φ v) (hS : S₀ ⊆ S) (y : H) :
    (S₀.image φ).addConvolution (S₀.image φ) y ≤
      ∑ x ∈ S + S with φ x = y, S.addConvolution S x := by
  have h : ((S₀.image φ ×ˢ S₀.image φ).filter fun (a, b) ↦ a + b = y) ⊆
      ((S ×ˢ S).filter fun (u, v) ↦ φ (u + v) = y).image (Prod.map φ φ) := by
    rintro ⟨_, _⟩ hq
    simp only [mem_filter, mem_product, mem_image] at hq
    obtain ⟨⟨⟨u, hu, rfl⟩, v, hv, rfl⟩, hq⟩ := hq
    exact mem_image.2 ⟨(u, v), by simp [hS hu, hS hv, hφ, hq], rfl⟩
  grw [← card_add_eq, h, card_image_le]
  rw [card_eq_sum_card_fiberwise (f := fun ((u, v) : G × G) ↦ u + v)
    (t := {x ∈ S + S | φ x = y})]
  · apply sum_le_sum
    intro x _
    exact card_le_card (filter_subset_filter _ (filter_subset _ _))
  · rintro ⟨u, v⟩ hp
    rw [mem_coe, mem_filter, mem_product] at hp
    obtain ⟨⟨hu, hv⟩, hp⟩ := hp
    exact mem_filter.2 ⟨add_mem_add hu hv, hp⟩

/-- Truncation at `t` is subadditive. -/
private lemma min_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) (t : ℕ) :
    min (∑ i ∈ s, f i) t ≤ ∑ i ∈ s, min (f i) t := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [sum_cons, sum_cons]
    grind

private lemma min_addConvolution_image_le (hφ : ∀ u v, φ (u + v) = φ u + φ v) (hS : S₀ ⊆ S)
    (hW : W.image φ ⊆ V.image φ) (t : ℕ) (y : H) :
    min ((S₀.image φ).addConvolution (S₀.image φ) y) t ≤ (if y ∈ V.image φ then t else 0) +
      ∑ x ∈ (S + S) \ W with φ x = y, min (S.addConvolution S x) t := by
  by_cases hy : y ∈ V.image φ
  · simp only [hy, ↓reduceIte]
    exact (min_le_right _ _).trans (Nat.le_add_right _ _)
  · simp only [hy, ↓reduceIte, zero_add]
    grw [addConvolution_image_le hφ hS y, min_sum_le]
    apply sum_le_sum_of_subset
    intro x hx
    obtain ⟨hxS, rfl⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨mem_sdiff.2 ⟨hxS, fun hxW ↦ hy (hW (mem_image_of_mem φ hxW))⟩, rfl⟩

/-- Let `φ` be an additive map and `S₀ ⊆ S`. If the image of `W` is contained in the image of `V`,
then the sum of the truncated numbers of representations in `S₀.image φ + S₀.image φ` is at most
`t * #V` plus the sum of the truncated numbers of representations in `S + S` outside `W`. -/
private lemma sum_min_addConvolution_image_le (hφ : ∀ u v, φ (u + v) = φ u + φ v)
    (hS : S₀ ⊆ S) (hW : W.image φ ⊆ V.image φ) (t : ℕ) :
    ∑ y ∈ S₀.image φ + S₀.image φ, min ((S₀.image φ).addConvolution (S₀.image φ) y) t ≤
      t * #V + ∑ x ∈ (S + S) \ W, min (S.addConvolution S x) t := by
  grw [sum_le_sum_of_subset (subset_union_left (s₂ := ((S + S) \ W).image φ)),
    sum_le_sum fun y _ ↦ min_addConvolution_image_le hφ hS hW t y, sum_add_distrib, sum_ite_mem,
    sum_const, smul_eq_mul,
    sum_fiberwise_of_maps_to fun x hx ↦ mem_union_right _ (mem_image_of_mem φ hx), mul_comm,
    inter_subset_right, card_image_le]

end Image

variable {S B : Finset ℤ} {a c : ℤ}

private lemma image_intCast_union_subset (hac : a < c) (B : Finset ℤ) :
    (B.image (a + ·) ∪ B.image (c + ·)).image ((↑) : ℤ → ZMod (c - a).toNat) ⊆
      (B.image (a + ·)).image ((↑) : ℤ → ZMod (c - a).toNat) := by
  rw [image_union, union_subset_iff, image_image, image_image]
  refine ⟨subset_rfl, image_subset_iff.2 ?_⟩
  intro b hb
  refine mem_image.2 ⟨b, hb, ?_⟩
  rw [Function.comp_apply, Function.comp_apply, ZMod.intCast_eq_intCast_iff_dvd_sub,
    Int.toNat_of_nonneg (by grind), add_sub_add_right_eq_sub]

private lemma card_lt_card_filter_add (hB : B ⊆ S) (ha : a ∈ S) (hac : a < c)
    (haB : ∀ b ∈ B, a < b) (hBc : ∀ b ∈ B, b < c) : #B < #{x ∈ S | a ≤ x ∧ x < c} := by
  rw [← Nat.add_one_le_iff, ← card_insert_of_notMem fun h ↦ (haB a h).false]
  exact card_le_card fun x hx ↦ by grind

/-- **Proposition 2.1 of Mazur**. A finite set `S` of integers with at least `2 * t` elements has a
subset `S₀` in an interval `Ico a (a + n)` that misses fewer than `2 * t` elements of `S` and whose
image in `ZMod n` has few popular sums when `S` has few popular sums. -/
lemma exists_image_intCast_sum_min_le {t : ℕ} (ht : 0 < t) (hS : 2 * t ≤ #S) :
    ∃ (a : ℤ) (n : ℕ) (S₀ : Finset ℤ), n ≠ 0 ∧ S₀ ⊆ S ∧ S₀ ⊆ Ico a (a + n) ∧
      #S < #S₀ + 2 * t ∧
      ∑ y ∈ S₀.image ((↑) : ℤ → ZMod n) + S₀.image ((↑) : ℤ → ZMod n),
        min ((S₀.image ((↑) : ℤ → ZMod n)).addConvolution (S₀.image ((↑) : ℤ → ZMod n)) y) t +
          3 * t * #S ≤ 2 * ∑ x ∈ S + S, min (S.addConvolution S x) t + 6 * t ^ 2 := by
  obtain ⟨A, B, C, hA, hB, hC, hAt, hBt, hCt, hAB, hBC, hAC⟩ := exists_ordered_parts S hS
  obtain ⟨a, ha, c, hc, h⟩ := exists_sum_sdiff_image_add_le ht hA hB hC hAB hBC hAt hCt
  have hac := hAC a ha c hc
  have hlt := card_lt_card_filter_add hB (hA ha) hac (hAB a ha) fun b hb ↦ hBC b hb c hc
  have hsum := sum_min_addConvolution_image_le (φ := ((↑) : ℤ → ZMod (c - a).toNat))
    Int.cast_add (filter_subset (fun x ↦ a ≤ x ∧ x < c) S) (image_intCast_union_subset hac B) t
  rw [card_image_of_injective _ (add_right_injective a)] at hsum
  refine ⟨a, (c - a).toNat, {x ∈ S | a ≤ x ∧ x < c}, by grind, filter_subset _ _, ?_, by grind,
    ?_⟩
  · intro x hx
    obtain ⟨-, hax, hxc⟩ := mem_filter.1 hx
    rw [mem_Ico, Int.toNat_of_nonneg (by grind)]
    exact ⟨hax, by grind⟩
  · rw [← hBt]
    grind

end PopularSums
