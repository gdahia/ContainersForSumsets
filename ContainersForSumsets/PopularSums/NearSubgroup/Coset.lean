/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.Convolution
public import Mathlib.SetTheory.Cardinal.Finite
import ContainersForSumsets.PopularSums.Convolution
import ContainersForSumsets.PopularSums.NearSubgroup.Subgroup
import ContainersForSumsets.PopularSums.NearSubgroup.Truncation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Rify
import Mathlib.Tactic.TypeStar

/-!
# A coset containing most sums

The second step of the proof of Proposition 3.1 of Mazur, *A structure theorem for sets of small
popular doubling*. Let `A` and `B` be finite sets with `#A = #B` and few popular sums, let `H` be
the subgroup of popular differences of `A`, and let `x₀` maximize the number of representations
`x = a + b` with `a ∈ A` and `b ∈ B`. Then `H` has at most `(1 + η) * #A` elements and more than
`(1 + η) / 2 * #A ^ 2` pairs `(a, b) ∈ A ×ˢ B` have their sum in `x₀ + H`.

## Main statements

* `PopularSums.exists_addSubgroup_lt_card`: the existence of the subgroup and the coset.
-/

public section

open Finset
open scoped Pointwise

namespace PopularSums

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A B S : Finset G} {t : ℕ} {η : ℝ} {x₀ : G}

/-- The number of representations of `x + x₀` is at least `#(A ∩ (x +ᵥ A))` minus the deficiency
`#A - A.addConvolution B x₀` of `x₀`. -/
private lemma card_inter_vadd_add_addConvolution_le (A B : Finset G) (x x₀ : G) :
    #(A ∩ (x +ᵥ A)) + A.addConvolution B x₀ ≤ #A + A.addConvolution B (x + x₀) := by
  rw [← card_inter_vadd_neg, ← card_inter_vadd_neg, ← vadd_vadd, inter_comm A (x +ᵥ A),
    ← card_vadd_finset x (A ∩ (x₀ +ᵥ -B)), vadd_finset_inter, ← card_vadd_finset x A]
  exact card_inter_add_card_inter_le _ _ _

/-- The size of `A ∩ (x +ᵥ A)` is at least the number of representations of `x + x₀` minus the
deficiency `#B - A.addConvolution B x₀` of `x₀`. -/
private lemma addConvolution_add_addConvolution_le (A B : Finset G) (x x₀ : G) :
    A.addConvolution B (x + x₀) + A.addConvolution B x₀ ≤ #B + #(A ∩ (x +ᵥ A)) := by
  rw [← card_inter_vadd_neg, ← card_inter_vadd_neg, ← vadd_vadd, inter_comm A (x +ᵥ x₀ +ᵥ -B),
    inter_comm A (x₀ +ᵥ -B), ← card_vadd_finset x ((x₀ +ᵥ -B) ∩ A), vadd_finset_inter,
    ← card_neg B, ← card_vadd_finset x₀ (-B), ← card_vadd_finset x (x₀ +ᵥ -B)]
  exact card_inter_add_card_inter_le _ _ _

private lemma one_add_mul_lt {N t η : ℝ} (hN : 0 < N) (hη : 0 < η) (hηt : η * N + t ≤ N / 2) :
    (1 + η) * t < N := by
  nlinarith [mul_pos hη hN, mul_pos (mul_pos hη hη) hN, mul_nonneg hη.le (sub_nonneg.2 hηt)]

private lemma le_sub_mul {N t m η : ℝ} (hN : 0 < N) (hη : 0 < η) (ht : 0 ≤ t)
    (hηt : η * N + t ≤ N / 2) (hm : N ≤ (1 + η) * m) : t ≤ m - η * N := by
  by_contra! h
  nlinarith [mul_pos hη hN, mul_pos (add_pos one_pos hη) (sub_pos.2 (by linarith : m < N / 2))]

private lemma mul_sub_pos {N k η : ℝ} (hN : 0 < N) (hη : 0 < η) (hk' : (1 + η) * k ≤ η * N) :
    0 < η * N - k := by
  by_contra! h
  nlinarith [mul_pos (mul_pos hη hη) hN, mul_nonneg (add_pos one_pos hη).le (sub_nonneg.2 h)]

private lemma mul_sub_lt {N t k η : ℝ} (hN : 0 < N) (hη : 0 < η) (hηt : η * N + t ≤ N / 2)
    (hηN : η * N ≤ N / 2) (hk : 0 ≤ k) (hk' : (1 + η) * k ≤ η * N) :
    (1 + η) / 2 * N * (N - 2 * t - 2 * k) < (N - (1 + η) * (2 * t + k)) * (N - k) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hηt)
    (by nlinarith : 0 ≤ (1 - η) * N + 2 * (η * N - (1 + η) * k)),
    pow_pos (mul_sub_pos hN hη hk') 2,
    mul_nonneg (mul_nonneg (sub_nonneg.2
      (le_of_mul_le_mul_right (by grind) hN : η ≤ 1 / 2)) (mul_pos hη hN).le) hk,
    mul_nonneg hη.le (sq_nonneg k)]

private lemma half_mul_sq_lt {N t k η c S M : ℝ} (hN : 0 < N) (hη : 0 < η) (ht : 0 ≤ t)
    (hηt : η * N + t ≤ N / 2) (hk : 0 ≤ k) (hk' : (1 + η) * k ≤ η * N)
    (h₁ : S + M = (2 * t + k) * c + N * N) (hM : M ≤ (1 + η) * N * (2 * t + k))
    (h₂ : S ≤ c * (N - k)) : (1 + η) / 2 * N ^ 2 < S := by
  have hw : 0 < N - 2 * t - 2 * k := by linarith [mul_sub_pos hN hη hk']
  have h₃ := mul_lt_mul_of_pos_left (mul_sub_lt hN hη hηt (by grind) hk hk') hN
  have h₄ : (N * N - (1 + η) * N * (2 * t + k)) * (N - k) ≤ S * (N - 2 * t - 2 * k) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ S - (N * N - (1 + η) * N * (2 * t + k)) -
      (2 * t + k) * c) hw.le, mul_nonneg (by linarith : 0 ≤ 2 * t + k)
      (by linarith : 0 ≤ c * (N - 2 * t - 2 * k) - (N * N - (1 + η) * N * (2 * t + k)))]
  refine lt_of_mul_lt_mul_right ?_ hw.le
  grind

/-- If no sum has more than `τ` representations, then the sum truncated at `τ` is `#A * #B`. -/
private lemma sum_min_addConvolution_eq_card_mul_card {τ : ℕ} (h : ∀ x, A.addConvolution B x ≤ τ) :
    ∑ x ∈ A + B, min (A.addConvolution B x) τ = #A * #B := by
  simp only [min_eq_left (h _)]
  exact sum_addConvolution_eq_card_mul_card Subset.rfl

/-- The largest number of representations is at least `#A / (1 + η)`. -/
private lemma card_le_one_add_mul_addConvolution (hA : A.Nonempty) (hAB : #A = #B) (ht : 0 < t)
    (hη : 0 < η) (hηt : η * #A + t ≤ #A / 2)
    (hM : (∑ x ∈ A + B, min (A.addConvolution B x) t : ℕ) ≤ (1 + η) * #A * t)
    (hx₀ : ∀ x, A.addConvolution B x ≤ A.addConvolution B x₀) :
    #A ≤ (1 + η) * A.addConvolution B x₀ := by
  have hN : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  have h₁ := cast_sum_min_addConvolution_le (τ := max t (A.addConvolution B x₀)) ht
    (le_max_left _ _) hM
  rw [sum_min_addConvolution_eq_card_mul_card fun x ↦ (hx₀ x).trans (le_max_right _ _),
    ← hAB] at h₁
  push_cast at h₁
  rcases le_total (t : ℝ) (A.addConvolution B x₀) with h | h
  · rw [max_eq_right h] at h₁
    exact le_of_mul_le_mul_left (h₁.trans_eq (by ring)) hN
  · rw [max_eq_left h] at h₁
    nlinarith [one_add_mul_lt hN hη hηt]

/-- A set of sums `x` with `(1 - η) * #A ≤ #(A ∩ ((x - x₀) +ᵥ A))` has at most `(1 + η) * #A`
elements. -/
private lemma cast_card_le_of_forall_one_sub_mul_le (hA : A.Nonempty) (hAB : #A = #B)
    (ht : 0 < t) (hη : 0 < η) (hηt : η * #A + t ≤ #A / 2)
    (hM : (∑ x ∈ A + B, min (A.addConvolution B x) t : ℕ) ≤ (1 + η) * #A * t)
    (hx₀ : ∀ x, A.addConvolution B x ≤ A.addConvolution B x₀)
    (hS : ∀ x ∈ S, (1 - η) * #A ≤ #(A ∩ ((x - x₀) +ᵥ A))) : #S ≤ (1 + η) * #A := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.2 ht
  have hτ := le_sub_mul (Nat.cast_pos.2 hA.card_pos) hη ht'.le hηt
    (card_le_one_add_mul_addConvolution hA hAB ht hη hηt hM hx₀)
  have hS' : ∀ x ∈ S, A.addConvolution B x₀ - η * #A ≤ A.addConvolution B x := by
    intro x hx
    have h := (Nat.cast_le (α := ℝ)).2 (card_inter_vadd_add_addConvolution_le A B (x - x₀) x₀)
    rw [sub_add_cancel] at h
    push_cast at h
    linarith [hS x hx]
  have h₁ := mul_card_le_sum_min (s := A + B) (ht'.le.trans hτ) (fun x hx ↦
    addConvolution_pos.1 (Nat.cast_pos.1 ((ht'.trans_le hτ).trans_le (hS' x hx)))) hS'
  exact le_of_mul_le_mul_left ((h₁.trans (sum_min_addConvolution_le ht hτ hM)).trans_eq
    (mul_comm _ _)) (ht'.trans_le hτ)

/-- A sum with at least `2 * t + (#A - A.addConvolution B x₀)` representations differs from `x₀` by
a popular difference of `A`. -/
private lemma two_mul_le_card_inter_sub_vadd_of_le (hAB : #A = #B) {x : G}
    (hx : 2 * t + (#A - A.addConvolution B x₀) ≤ A.addConvolution B x) :
    2 * t ≤ #(A ∩ ((x - x₀) +ᵥ A)) := by
  have h := addConvolution_add_addConvolution_le A B (x - x₀) x₀
  rw [sub_add_cancel] at h
  grind

/-- The sums with at least `2 * t + (#A - A.addConvolution B x₀)` representations account for more
than `(1 + η) / 2 * #A ^ 2` pairs. -/
private lemma half_mul_sq_lt_sum_addConvolution (hA : A.Nonempty) (hAB : #A = #B) (ht : 0 < t)
    (hη : 0 < η) (hηt : η * #A + t ≤ #A / 2)
    (hM : (∑ x ∈ A + B, min (A.addConvolution B x) t : ℕ) ≤ (1 + η) * #A * t)
    (hx₀ : ∀ x, A.addConvolution B x ≤ A.addConvolution B x₀) :
    (1 + η) / 2 * #A ^ 2 < (∑ x ∈ A + B with
      2 * t + (#A - A.addConvolution B x₀) ≤ A.addConvolution B x, A.addConvolution B x : ℕ) := by
  have hmA : A.addConvolution B x₀ ≤ #A := addConvolution_le_card_left
  have h₁ := sum_filter_le_add_sum_min (A + B) (A.addConvolution B)
    (2 * t + (#A - A.addConvolution B x₀))
  rw [sum_addConvolution_eq_card_mul_card Subset.rfl, ← hAB] at h₁
  have h₂ := cast_sum_min_addConvolution_le (τ := 2 * t + (#A - A.addConvolution B x₀)) ht
    (by grind) hM
  have h₃ := (sum_le_card_nsmul {x ∈ A + B | 2 * t + (#A - A.addConvolution B x₀) ≤
    A.addConvolution B x} _ _ fun x _ ↦ hx₀ x).trans_eq (smul_eq_mul _ _)
  rify [hmA] at h₁ h₂ h₃ ⊢
  refine half_mul_sq_lt (k := #A - A.addConvolution B x₀) (Nat.cast_pos.2 hA.card_pos) hη
    (Nat.cast_nonneg t) hηt (sub_nonneg.2 (Nat.cast_le.2 hmA)) ?_ h₁ h₂ ?_
  · grind [card_le_one_add_mul_addConvolution hA hAB ht hη hηt hM hx₀]
  · rwa [sub_sub_cancel]

/-- There are a finite subgroup `H` with at most `(1 + η) * #A` elements and a coset `x₀ + H` that
contains the sums of more than `(1 + η) / 2 * #A ^ 2` pairs in `A ×ˢ B`. -/
lemma exists_addSubgroup_lt_card (hA : A.Nonempty) (hAB : #A = #B) (ht : 0 < t) (hη : 0 < η)
    (hηt : η * #A + t ≤ #A / 2)
    (hM : (∑ x ∈ A + B, min (A.addConvolution B x) t : ℕ) ≤ (1 + η) * #A * t) :
    ∃ (H : AddSubgroup G) (x₀ : G), (H : Set G).Finite ∧ Nat.card H ≤ (1 + η) * #A ∧
      ∃ P ⊆ A ×ˢ B, (∀ a b, (a, b) ∈ P → a + b - x₀ ∈ H) ∧ (1 + η) / 2 * #A ^ 2 < #P := by
  obtain ⟨H, hfin, hH, hH'⟩ := exists_addSubgroup_forall_mem_iff hAB ht hη hηt hM
  obtain ⟨x₀, -, hx₀⟩ := exists_max_image (A + B) (A.addConvolution B)
    (hA.add (card_pos.1 (hAB ▸ hA.card_pos)))
  have hx₀' (x : G) : A.addConvolution B x ≤ A.addConvolution B x₀ := by
    by_cases hx : x ∈ A + B
    · exact hx₀ x hx
    · exact (addConvolution_eq_zero.2 hx).trans_le (Nat.zero_le _)
  refine ⟨H, x₀, hfin, ?_, (A ×ˢ B).filter fun (a, b) ↦ a + b ∈ {x ∈ A + B |
    2 * t + (#A - A.addConvolution B x₀) ≤ A.addConvolution B x}, filter_subset _ _, ?_, ?_⟩
  · rw [← SetLike.coe_sort_coe, Nat.card_eq_card_finite_toFinset hfin,
      ← card_image_of_injective _ (add_left_injective x₀)]
    refine cast_card_le_of_forall_one_sub_mul_le hA hAB ht hη hηt hM hx₀' ?_
    intro x hx
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hx
    rw [add_sub_cancel_right]
    exact hH' h (hfin.mem_toFinset.1 hh)
  · intro a b hab
    simp only [mem_filter] at hab
    obtain ⟨-, -, hab⟩ := hab
    exact (hH _).2 (two_mul_le_card_inter_sub_vadd_of_le hAB hab)
  · rw [card_filter_add_mem]
    exact half_mul_sq_lt_sum_addConvolution hA hAB ht hη hηt hM hx₀'

end PopularSums
