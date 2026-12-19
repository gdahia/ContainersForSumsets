/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.Convolution
import ContainersForSumsets.PopularSums.NearProgression.Unwrap
import ContainersForSumsets.PopularSums.NearProgression.Wrap
import ContainersForSumsets.PopularSums.NearSubgroup
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Sets of integers with few popular sums are close to progressions

Theorem 1.1 of Mazur, *A structure theorem for sets of small popular doubling*. Let `S` be a finite
set of integers, `t` a positive integer and `0 ≤ δ` with `δ * #S + 5 * t ≤ #S / 4`. If the sum over
`x` of the minimum of `t` and the number of pairs `(a, b) ∈ S ×ˢ S` with `a + b = x` is at most
`(2 + δ) * #S * t`, then an arithmetic progression of length at most `(1 + 2 * δ) * #S + 6 * t`
contains all but at most `5 * t / 2` elements of `S`.

The proof wraps `S` around a cyclic group `ZMod n` (`exists_image_intCast_sum_min_le`), applies
Proposition 3.1 of the same paper to the image, and unwraps the resulting coset into a progression
of integers (`exists_progression_card_sdiff_add_le`).

## Main statements

* `PopularSums.exists_progression_of_sum_min_addConvolution_le`: Theorem 1.1 of Mazur.
-/

public section

open Finset
open scoped Pointwise

namespace PopularSums

/-- The symmetric case of Proposition 3.1 of Mazur. If `#A < M`, `M + t ≤ 3 * #A / 2` and the sum
over `x` of the minimum of `t` and the number of representations `x = a + a'` with `a, a' ∈ A` is at
most `M * t`, then all but at most `t / 2` elements of `A` lie in a coset of a subgroup with at most
`M` elements. -/
private lemma exists_addSubgroup_two_mul_card_le {G : Type*} [AddCommGroup G]
    [DecidableEq G] {A : Finset G} {t : ℕ} {M : ℝ} (hA : A.Nonempty) (ht : 0 < t)
    (hM : #A < M) (hMt : M + t ≤ 3 * #A / 2)
    (h : (∑ x ∈ A + A, min (A.addConvolution A x) t : ℕ) ≤ M * t) :
    ∃ (H : AddSubgroup G) (x : G), (H : Set G).Finite ∧ Nat.card H ≤ M ∧
      ∃ A' ⊆ A, 2 * #A' ≤ t ∧ ∀ a ∈ A \ A', a - x ∈ H := by
  have hη : (1 + (M / #A - 1)) * #A = M := by grind
  obtain ⟨H, x, y, hfin, hcard, A', hA', B', hB', hle, hx, hy⟩ :=
    exists_addSubgroup_card_filter_add_le (η := M / #A - 1) hA rfl ht
      (by rwa [sub_pos, lt_div_iff₀ (Nat.cast_pos.2 hA.card_pos), one_mul]) (by grind)
      (by rwa [hη])
  rw [hη] at hcard
  obtain h' | h' := le_total #A' #B'
  · exact ⟨H, x, hfin, hcard, A', hA', by grind, hx⟩
  · exact ⟨H, y, hfin, hcard, B', hB', by grind, hy⟩

private lemma two_mul_le_of_mul_add_le {N t : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hN : δ * N + 5 * t ≤ N / 4) : 2 * t ≤ N := by
  rw [← Nat.cast_le (α := ℝ)]
  grind [mul_nonneg hδ (Nat.cast_nonneg N)]

private lemma cast_lt_mul_add_of_le {N N' t : ℕ} {δ : ℝ} (ht : 0 < t) (hδ : 0 ≤ δ)
    (hN' : N' ≤ N) : N' < (1 + 2 * δ) * N + 6 * t := by
  grind [mul_nonneg hδ (Nat.cast_nonneg N), (Nat.cast_le (α := ℝ)).2 hN',
    (Nat.cast_pos (α := ℝ)).2 ht]

private lemma mul_add_add_le_of_lt {N N' t : ℕ} {δ : ℝ} (hN : δ * N + 5 * t ≤ N / 4)
    (hN' : N < N' + 2 * t) : (1 + 2 * δ) * N + 6 * t + t ≤ 3 * N' / 2 := by
  have h : (N : ℝ) + 1 ≤ N' + 2 * t := mod_cast hN'
  grind

private lemma cast_le_mul_of_add_le {N t σ σ' : ℕ} {δ : ℝ}
    (h : σ ≤ (2 + δ) * N * t) (hσ : σ' + 3 * t * N ≤ 2 * σ + 6 * t ^ 2) :
    σ' ≤ ((1 + 2 * δ) * N + 6 * t) * t := by
  have h' : (σ' : ℝ) + 3 * t * N ≤ 2 * σ + 6 * t ^ 2 := mod_cast hσ
  grind

/-- **Theorem 1.1 of Mazur**. If `δ * #S + 5 * t ≤ #S / 4` and the sum over `x` of the minimum of
`t` and the number of representations `x = a + b` with `a, b ∈ S` is at most `(2 + δ) * #S * t`,
then all but at most `5 * t / 2` elements of `S` lie in a progression with first term `a`, common
difference `d` and length `L ≤ (1 + 2 * δ) * #S + 6 * t`. -/
theorem exists_progression_of_sum_min_addConvolution_le {S : Finset ℤ} {t : ℕ} {δ : ℝ} (ht : 0 < t)
    (hδ : 0 ≤ δ) (hS : δ * #S + 5 * t ≤ #S / 4)
    (h : (∑ x ∈ S + S, min (S.addConvolution S x) t : ℕ) ≤ (2 + δ) * #S * t) :
    ∃ (a d : ℤ) (L : ℕ), L ≤ (1 + 2 * δ) * #S + 6 * t ∧
      2 * #(S \ (range L).image fun i : ℕ ↦ a + i * d) ≤ 5 * t := by
  have hN := two_mul_le_of_mul_add_le hδ hS
  obtain ⟨a₀, n, S₀, hn, hS₀, hI, hlt, hsum⟩ := exists_image_intCast_sum_min_le ht hN
  have : NeZero n := ⟨hn⟩
  have hcard : #(S₀.image ((↑) : ℤ → ZMod n)) = #S₀ :=
    card_image_of_injOn ((injOn_intCast_Ico a₀ n).mono (coe_subset.2 hI))
  obtain ⟨H, x, -, hH, A', -, hA', hcos⟩ := exists_addSubgroup_two_mul_card_le
    (A := S₀.image ((↑) : ℤ → ZMod n)) (M := (1 + 2 * δ) * #S + 6 * t)
    ((card_pos.1 (by grind)).image _) ht
    (hcard ▸ cast_lt_mul_add_of_le ht hδ (card_le_card hS₀))
    (hcard ▸ mul_add_add_le_of_lt hS hlt) (cast_le_mul_of_add_le h hsum)
  obtain ⟨a, d, L, hL, hcount⟩ := exists_progression_card_sdiff_add_le hS₀ hI H x hcos
  exact ⟨a, d, L, (Nat.cast_le.2 hL).trans hH, by grind⟩

end PopularSums
