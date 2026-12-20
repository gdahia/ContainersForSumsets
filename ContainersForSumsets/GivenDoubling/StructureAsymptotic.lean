/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.GivenDoubling.Constants
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ContainersForSumsets.GivenDoubling.CountAsymptotic.ErrorTerm
import ContainersForSumsets.GivenDoubling.Structure
import ContainersForSumsets.Sumset.Numerics
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset

/-!
# The typical structure of a set with a given doubling, asymptotically

Theorem 1.2 of Campos, *On the number of sets with a given doubling constant*. The paper states it
for `K = o(s / (log n) ^ 3)`. Here, if `0 < δ`, `2 ≤ K` and `Structure.C δ * K * log n ^ 3 ≤ s`,
then all but a proportion `δ` of the sets `J ⊆ Icc 1 n` with `#J = s` and `#(J + J) ≤ K * s` are
contained, up to at most `δ * s` elements, in an arithmetic progression with at most
`(1 + δ) * (K * s / 2)` terms.

The constant is `2 ^ 120 + (2 ^ 18 / δ) ^ 6 + 16 / δ ^ 2`. The first term gives the hypothesis of
Theorem 5.1, the second makes the parameters of Theorem 5.1 at most `δ * s` and
`(1 + δ) * (K * s / 2)`, and the third makes its proportion `exp (-x)` at most `δ`.

## Main statements

* `GivenDoubling.card_filter_not_exists_progression_le_mul`: Theorem 1.2.
-/

public section

open Finset Real
open scoped Pointwise

namespace GivenDoubling

/-- The constant with which the library proves Theorem 1.2. -/
noncomputable def Structure.C (δ : ℝ) : ℝ :=
  2 ^ 120 + (2 ^ 18 / δ) ^ 6 + 16 / δ ^ 2

/-- The constant `Structure.C δ` is at most the constant `C δ` of `Challenge.lean`. -/
theorem Structure.C_le_C {δ : ℝ} (hδ : 0 < δ) : Structure.C δ ≤ GivenDoubling.C δ := by
  have hm : 0 < min δ 1 := lt_min hδ one_pos
  rw [Structure.C, GivenDoubling.C, div_pow, (by norm_num : ((2 : ℝ) ^ 18) ^ 6 = 2 ^ 108)]
  grw [div_pow_le_div_min_pow (a := 2 ^ 108) hδ (by norm_num) (min_le_left δ 1)
      (by norm_num : 6 ≤ 18),
    div_pow_le_div_min_pow (a := 16) hδ (by norm_num) (min_le_left δ 1) (by norm_num : 2 ≤ 18),
    le_div_self (a := 2 ^ 120) (by norm_num) (by positivity)
      (pow_le_one₀ hm.le (min_le_right δ 1))]
  rw [← add_div, ← add_div]
  gcongr
  norm_num

/-- If `1 / δ ≤ x`, then `exp (-x) ≤ δ`. -/
private lemma exp_neg_le_of_one_div_le {δ x : ℝ} (hδ : 0 < δ) (h : 1 / δ ≤ x) :
    exp (-x) ≤ δ := by
  rw [exp_neg, inv_le_comm₀ (exp_pos x) hδ, ← one_div]
  grind [add_one_le_exp x]

/-- If `2 ^ 18 / δ * x ≤ s`, then `2 ^ 15 * x ≤ δ * s`. -/
private lemma two_pow_mul_le_of_div_mul_le {δ x s : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x)
    (h : 2 ^ 18 / δ * x ≤ s) : 2 ^ 15 * x ≤ δ * s := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h
  linarith

/-- If `2 ^ 18 / δ * x ≤ s`, then `K * s / 2 + 2 ^ 17 * (K * x) ≤ (1 + δ) * (K * s / 2)`. -/
private lemma half_add_two_pow_mul_le {δ K x s : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (h : 2 ^ 18 / δ * x ≤ s) : K * s / 2 + 2 ^ 17 * (K * x) ≤ (1 + δ) * (K * s / 2) := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h
  linarith [mul_le_mul_of_nonneg_left h hK]

/-- A set of integers with at most one element is almost in a progression. -/
private lemma almostInProgression_of_card_le_one {J : Finset ℤ} {τ ℓ : ℝ} (hJ : #J ≤ 1)
    (hτ : 0 ≤ τ) (hℓ : #J ≤ ℓ) : AlmostInProgression J τ ℓ := by
  obtain ⟨a, ha⟩ := card_le_one_iff_subset_singleton.1 hJ
  refine ⟨∅, empty_subset _, by simpa, a, 0, #J, hℓ, ?_⟩
  intro x hx
  rw [sdiff_empty] at hx
  simpa [mem_vadd_finset, mem_smul, mem_singleton.1 (ha hx)] using ⟨0, card_pos.2 ⟨x, hx⟩⟩

/-- Theorem 1.2 when `n ≤ 1`. Every set is almost in a progression. -/
private lemma almostInProgression_of_mem_powersetCard {δ K : ℝ} {n s : ℕ} {J : Finset ℤ}
    (hδ : 0 < δ) (hK : 2 ≤ K) (hn : n ≤ 1) (hJ : J ∈ (Icc (1 : ℤ) n).powersetCard s) :
    AlmostInProgression J (δ * s) ((1 + δ) * (K * s / 2)) := by
  obtain ⟨hJn, rfl⟩ := mem_powersetCard.1 hJ
  refine almostInProgression_of_card_le_one (by grw [hJn]; simpa using hn) (by positivity) ?_
  nlinarith [mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) #J), Nat.cast_nonneg (α := ℝ) #J]

open Classical in
/-- Theorem 1.2 when `2 ≤ n`, for a constant `C` that is at least each of the three terms of
`Structure.C δ`. -/
private lemma card_not_almostInProgression_le_of_two_le {δ K C : ℝ} {n s : ℕ} (hδ : 0 < δ)
    (hn : 2 ≤ n) (hK : 2 ≤ K) (hC₁ : 2 ^ 120 ≤ C) (hC₂ : (2 ^ 18 / δ) ^ 6 ≤ C)
    (hC₃ : 16 / δ ^ 2 ≤ C) (hs : C * K * log n ^ 3 ≤ s) :
    #{J ∈ (Icc (1 : ℤ) n).powersetCard s | #(J + J) ≤ K * s ∧
        ¬AlmostInProgression J (δ * s) ((1 + δ) * (K * s / 2))} ≤
      δ * #{J ∈ (Icc (1 : ℤ) n).powersetCard s | #(J + J) ≤ K * s} := by
  have hL := SumsetContainers.half_le_log_natCast hn
  have hK₀ : 0 ≤ K := by linarith
  have hx := mul_rpow_mul_rpow_mul_sqrt_le (c := 2 ^ 18 / δ) hK₀ (Nat.cast_nonneg s)
    (by linarith) (mul_mul_pow_le_of_le hK₀ (by linarith) hC₂ hs)
  have hs' := div_four_le_of_mul_mul_pow_le (by linarith) hK hL hs
  grw [← exp_neg_le_of_one_div_le hδ (one_div_le_rpow_mul_rpow_mul_sqrt hδ (K := K) (s := s)
    (L := log n) (by linarith) (by linarith) (by linarith)
      (by linarith [(by ring : 16 / δ ^ 2 = 4 * (4 / δ ^ 2))])),
    ← card_not_almostInProgression_le hK (mul_mul_pow_le_of_le hK₀ (by linarith) hC₁ hs)]
  gcongr with J
  intro h
  refine h.mono (two_pow_mul_le_of_div_mul_le hδ (by positivity) hx) ?_
  rw [rpow_seven_sixths hK₀, mul_assoc K, mul_assoc K]
  exact half_add_two_pow_mul_le hδ hK₀ hx

open Classical in
/-- Theorem 1.2 for the predicate `AlmostInProgression`. -/
private lemma card_not_almostInProgression_le_mul {n s : ℕ} {δ K : ℝ} (hδ : 0 < δ)
    (hK : 2 ≤ K)
    (hs : Structure.C δ * K * log n ^ 3 ≤ s) :
    #{J ∈ (Icc (1 : ℤ) n).powersetCard s | #(J + J) ≤ K * s ∧
        ¬AlmostInProgression J (δ * s) ((1 + δ) * (K * s / 2))} ≤
      δ * #{J ∈ (Icc (1 : ℤ) n).powersetCard s | #(J + J) ≤ K * s} := by
  have h₁ : 0 ≤ (2 ^ 18 / δ) ^ 6 := by positivity
  have h₂ : 0 ≤ 16 / δ ^ 2 := by positivity
  obtain hn | hn := le_or_gt n 1
  · rw [filter_eq_empty_iff.2 ?_, card_empty, Nat.cast_zero]
    · positivity
    · rintro J hJ ⟨-, h⟩
      exact h (almostInProgression_of_mem_powersetCard hδ hK hn hJ)
  · rw [Structure.C] at hs
    exact card_not_almostInProgression_le_of_two_le hδ hn hK (by linarith) (by linarith)
      (by linarith) hs

open Classical in
/-- **Theorem 1.2**. Let `0 < δ`, `2 ≤ K` and `Structure.C δ * K * log n ^ 3 ≤ s`. Among the sets
`J ⊆ Icc 1 n` with `#J = s` and `#(J + J) ≤ K * s`, the number of those for which no `T ⊆ J` with
`#T ≤ δ * s` leaves `J \ T` inside an arithmetic progression with at most `(1 + δ) * (K * s / 2)`
terms is at most `δ` times the number of all of them. -/
theorem card_filter_not_exists_progression_le_mul {n s : ℕ} {δ K : ℝ} (hδ : 0 < δ) (hK : 2 ≤ K)
    (hs : Structure.C δ * K * log n ^ 3 ≤ s) :
    #{J ∈ (Icc (1 : ℤ) n).powersetCard s | #(J + J) ≤ K * s ∧
        ¬∃ T ⊆ J, #T ≤ δ * s ∧ ∃ (a d : ℤ) (L : ℕ), L ≤ (1 + δ) * (K * s / 2) ∧
          J \ T ⊆ a +ᵥ range L • {d}} ≤
      δ * #{J ∈ (Icc (1 : ℤ) n).powersetCard s | #(J + J) ≤ K * s} := by
  convert card_not_almostInProgression_le_mul hδ hK hs using 4
  rfl

end GivenDoubling
