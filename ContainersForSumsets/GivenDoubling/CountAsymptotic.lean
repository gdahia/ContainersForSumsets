/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.GivenDoubling.Constants
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ContainersForSumsets.GivenDoubling.Count
import ContainersForSumsets.GivenDoubling.Count.Choose
import ContainersForSumsets.GivenDoubling.CountAsymptotic.ChooseRatio
import ContainersForSumsets.GivenDoubling.CountAsymptotic.ErrorTerm
import ContainersForSumsets.GivenDoubling.CountAsymptotic.Numerics
import ContainersForSumsets.PopularSums.MissingSums
import ContainersForSumsets.Sumset.Numerics
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# The number of sets with a given doubling, asymptotically

Theorems 1.1 and 1.3 of Campos, *On the number of sets with a given doubling constant*. The paper
states them for `K = o(s / (log n) ^ 3)` with a factor `2 ^ o(s)`. Here the bound holds with the
factor `2 ^ (δ * s)` whenever `2 ≤ K` and `Count.C δ * K * log n ^ 3 ≤ s`.

The factor `K / (K - 2)` in the exponent of Theorem 4.1 is not bounded for `K` close to `2`. The
proof of Theorem 1.3 therefore applies Theorem 4.1 with `K + θ ^ 2` in place of `K`, where
`θ = min δ 1 / 32`. A set with `#(J + J) ≤ K * s` also has `#(J + J) ≤ (K + θ ^ 2) * s`, the factor
`(K + θ ^ 2) / (K + θ ^ 2 - 2)` is at most `3 / θ ^ 2`, and replacing `K` by `K + θ ^ 2` in the
binomial coefficient costs a factor of at most `exp (3 * θ * s)`.

Theorem 1.1 follows from the same bound with `β = 1`, because the only finite subgroup of `ℤ` is
the trivial one, and from a comparison of `⌊(K * s + 1) / 2⌋₊.choose s` with
`⌊K * s / 2⌋₊.choose s`.

## Main statements

* `GivenDoubling.card_filter_le_two_pow_mul_choose_int`: Theorem 1.1, for sets of integers.
* `GivenDoubling.card_filter_le_two_pow_mul_choose`: Theorem 1.3, for abelian groups.
-/

public section

open Finset Real
open scoped Pointwise

namespace GivenDoubling

/-- The constant with which the library proves Theorems 1.1 and 1.3. With `θ = min δ 1 / 32` it is
`2 ^ 38 + 2 * (2 ^ 9 / θ ^ 3) ^ 6 + 8 / θ ^ 2 + 2 ^ 7 / δ ^ 2`. -/
noncomputable def Count.C (δ : ℝ) : ℝ :=
  2 ^ 38 + 2 * (2 ^ 9 / (min δ 1 / 32) ^ 3) ^ 6 + 8 / (min δ 1 / 32) ^ 2 + 2 ^ 7 / δ ^ 2

/-- The constant `Count.C δ` is at most the constant `C δ` of `Challenge.lean`. -/
theorem Count.C_le_C {δ : ℝ} (hδ : 0 < δ) : Count.C δ ≤ GivenDoubling.C δ := by
  have hm : 0 < min δ 1 := lt_min hδ one_pos
  rw [Count.C, GivenDoubling.C, (by field_simp; ring : 2 * (2 ^ 9 / (min δ 1 / 32) ^ 3) ^ 6 =
    2 ^ 145 / min δ 1 ^ 18), (by field_simp; ring : 8 / (min δ 1 / 32) ^ 2 = 2 ^ 13 / min δ 1 ^ 2)]
  grw [div_pow_le_div_min_pow (a := 2 ^ 13) hδ (by norm_num) le_rfl (by norm_num : 2 ≤ 18),
    div_pow_le_div_min_pow (a := 2 ^ 7) hδ (by norm_num) (min_le_left δ 1) (by norm_num : 2 ≤ 18),
    le_div_self (a := 2 ^ 38) (by norm_num) (by positivity)
      (pow_le_one₀ hm.le (min_le_right δ 1))]
  rw [← add_div, ← add_div, ← add_div]
  gcongr
  norm_num

section AddCommGroup

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Theorem 4.1 applied with `K + θ ^ 2` in place of `K`. -/
private lemma card_le_exp_mul_choose_floor_add_sq {θ K : ℝ} {s β : ℕ} (Y : Finset G)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hK : 2 ≤ K) (hY : 2 ≤ #Y)
    (hs : 2 ^ 37 * (K + θ ^ 2) * log #Y ^ 3 ≤ s)
    (hs' : (2 ^ 9 / θ ^ 3) ^ 6 * (K + θ ^ 2) * log #Y ^ 3 ≤ s)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite →
      Nat.card H ≤ (1 + 16 * θ) * (K * s) → Nat.card H ≤ β) :
    #{J ∈ Y.powersetCard s | #(J + J) ≤ K * s} ≤
      exp (3 * θ * s) * ⌊((K + θ ^ 2) * s + β) / 2⌋₊.choose s := by
  have hL := SumsetContainers.half_le_log_natCast hY
  have hx := mul_rpow_mul_rpow_mul_sqrt_le (by positivity) (Nat.cast_nonneg s) (by linarith) hs'
  grw [← two_pow_mul_div_sub_mul_le hθ hθ' (by linarith : 2 + θ ^ 2 ≤ K + θ ^ 2) (by positivity) hx,
    ← card_le_exp_div_mul_choose Y (by linarith [pow_pos hθ 2]) ?_ ?_]
  · gcongr
    exact le_add_of_nonneg_right (sq_nonneg θ)
  · linarith [(by positivity : 0 < (K + θ ^ 2) * log #Y ^ 3)]
  · intro H hH hH'
    apply hβ H hH
    grw [hH', rpow_seven_sixths (by positivity), mul_assoc (K + θ ^ 2), mul_assoc (K + θ ^ 2)]
    exact add_sq_mul_add_two_pow_mul_le hθ hθ' hK (Nat.cast_nonneg s) hx

/-- Theorem 1.3 with `16 * θ ≤ δ` and an explicit constant. -/
private lemma card_le_two_rpow_mul_choose_of_le {θ δ K : ℝ} {s β : ℕ} (Y : Finset G)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hθδ : 16 * θ ≤ δ) (hK : 2 ≤ K)
    (hs : (2 ^ 38 + 2 * (2 ^ 9 / θ ^ 3) ^ 6 + 8 / θ ^ 2) * K * log #Y ^ 3 ≤ s)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite →
      Nat.card H ≤ (1 + δ) * (K * s) → Nat.card H ≤ β) :
    #{J ∈ Y.powersetCard s | #(J + J) ≤ K * s} ≤
      (2 : ℝ) ^ (δ * s) * ⌊(K * s + β) / 2⌋₊.choose s := by
  obtain hY | hY := le_or_gt #Y 1
  · exact card_filter_powersetCard_le_mul_choose _
      (one_le_rpow one_le_two (mul_nonneg (by linarith) (Nat.cast_nonneg s)))
      (le_floor_mul_add_div_two hK s β) (.inl hY)
  have hL := SumsetContainers.half_le_log_natCast hY
  have hC : 0 ≤ (2 ^ 9 / θ ^ 3) ^ 6 := by positivity
  have hC' : 0 ≤ 8 / θ ^ 2 := by positivity
  grw [card_le_exp_mul_choose_floor_add_sq Y (β := β) hθ hθ' hK hY
    (mul_add_sq_mul_pow_le hθ.le hθ' hK (by norm_num) (by linarith) (by linarith) hs)
    (mul_add_sq_mul_pow_le hθ.le hθ' hK hC (by linarith) (by linarith) hs) ?_,
    natCast_choose_floor_le_exp_mul_choose_floor hθ hθ' hK
      (two_le_sq_mul_of_div_four_le hθ (by linarith) (div_four_le_of_mul_mul_pow_le (by positivity)
        hK hL hs))]
  · rw [← mul_assoc]
    grw [exp_mul_exp_le_two_rpow (by positivity), hθδ]
    norm_num
  · intro H hH hH'
    exact hβ H hH (by grw [hH', hθδ])

/-- **Theorem 1.3**. Let `Y` be a finite subset of an abelian group, `0 < δ`, `2 ≤ K` and
`Count.C δ * K * log #Y ^ 3 ≤ s`, and let `β` bound the size of every finite subgroup with at most
`(1 + δ) * (K * s)` elements. Then at most `2 ^ (δ * s) * ⌊(K * s + β) / 2⌋₊.choose s` sets `J ⊆ Y`
with `#J = s` have `#(J + J) ≤ K * s`. -/
theorem card_filter_le_two_pow_mul_choose (Y : Finset G) {s β : ℕ} {δ K : ℝ} (hδ : 0 < δ)
    (hK : 2 ≤ K) (hs : Count.C δ * K * log #Y ^ 3 ≤ s)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite →
      Nat.card H ≤ (1 + δ) * (K * s) → Nat.card H ≤ β) :
    #{J ∈ Y.powersetCard s | #(J + J) ≤ K * s} ≤
      (2 : ℝ) ^ (δ * s) * ⌊(K * s + β) / 2⌋₊.choose s := by
  refine card_le_two_rpow_mul_choose_of_le Y (θ := min δ 1 / 32) (by positivity)
    (by linarith [min_le_right δ 1]) (by linarith [min_le_left δ 1]) hK ?_ hβ
  exact mul_mul_pow_le_of_le (by linarith) (log_natCast_nonneg _)
    (le_add_of_nonneg_right (by positivity)) hs

end AddCommGroup

/-- Theorem 1.1 when `2 ≤ #Y`, from the bound of Theorem 1.3 with `δ / 2` and `β = 1`. -/
private lemma card_le_two_rpow_mul_choose_int_of_two_le {δ C K : ℝ} {s : ℕ} (Y : Finset ℤ)
    (hδ : 0 < δ) (hC : 0 < C) (hY : 2 ≤ #Y) (hK : 2 ≤ K)
    (hs : (C + 2 ^ 7 / δ ^ 2) * K * log #Y ^ 3 ≤ s)
    (h : #{J ∈ Y.powersetCard s | #(J + J) ≤ K * s} ≤
      (2 : ℝ) ^ (δ / 2 * s) * ⌊(K * s + 1) / 2⌋₊.choose s) :
    #{J ∈ Y.powersetCard s | #(J + J) ≤ K * s} ≤
      (2 : ℝ) ^ (δ * s) * ⌊K * s / 2⌋₊.choose s := by
  grw [h, natCast_choose_floor_add_one_le hK s, add_one_le_two_rpow hδ hC.le
    (div_four_le_of_mul_mul_pow_le (by positivity) hK (SumsetContainers.half_le_log_natCast hY) hs)]
  rw [← mul_assoc, ← rpow_add two_pos, ← add_mul, add_halves]

/-- **Theorem 1.1**. Let `Y` be a finite set of integers, `0 < δ`, `2 ≤ K` and
`Count.C δ * K * log #Y ^ 3 ≤ s`. Then at most `2 ^ (δ * s) * ⌊K * s / 2⌋₊.choose s` sets `J ⊆ Y`
with `#J = s` have `#(J + J) ≤ K * s`. -/
theorem card_filter_le_two_pow_mul_choose_int (Y : Finset ℤ) {s : ℕ} {δ K : ℝ} (hδ : 0 < δ)
    (hK : 2 ≤ K) (hs : Count.C δ * K * log #Y ^ 3 ≤ s) :
    #{J ∈ Y.powersetCard s | #(J + J) ≤ K * s} ≤
      (2 : ℝ) ^ (δ * s) * ⌊K * s / 2⌋₊.choose s := by
  obtain hY | hY := le_or_gt #Y 1
  · exact card_filter_powersetCard_le_mul_choose _ (one_le_rpow one_le_two (by positivity))
      (le_floor_mul_div_two hK s) (.inl hY)
  have h := card_le_two_rpow_mul_choose_of_le Y (β := 1) (θ := min δ 1 / 32) (by positivity)
    (by linarith [min_le_right δ 1]) (by linarith [min_le_left δ 1] : _ ≤ δ / 2) hK
    (mul_mul_pow_le_of_le (by linarith) (log_natCast_nonneg _)
      (le_add_of_nonneg_right (by positivity)) hs)
    fun _ hH _ ↦ Int.natCard_addSubgroup_le_one_of_finite hH
  rw [Nat.cast_one] at h
  exact card_le_two_rpow_mul_choose_int_of_two_le Y hδ (by positivity) hY hK hs h

end GivenDoubling
