/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ContainersForSumsets.GivenDoubling.Count.Choose
import ContainersForSumsets.GivenDoubling.Count.Container
import ContainersForSumsets.GivenDoubling.Count.Parameters
import ContainersForSumsets.GivenDoubling.CountAsymptotic.ErrorTerm
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# The number of sets with a given doubling

Theorem 4.1 of Campos, *On the number of sets with a given doubling constant*. Let `Y` be a finite
subset of an abelian group, `s` a natural number and `2 ≤ K` with `2 ^ 36 * K * log #Y ^ 3 < s`.
Write `x` for `K ^ (1 / 6) * s ^ (5 / 6) * √(log #Y)`. The number of sets `J ⊆ Y` with `#J = s` and
`#(J + J) ≤ K * s` is at most `exp (2 ^ 9 * lambda K s * x) * ⌊(K * s + β) / 2⌋₊.choose s`, where
`β` bounds the size of every finite subgroup with at most `K * s + 2 ^ 6 * (K * x)` elements.

When `#Y < 2` or `#Y < s` there is at most one such set. Otherwise the container theorem with
`ε = 2 ^ 4 * x / s` bounds the number of sets by `exp (2 ^ 8 * x)` times
`⌊(1 + 2 * ε) * ((K * s + β) / 2)⌋₊.choose s`, and the two estimates for ratios of binomial
coefficients give the bounds with `log s` and with `K / (K - 2)` in place of `lambda K s`.

## Main definitions

* `GivenDoubling.lambda`: the factor `min (K / (K - 2)) (log s)` in the exponent.

## Main statements

* `GivenDoubling.card_filter_le_exp_mul_choose`: Theorem 4.1.
-/

public section

open Finset Real
open scoped Pointwise

namespace GivenDoubling

/-- The factor `min (K / (K - 2)) (log s)` of Theorem 4.1. For `K ≤ 2` it is `log s`, which is the
value of the minimum at `K = 2`, where `K / (K - 2)` is infinite in the paper. -/
noncomputable def lambda (K : ℝ) (s : ℕ) : ℝ :=
  if 2 < K then min (K / (K - 2)) (log s) else log s

/-- If `#Y ≤ 1` or `#Y < s`, then `Y` has at most one subset with `s` elements, so at most
`E * N.choose s` of them for `1 ≤ E` and `s ≤ N`. -/
lemma card_filter_powersetCard_le_mul_choose {α : Type*} {Y : Finset α} {s N : ℕ} {E : ℝ}
    (p : Finset α → Prop) [DecidablePred p] (hE : 1 ≤ E) (hN : s ≤ N) (hY : #Y ≤ 1 ∨ #Y < s) :
    #{J ∈ Y.powersetCard s | p J} ≤ E * N.choose s := by
  have h : #{J ∈ Y.powersetCard s | p J} ≤ 1 := by
    grw [card_filter_le, card_powersetCard]
    obtain hY | hY := hY
    · grw [Nat.choose_le_middle]
      simp [Nat.div_eq_of_lt (by grind : #Y < 2)]
    · simp [Nat.choose_eq_zero_of_lt hY]
  grw [h, ← hE, ← Nat.succ_le_of_lt (Nat.choose_pos hN)]
  simp

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The bound from the container theorem with `ε = 2 ^ 4 * x / s`, where `x` is the error term
`K ^ (1 / 6) * s ^ (5 / 6) * √(log #Y)`. -/
private lemma card_le_exp_mul_choose_floor (Y : Finset G) {s β : ℕ} {K : ℝ} (hK : 2 ≤ K)
    (hs : 2 ^ 36 * K * log #Y ^ 3 < s)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite →
      Nat.card H ≤ K * s + 2 ^ 6 * (K ^ (7 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log #Y)) →
      Nat.card H ≤ β) (hY : 2 ≤ #Y) (hsY : s ≤ #Y) :
    #{J ∈ Y.powersetCard s | #(J + J) ≤ K * s} ≤
      exp (2 ^ 8 * (K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log #Y))) *
        ⌊(1 + 2 * (2 ^ 4 * (K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log #Y)) / s)) *
          ((K * s + β) / 2)⌋₊.choose s := by
  have hs0 : (0 : ℝ) < s := by linarith [two_pow_le_natCast_of_lt hK hY hs]
  have hL := two_le_log_natCast_of_le hK hY hsY hs
  have hx := one_le_rpow_mul_rpow_mul_sqrt_log hK hY hsY hs
  grw [card_le_exp_mul_choose_floor_of_containers Y s (β := β) (by positivity)
    (two_pow_mul_rpow_mul_rpow_mul_sqrt_log_div_lt hK hY hsY hs) hL
    (two_le_two_pow_mul_div_mul hx hs0 hK) ?_]
  · gcongr exp ?_ * _
    exact two_pow_div_sq_mul_sqrt_mul_rpow_le (by linarith) hs0 (by linarith) (by linarith)
      (rpow_mul_rpow_mul_sqrt_pow_six (by linarith) hs0.le (by linarith))
      (Nat.floor_le (by positivity))
  · intro H hH hHc
    apply hβ H hH
    grw [hHc, one_add_four_mul_mul_eq hs0, rpow_seven_sixths (by linarith), mul_assoc K,
      mul_assoc K]

/-- Theorem 4.1 with `log s` in place of `lambda K s`. -/
private lemma card_le_exp_log_mul_choose (Y : Finset G) {s β : ℕ} {K : ℝ} (hK : 2 ≤ K)
    (hs : 2 ^ 36 * K * log #Y ^ 3 < s)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite →
      Nat.card H ≤ K * s + 2 ^ 6 * (K ^ (7 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log #Y)) →
      Nat.card H ≤ β) :
    #{J ∈ Y.powersetCard s | #(J + J) ≤ K * s} ≤
      exp (2 ^ 9 * log s * (K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log #Y))) *
        ⌊(K * s + β) / 2⌋₊.choose s := by
  obtain h | ⟨hY, hsY⟩ : (#Y ≤ 1 ∨ #Y < s) ∨ 2 ≤ #Y ∧ s ≤ #Y := by grind
  · exact card_filter_powersetCard_le_mul_choose _ (one_le_exp (by positivity))
      (le_floor_mul_add_div_two hK s β) h
  have hs0 : (0 : ℝ) < s := lt_of_le_of_lt (by positivity) hs
  grw [card_le_exp_mul_choose_floor Y hK hs hβ hY hsY, choose_floor_le_exp_log_mul_choose_floor
    (by linarith [mul_le_mul_of_nonneg_right hK hs0.le, (β.cast_nonneg : (0 : ℝ) ≤ β)])
    (by positivity)]
  rw [← mul_assoc, ← exp_add]
  gcongr
  exact two_pow_mul_add_mul_one_add_le (one_le_rpow_mul_rpow_mul_sqrt_log hK hY hsY hs) hs0
    (two_pow_mul_rpow_mul_rpow_mul_sqrt_log_div_lt hK hY hsY hs)
    (by linarith [two_le_log_natCast_of_lt hK hY hs])

/-- Theorem 4.1 with `K / (K - 2)` in place of `lambda K s`. -/
lemma card_le_exp_div_mul_choose (Y : Finset G) {s β : ℕ} {K : ℝ} (hK : 2 < K)
    (hs : 2 ^ 36 * K * log #Y ^ 3 < s)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite →
      Nat.card H ≤ K * s + 2 ^ 6 * (K ^ (7 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log #Y)) →
      Nat.card H ≤ β) :
    #{J ∈ Y.powersetCard s | #(J + J) ≤ K * s} ≤
      exp (2 ^ 9 * (K / (K - 2)) * (K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log #Y))) *
        ⌊(K * s + β) / 2⌋₊.choose s := by
  obtain h | ⟨hY, hsY⟩ : (#Y ≤ 1 ∨ #Y < s) ∨ 2 ≤ #Y ∧ s ≤ #Y := by grind
  · exact card_filter_powersetCard_le_mul_choose _ (one_le_exp (by positivity))
      (le_floor_mul_add_div_two hK.le s β) h
  have hs0 : (0 : ℝ) < s := lt_of_le_of_lt (by positivity) hs
  grw [card_le_exp_mul_choose_floor Y hK.le hs hβ hY hsY,
    choose_floor_le_exp_div_mul_choose_floor
      (by linarith [mul_pos (sub_pos.2 hK) hs0, (β.cast_nonneg : (0 : ℝ) ≤ β)]) (by positivity)]
  rw [← mul_assoc, ← exp_add]
  gcongr
  exact two_pow_mul_add_mul_div_le (one_le_rpow_mul_rpow_mul_sqrt_log hK.le hY hsY hs) hs0 hK
    (Nat.cast_nonneg β)

/-- **Theorem 4.1**. Let `Y` be a finite subset of an abelian group and `2 ≤ K` with
`2 ^ 36 * K * log #Y ^ 3 < s`. Write `x` for `K ^ (1 / 6) * s ^ (5 / 6) * √(log #Y)`, and let `β`
bound the size of every finite subgroup with at most `K * s + 2 ^ 6 * (K * x)` elements. Then at
most `exp (2 ^ 9 * lambda K s * x) * ⌊(K * s + β) / 2⌋₊.choose s` sets `J ⊆ Y` with `#J = s` have
`#(J + J) ≤ K * s`. -/
theorem card_filter_le_exp_mul_choose (Y : Finset G) {s β : ℕ} {K : ℝ} (hK : 2 ≤ K)
    (hs : 2 ^ 36 * K * log #Y ^ 3 < s)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite →
      Nat.card H ≤ K * s + 2 ^ 6 * (K ^ (7 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log #Y)) →
      Nat.card H ≤ β) :
    #{J ∈ Y.powersetCard s | #(J + J) ≤ K * s} ≤
      exp (2 ^ 9 * lambda K s * (K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log #Y))) *
        ⌊(K * s + β) / 2⌋₊.choose s := by
  by_cases hK' : 2 < K
  · obtain h | h := min_choice (K / (K - 2)) (log s) <;> simp only [lambda, hK', ↓reduceIte, h]
    · exact card_le_exp_div_mul_choose Y hK' hs hβ
    · exact card_le_exp_log_mul_choose Y hK hs hβ
  · simp only [lambda, hK', ↓reduceIte]
    exact card_le_exp_log_mul_choose Y hK hs hβ

end GivenDoubling
