/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ContainersForSumsets.Constants
import ContainersForSumsets.GivenDoubling.Count
import ContainersForSumsets.GivenDoubling.Count.Choose
import ContainersForSumsets.GivenDoubling.CountAsymptotic.ChooseRatio
import ContainersForSumsets.GivenDoubling.CountAsymptotic.ErrorTerm
import ContainersForSumsets.GivenDoubling.CountAsymptotic.Numerics
import ContainersForSumsets.PopularSums.MissingSums
import ContainersForSumsets.Sumset.Numerics
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity.Finset

/-!
# The number of sets with a given doubling, asymptotically

Theorems 1.1 and 1.3 of Campos, *On the number of sets with a given doubling constant*. The
paper states them for $K = o(s / (\log n)^3)$ with a factor $2^{o(s)}$. Here the bound holds with
the factor $2^{\delta s}$ whenever $2 \le K$ and $C K (\log n)^3 \le s$, for the explicit constant
$C = C(\delta)$ of `Count.C`.

The factor $K / (K - 2)$ in the exponent of Theorem 4.1 is not bounded for $K$ close to $2$.
The proof of Theorem 1.3 therefore applies Theorem 4.1 with $K + \theta^2$ in place of $K$, where
$\theta = \min(\delta, 1) / 32$. A set with $|J + J| \le K s$ also has
$|J + J| \le (K + \theta^2) s$, the factor $(K + \theta^2) / (K + \theta^2 - 2)$ is at most
$3 / \theta^2$, and replacing $K$ by $K + \theta^2$ in the binomial coefficient costs a factor of
at most $e^{3 \theta s}$.

Theorem 1.1 follows from the same bound with $\beta = 1$, because the only finite subgroup of
$\mathbb{Z}$ is the trivial one, and from a comparison of the binomial coefficients of
$\lfloor (K s + 1) / 2 \rfloor$ and $\lfloor K s / 2 \rfloor$.
-/

public section

open Finset Real
open scoped Pointwise

namespace GivenDoubling

section AddCommGroup

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Theorem 4.1 applied with $K + \theta^2$ in place of $K$. -/
private lemma card_le_exp_mul_choose_floor_add_sq {θ K : ℝ} {s β : ℕ} (Y : Finset G)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hK : 2 ≤ K) (hY : 2 ≤ #Y)
    (hs : 2 ^ 37 * (K + θ ^ 2) * log #Y ^ 3 ≤ s)
    (hs' : (2 ^ 9 / θ ^ 3) ^ 6 * (K + θ ^ 2) * log #Y ^ 3 ≤ s)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite →
      (Nat.card H : ℝ) ≤ (1 + 16 * θ) * (K * s) → Nat.card H ≤ β) :
    (#{J ∈ Y.powersetCard s | (#(J + J) : ℝ) ≤ K * s} : ℝ) ≤
      exp (3 * θ * s) * (⌊((K + θ ^ 2) * s + β) / 2⌋₊.choose s : ℝ) := by
  have hL := SumsetContainers.half_le_log_natCast hY
  have hx := mul_rpow_mul_rpow_mul_sqrt_le (by positivity) (Nat.cast_nonneg s) (by grind) hs'
  refine (Nat.cast_le.2 (card_le_card (monotone_filter_right _ ?_))).trans
    ((card_le_exp_div_mul_choose (K := K + θ ^ 2) (β := β) Y (by grind [pow_pos hθ 2]) ?_
      ?_).trans ?_)
  · intro J _ hJ
    exact hJ.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg θ))
      (Nat.cast_nonneg s))
  · grind [(by positivity : 0 < (K + θ ^ 2) * log #Y ^ 3)]
  · intro H hH hH'
    refine hβ H hH (hH'.trans ?_)
    rw [rpow_seven_sixths (by positivity), mul_assoc (K + θ ^ 2), mul_assoc (K + θ ^ 2)]
    exact add_sq_mul_add_two_pow_mul_le hθ hθ' hK (Nat.cast_nonneg s) hx
  · gcongr exp ?_ * _
    exact two_pow_mul_div_sub_mul_le hθ hθ' (by grind) (by positivity) hx

/-- Theorem 1.3 with $\delta \ge 16 \theta$ and an explicit constant. -/
private lemma card_le_two_rpow_mul_choose_of_le {θ δ K : ℝ} {s β : ℕ} (Y : Finset G)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hθδ : 16 * θ ≤ δ) (hK : 2 ≤ K)
    (hs : (2 ^ 38 + 2 * (2 ^ 9 / θ ^ 3) ^ 6 + 8 / θ ^ 2) * K * log #Y ^ 3 ≤ s)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite →
      (Nat.card H : ℝ) ≤ (1 + δ) * (K * s) → Nat.card H ≤ β) :
    (#{J ∈ Y.powersetCard s | (#(J + J) : ℝ) ≤ K * s} : ℝ) ≤
      2 ^ (δ * s) * (⌊(K * s + β) / 2⌋₊.choose s : ℝ) := by
  obtain hY | hY := le_or_gt #Y 1
  · exact card_filter_powersetCard_le_mul_choose _
      (one_le_rpow one_le_two (mul_nonneg (by grind) (Nat.cast_nonneg s)))
      (le_floor_mul_add_div_two hK s β) (.inl hY)
  have hL := SumsetContainers.half_le_log_natCast hY
  have hC : 0 ≤ (2 ^ 9 / θ ^ 3) ^ 6 := by positivity
  have hC' : 0 ≤ 8 / θ ^ 2 := by positivity
  refine (card_le_exp_mul_choose_floor_add_sq Y (β := β) hθ hθ' hK hY
    (mul_add_sq_mul_pow_le hθ.le hθ' hK (by norm_num) (by grind) (by grind) hs)
    (mul_add_sq_mul_pow_le hθ.le hθ' hK hC (by grind) (by grind) hs) ?_).trans ?_
  · intro H hH hH'
    exact hβ H hH (hH'.trans (by gcongr))
  grw [natCast_choose_floor_le_exp_mul_choose_floor hθ hθ' hK
    (two_le_sq_mul_of_div_four_le hθ (by grind) (div_four_le_of_mul_mul_pow_le (by positivity)
      hK hL hs))]
  rw [← mul_assoc]
  gcongr
  grw [exp_mul_exp_le_two_rpow (by positivity), hθδ]
  norm_num

/-- **Theorem 1.3**. Let $Y$ be a finite subset of an abelian group, $\delta > 0$, $2 \le K$ and
$C K (\log |Y|)^3 \le s$ with $C = C(\delta)$ (`Count.C`), and let $\beta$ bound the size of every
finite subgroup with at most $(1 + \delta) K s$ elements. Then the number of sets $J \subseteq Y$
with $|J| = s$ and $|J + J| \le K s$ is at most
$2^{\delta s} \binom{\lfloor (K s + \beta) / 2 \rfloor}{s}$. -/
theorem card_filter_le_two_pow_mul_choose (Y : Finset G) {s β : ℕ} {δ K : ℝ} (hδ : 0 < δ)
    (hK : 2 ≤ K) (hs : Count.C δ * K * log #Y ^ 3 ≤ s)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite →
      (Nat.card H : ℝ) ≤ (1 + δ) * (K * s) → Nat.card H ≤ β) :
    (#{J ∈ Y.powersetCard s | (#(J + J) : ℝ) ≤ K * s} : ℝ) ≤
      2 ^ (δ * s) * (⌊(K * s + β) / 2⌋₊.choose s : ℝ) := by
  refine card_le_two_rpow_mul_choose_of_le Y (θ := min δ 1 / 32) (by positivity)
    (by grind [min_le_right δ 1]) (by grind [min_le_left δ 1]) hK ?_ hβ
  exact mul_mul_pow_le_of_le (by grind) (log_natCast_nonneg _)
    (le_add_of_nonneg_right (by positivity)) hs

end AddCommGroup

/-- Theorem 1.1 when $|Y| \ge 2$, from the bound of Theorem 1.3 with $\delta / 2$ and
$\beta = 1$. -/
private lemma card_le_two_rpow_mul_choose_int_of_two_le {δ C K : ℝ} {s : ℕ} (Y : Finset ℤ)
    (hδ : 0 < δ) (hC : 0 < C) (hY : 2 ≤ #Y) (hK : 2 ≤ K)
    (hs : (C + 2 ^ 7 / δ ^ 2) * K * log #Y ^ 3 ≤ s)
    (h : (#{J ∈ Y.powersetCard s | (#(J + J) : ℝ) ≤ K * s} : ℝ) ≤
      2 ^ (δ / 2 * s) * (⌊(K * s + 1) / 2⌋₊.choose s : ℝ)) :
    (#{J ∈ Y.powersetCard s | (#(J + J) : ℝ) ≤ K * s} : ℝ) ≤
      2 ^ (δ * s) * (⌊K * s / 2⌋₊.choose s : ℝ) := by
  refine h.trans ?_
  grw [natCast_choose_floor_add_one_le hK s, add_one_le_two_rpow hδ hC.le
    (div_four_le_of_mul_mul_pow_le (by positivity) hK (SumsetContainers.half_le_log_natCast hY) hs)]
  rw [← mul_assoc, ← rpow_add two_pos, ← add_mul, add_halves]

/-- **Theorem 1.1**. Let $Y$ be a finite set of integers, $\delta > 0$, $2 \le K$ and
$C K (\log |Y|)^3 \le s$ with $C = C(\delta)$ (`Count.C`). Then the number of sets
$J \subseteq Y$ with $|J| = s$ and $|J + J| \le K s$ is at most
$2^{\delta s} \binom{\lfloor K s / 2 \rfloor}{s}$. -/
theorem card_filter_le_two_pow_mul_choose_int (Y : Finset ℤ) {s : ℕ} {δ K : ℝ} (hδ : 0 < δ)
    (hK : 2 ≤ K) (hs : Count.C δ * K * log #Y ^ 3 ≤ s) :
    (#{J ∈ Y.powersetCard s | (#(J + J) : ℝ) ≤ K * s} : ℝ) ≤
      2 ^ (δ * s) * (⌊K * s / 2⌋₊.choose s : ℝ) := by
  obtain hY | hY := le_or_gt #Y 1
  · exact card_filter_powersetCard_le_mul_choose _ (one_le_rpow one_le_two (by positivity))
      (le_floor_mul_div_two hK s) (.inl hY)
  have h := card_le_two_rpow_mul_choose_of_le Y (β := 1) (θ := min δ 1 / 32) (by positivity)
    (by grind [min_le_right δ 1]) (by grind [min_le_left δ 1] : _ ≤ δ / 2) hK
    (mul_mul_pow_le_of_le (by grind) (log_natCast_nonneg _)
      (le_add_of_nonneg_right (by positivity)) hs)
    fun _ hH _ ↦ Int.natCard_addSubgroup_le_one_of_finite hH
  rw [Nat.cast_one] at h
  exact card_le_two_rpow_mul_choose_int_of_two_le Y hδ (by positivity) hY hK hs h

end GivenDoubling
