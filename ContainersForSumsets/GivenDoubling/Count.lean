/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ContainersForSumsets.Constants
import ContainersForSumsets.GivenDoubling.Count.Choose
import ContainersForSumsets.GivenDoubling.Count.Container
import ContainersForSumsets.GivenDoubling.Count.Parameters
import ContainersForSumsets.GivenDoubling.CountAsymptotic.ErrorTerm
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity.Finset

/-!
# The number of sets with a given doubling

Theorem 4.1 of Campos, *On the number of sets with a given doubling constant*. Let $Y$ be a set
of $n$ elements of an abelian group, $s$ a natural number and
$2 \le K < 2^{-36} s / (\log n)^3$. The number of sets $J \subseteq Y$ with $|J| = s$ and
$|J + J| \le K s$ is at most
$$\exp\big(2^9 \lambda K^{1/6} s^{5/6} \sqrt{\log n}\big)
\binom{\lfloor (K s + \beta) / 2 \rfloor}{s},$$
where $\lambda = \min\{K / (K - 2), \log s\}$ (`lambda`) and $\beta$ bounds the size of every
finite subgroup with at most $K s + 2^6 K^{7/6} s^{5/6} \sqrt{\log n}$ elements.

Write $x$ for $K^{1/6} s^{5/6} \sqrt{\log n}$. When $n < 2$ or $n < s$ there is at most one such
set. Otherwise the container theorem with $\varepsilon = 2^4 x / s$ bounds the number of sets by
$e^{2^8 x} \binom{\lfloor (1 + 2 \varepsilon)(K s + \beta) / 2 \rfloor}{s}$, and the two estimates
for ratios of binomial coefficients give the bounds with $\log s$ and with $K / (K - 2)$ in place
of $\lambda$.
-/

public section

open Finset Real
open scoped Pointwise

namespace GivenDoubling

/-- If $|Y| \le 1$ or $|Y| < s$, then $Y$ has at most one subset with $s$ elements, so at most
$E \binom{N}{s}$ of them for $E \ge 1$ and $s \le N$. -/
lemma card_filter_powersetCard_le_mul_choose {α : Type*} {Y : Finset α} {s N : ℕ} {E : ℝ}
    (p : Finset α → Prop) [DecidablePred p] (hE : 1 ≤ E) (hN : s ≤ N) (hY : #Y ≤ 1 ∨ #Y < s) :
    (#{J ∈ Y.powersetCard s | p J} : ℝ) ≤ E * N.choose s := by
  have h : #{J ∈ Y.powersetCard s | p J} ≤ 1 := by
    refine (card_filter_le _ _).trans ?_
    rw [card_powersetCard]
    obtain hY | hY := hY
    · exact (Nat.choose_le_middle s #Y).trans_eq (by simp [Nat.div_eq_of_lt (by grind : #Y < 2)])
    · simp [Nat.choose_eq_zero_of_lt hY]
  refine (Nat.cast_le.2 h).trans ?_
  rw [Nat.cast_one]
  exact one_le_mul_of_one_le_of_one_le hE (mod_cast Nat.choose_pos hN)

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The number of sets $J \subseteq Y$ with $|J| = s$ and $|J + J| \le K s$ is at most
$e^{2^8 x} \binom{\lfloor (1 + 2 \varepsilon)(K s + \beta) / 2 \rfloor}{s}$, where
$x = K^{1/6} s^{5/6} \sqrt{\log |Y|}$ and $\varepsilon = 2^4 x / s$. -/
private lemma card_le_exp_mul_choose_floor (Y : Finset G) {s β : ℕ} {K : ℝ} (hK : 2 ≤ K)
    (hs : 2 ^ 36 * K * log #Y ^ 3 < s)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite →
      (Nat.card H : ℝ) ≤ K * s + 2 ^ 6 * (K ^ (7 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log #Y)) →
      Nat.card H ≤ β) (hY : 2 ≤ #Y) (hsY : s ≤ #Y) :
    (#{J ∈ Y.powersetCard s | (#(J + J) : ℝ) ≤ K * s} : ℝ) ≤
      exp (2 ^ 8 * (K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log #Y))) *
        (⌊(1 + 2 * (2 ^ 4 * (K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log #Y)) / s)) *
          ((K * s + β) / 2)⌋₊.choose s : ℝ) := by
  have hs0 : (0 : ℝ) < s := by grind [two_pow_le_natCast_of_lt hK hY hs]
  have hL := two_le_log_natCast_of_le hK hY hsY hs
  have hx := one_le_rpow_mul_rpow_mul_sqrt_log hK hY hsY hs
  refine (card_le_exp_mul_choose_floor_of_containers Y s (β := β) (by positivity)
    (two_pow_mul_rpow_mul_rpow_mul_sqrt_log_div_lt hK hY hsY hs) hL
    (two_le_two_pow_mul_div_mul hx hs0 hK) ?_).trans ?_
  · intro H hH hHc
    refine hβ H hH (hHc.trans_eq ?_)
    rw [one_add_four_mul_mul_eq hs0, rpow_seven_sixths (by grind), mul_assoc K, mul_assoc K]
  · gcongr exp ?_ * _
    exact two_pow_div_sq_mul_sqrt_mul_rpow_le (by grind) hs0 (by grind) (by grind)
      (rpow_mul_rpow_mul_sqrt_pow_six (by grind) hs0.le (by grind)) (Nat.floor_le (by positivity))

/-- Theorem 4.1 with $\log s$ in place of $\lambda$. -/
lemma card_le_exp_log_mul_choose (Y : Finset G) {s β : ℕ} {K : ℝ} (hK : 2 ≤ K)
    (hs : 2 ^ 36 * K * log #Y ^ 3 < s)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite →
      (Nat.card H : ℝ) ≤ K * s + 2 ^ 6 * (K ^ (7 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log #Y)) →
      Nat.card H ≤ β) :
    (#{J ∈ Y.powersetCard s | (#(J + J) : ℝ) ≤ K * s} : ℝ) ≤
      exp (2 ^ 9 * log s * (K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log #Y))) *
        (⌊(K * s + β) / 2⌋₊.choose s : ℝ) := by
  obtain h | ⟨hY, hsY⟩ : (#Y ≤ 1 ∨ #Y < s) ∨ 2 ≤ #Y ∧ s ≤ #Y := by grind
  · exact card_filter_powersetCard_le_mul_choose _ (one_le_exp (by positivity))
      (le_floor_mul_add_div_two hK s β) h
  have hs0 : (0 : ℝ) < s := lt_of_le_of_lt (by positivity) hs
  refine (card_le_exp_mul_choose_floor Y hK hs hβ hY hsY).trans ?_
  grw [choose_floor_le_exp_log_mul_choose_floor
    (by grind [mul_le_mul_of_nonneg_right hK hs0.le, (β.cast_nonneg : (0 : ℝ) ≤ β)])
    (by positivity)]
  rw [← mul_assoc, ← exp_add]
  gcongr
  exact two_pow_mul_add_mul_one_add_le (one_le_rpow_mul_rpow_mul_sqrt_log hK hY hsY hs) hs0
    (two_pow_mul_rpow_mul_rpow_mul_sqrt_log_div_lt hK hY hsY hs)
    (by grind [two_le_log_natCast_of_lt hK hY hs])

/-- Theorem 4.1 with $K / (K - 2)$ in place of $\lambda$. -/
lemma card_le_exp_div_mul_choose (Y : Finset G) {s β : ℕ} {K : ℝ} (hK : 2 < K)
    (hs : 2 ^ 36 * K * log #Y ^ 3 < s)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite →
      (Nat.card H : ℝ) ≤ K * s + 2 ^ 6 * (K ^ (7 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log #Y)) →
      Nat.card H ≤ β) :
    (#{J ∈ Y.powersetCard s | (#(J + J) : ℝ) ≤ K * s} : ℝ) ≤
      exp (2 ^ 9 * (K / (K - 2)) * (K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log #Y))) *
        (⌊(K * s + β) / 2⌋₊.choose s : ℝ) := by
  have hK0 : 0 < K - 2 := sub_pos.2 hK
  obtain h | ⟨hY, hsY⟩ : (#Y ≤ 1 ∨ #Y < s) ∨ 2 ≤ #Y ∧ s ≤ #Y := by grind
  · exact card_filter_powersetCard_le_mul_choose _ (one_le_exp (by positivity))
      (le_floor_mul_add_div_two hK.le s β) h
  have hs0 : (0 : ℝ) < s := lt_of_le_of_lt (by positivity) hs
  refine (card_le_exp_mul_choose_floor Y hK.le hs hβ hY hsY).trans ?_
  grw [choose_floor_le_exp_div_mul_choose_floor (by grind [mul_pos hK0 hs0]) (by positivity)]
  rw [← mul_assoc, ← exp_add]
  gcongr
  exact two_pow_mul_add_mul_div_le (one_le_rpow_mul_rpow_mul_sqrt_log hK.le hY hsY hs) hs0 hK
    (Nat.cast_nonneg β)

/-- **Theorem 4.1**. Let $Y$ be a finite subset of an abelian group and
$2 \le K < 2^{-36} s / (\log |Y|)^3$, and let $\beta$ bound the size of every finite subgroup
with at most $K s + 2^6 K^{7/6} s^{5/6} \sqrt{\log |Y|}$ elements. Then the number of sets
$J \subseteq Y$ with $|J| = s$ and $|J + J| \le K s$ is at most
$\exp(2^9 \lambda K^{1/6} s^{5/6} \sqrt{\log |Y|}) \binom{\lfloor (K s + \beta) / 2 \rfloor}{s}$,
where $\lambda = \min\{K / (K - 2), \log s\}$. -/
theorem card_filter_le_exp_mul_choose (Y : Finset G) {s β : ℕ} {K : ℝ} (hK : 2 ≤ K)
    (hs : 2 ^ 36 * K * log #Y ^ 3 < s)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite →
      (Nat.card H : ℝ) ≤ K * s + 2 ^ 6 * (K ^ (7 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log #Y)) →
      Nat.card H ≤ β) :
    (#{J ∈ Y.powersetCard s | (#(J + J) : ℝ) ≤ K * s} : ℝ) ≤
      exp (2 ^ 9 * lambda K s * (K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log #Y))) *
        (⌊(K * s + β) / 2⌋₊.choose s : ℝ) := by
  by_cases hK' : 2 < K
  · obtain h | h := min_choice (K / (K - 2)) (log s) <;> simp only [lambda, hK', ↓reduceIte, h]
    · exact card_le_exp_div_mul_choose Y hK' hs hβ
    · exact card_le_exp_log_mul_choose Y hK hs hβ
  · simp only [lambda, hK', ↓reduceIte]
    exact card_le_exp_log_mul_choose Y hK hs hβ

end GivenDoubling
