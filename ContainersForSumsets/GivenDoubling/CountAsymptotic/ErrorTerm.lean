/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity.Finset

/-!
# The error term of the counting and structure theorems

Theorems 4.1 and 5.1 of Campos, *On the number of sets with a given doubling constant*, have
error terms that are multiples of $K^{1/6} s^{5/6} \sqrt{L}$, where $L$ stands for $\log n$. This
file compares this quantity with $s$ under the hypothesis $C K L^3 \le s$ of the asymptotic forms
of these theorems.
-/

public section

open Real

namespace GivenDoubling

/-- The power $K^{7/6}$ is $K \cdot K^{1/6}$. -/
lemma rpow_seven_sixths {K : ℝ} (hK : 0 ≤ K) : K ^ (7 / 6 : ℝ) = K * K ^ (1 / 6 : ℝ) := by
  rw [← rpow_one_add' hK (by norm_num)]
  norm_num

/-- The sixth power of $K^{1/6} s^{5/6} \sqrt{L}$ is $K s^5 L^3$. -/
lemma rpow_mul_rpow_mul_sqrt_pow_six {K s L : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) (hL : 0 ≤ L) :
    (K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √L) ^ 6 = K * s ^ 5 * L ^ 3 := by
  rw [mul_pow, mul_pow, ← rpow_natCast, ← rpow_mul hK, ← rpow_natCast (s ^ (5 / 6 : ℝ)),
    ← rpow_mul hs, pow_mul _ 2 3, sq_sqrt hL, ← rpow_natCast s 5]
  norm_num

/-- If $c^6 K L^3 \le s$ then $c K^{1/6} s^{5/6} \sqrt{L} \le s$. -/
lemma mul_rpow_mul_rpow_mul_sqrt_le {c K s L : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (h : c ^ 6 * K * L ^ 3 ≤ s) : c * (K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √L) ≤ s := by
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) hs ?_
  rw [mul_pow, rpow_mul_rpow_mul_sqrt_pow_six hK hs hL]
  grind [mul_le_mul_of_nonneg_right h (pow_nonneg hs 5)]

/-- If $1 \le K$, $1 \le s$, $1/4 \le L$ and $4 / \delta^2 \le s$, then
$1 / \delta \le K^{1/6} s^{5/6} \sqrt{L}$. -/
lemma one_div_le_rpow_mul_rpow_mul_sqrt {δ K s L : ℝ} (hδ : 0 < δ) (hK : 1 ≤ K) (hs : 1 ≤ s)
    (hL : 1 / 4 ≤ L) (h : 4 / δ ^ 2 ≤ s) :
    1 / δ ≤ K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √L := by
  have hs' : 2 / δ ≤ √s := le_sqrt_of_sq_le (by norm_num [div_pow, h])
  rw [sqrt_eq_rpow] at hs'
  grw [← one_le_rpow hK (by norm_num : (0 : ℝ) ≤ 1 / 6),
    ← rpow_le_rpow_of_exponent_le hs (by norm_num : (1 / 2 : ℝ) ≤ 5 / 6), ← hs',
    ← le_sqrt_of_sq_le (by grind : (1 / 2 : ℝ) ^ 2 ≤ L)]
  grind

/-- The hypothesis $C K L^3 \le s$ holds with a smaller constant. -/
lemma mul_mul_pow_le_of_le {a C K L s : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (ha : a ≤ C)
    (h : C * K * L ^ 3 ≤ s) : a * K * L ^ 3 ≤ s :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hK) (pow_nonneg hL 3)).trans h

/-- If $2 \le K$, $1/2 \le L$ and $C K L^3 \le s$, then $C / 4 \le s$. -/
lemma div_four_le_of_mul_mul_pow_le {C K L s : ℝ} (hC : 0 ≤ C) (hK : 2 ≤ K) (hL : 1 / 2 ≤ L)
    (h : C * K * L ^ 3 ≤ s) : C / 4 ≤ s := by
  grind [mul_le_mul_of_nonneg_left
    (mul_le_mul hK (pow_le_pow_left₀ (by norm_num) hL 3) (by norm_num) (by grind)) hC]

end GivenDoubling
