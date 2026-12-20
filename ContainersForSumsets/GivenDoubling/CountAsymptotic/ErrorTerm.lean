/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset

/-!
# The error term of the counting and structure theorems

Theorems 4.1 and 5.1 of Campos, *On the number of sets with a given doubling constant*, have
error terms that are multiples of `K ^ (1 / 6) * s ^ (5 / 6) * √L`, where `L` stands for `log n`.
This file compares this quantity with `s` under the hypothesis `C * K * L ^ 3 ≤ s` of the asymptotic
forms of these theorems.
-/

public section

open Real

namespace GivenDoubling

/-- The power `K ^ (7 / 6)` is `K * K ^ (1 / 6)`. -/
lemma rpow_seven_sixths {K : ℝ} (hK : 0 ≤ K) : K ^ (7 / 6 : ℝ) = K * K ^ (1 / 6 : ℝ) := by
  rw [← rpow_one_add' hK (by norm_num)]
  norm_num

/-- The sixth power of `K ^ (1 / 6) * s ^ (5 / 6) * √L` is `K * s ^ 5 * L ^ 3`. -/
lemma rpow_mul_rpow_mul_sqrt_pow_six {K s L : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) (hL : 0 ≤ L) :
    (K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √L) ^ 6 = K * s ^ 5 * L ^ 3 := by
  rw [mul_pow, mul_pow, ← rpow_natCast, ← rpow_mul hK, ← rpow_natCast (s ^ (5 / 6 : ℝ)),
    ← rpow_mul hs, pow_mul _ 2 3, sq_sqrt hL, ← rpow_natCast s 5]
  norm_num

/-- If `c ^ 6 * K * L ^ 3 ≤ s`, then `c * (K ^ (1 / 6) * s ^ (5 / 6) * √L) ≤ s`. -/
lemma mul_rpow_mul_rpow_mul_sqrt_le {c K s L : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (h : c ^ 6 * K * L ^ 3 ≤ s) : c * (K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √L) ≤ s := by
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) hs ?_
  rw [mul_pow, rpow_mul_rpow_mul_sqrt_pow_six hK hs hL]
  grind [mul_le_mul_of_nonneg_right h (pow_nonneg hs 5)]

/-- If `4 / δ ^ 2 ≤ s`, then `1 / δ ≤ K ^ (1 / 6) * s ^ (5 / 6) * √L`. -/
lemma one_div_le_rpow_mul_rpow_mul_sqrt {δ K s L : ℝ} (hδ : 0 < δ) (hK : 1 ≤ K) (hs : 1 ≤ s)
    (hL : 1 / 4 ≤ L) (h : 4 / δ ^ 2 ≤ s) :
    1 / δ ≤ K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √L := by
  have hs' : 2 / δ ≤ √s := le_sqrt_of_sq_le (by norm_num [div_pow, h])
  rw [sqrt_eq_rpow] at hs'
  grw [← one_le_rpow hK (by norm_num : (0 : ℝ) ≤ 1 / 6),
    ← rpow_le_rpow_of_exponent_le hs (by norm_num : (1 / 2 : ℝ) ≤ 5 / 6), ← hs',
    ← le_sqrt_of_sq_le (by grind : (1 / 2 : ℝ) ^ 2 ≤ L)]
  grind

/-- If `0 < δ`, `min δ 1 ≤ b` and `k ≤ 18`, then `a / b ^ k ≤ a / min δ 1 ^ 18`. -/
lemma div_pow_le_div_min_pow {a b δ : ℝ} {k : ℕ} (hδ : 0 < δ) (ha : 0 ≤ a) (hb : min δ 1 ≤ b)
    (hk : k ≤ 18) : a / b ^ k ≤ a / min δ 1 ^ 18 := by
  have hm : 0 < min δ 1 := lt_min hδ one_pos
  apply div_le_div_of_nonneg_left ha (by positivity)
  grw [pow_le_pow_of_le_one hm.le (min_le_right δ 1) hk, hb]

/-- The hypothesis `C * K * L ^ 3 ≤ s` holds with a smaller constant. -/
lemma mul_mul_pow_le_of_le {a C K L s : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (ha : a ≤ C)
    (h : C * K * L ^ 3 ≤ s) : a * K * L ^ 3 ≤ s := by
  grw [ha, h]

/-- If `2 ≤ K`, `1 / 2 ≤ L` and `C * K * L ^ 3 ≤ s`, then `C / 4 ≤ s`. -/
lemma div_four_le_of_mul_mul_pow_le {C K L s : ℝ} (hC : 0 ≤ C) (hK : 2 ≤ K) (hL : 1 / 2 ≤ L)
    (h : C * K * L ^ 3 ≤ s) : C / 4 ≤ s := by
  grw [← h, ← hK, ← hL]
  grind

end GivenDoubling
