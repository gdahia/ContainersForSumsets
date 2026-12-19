/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Lemma

/-!
# Real estimates for the asymptotic counting theorems

The estimates on real numbers used to derive Theorems 1.1 and 1.3 of Campos, *On the number of
sets with a given doubling constant*, from Theorem 4.1. Theorem 4.1 is applied with `K + θ ^ 2` in
place of `K`, where `θ` is a small multiple of `δ`. Here `x` stands for the error term
`(K + θ ^ 2) ^ (1 / 6) * s ^ (5 / 6) * √(log n)` of Theorem 4.1, and the estimates assume
`2 ^ 9 / θ ^ 3 * x ≤ s`.
-/

public section

open Real

namespace GivenDoubling

/-- If `2 * a ≤ C` and `C * K * L ^ 3 ≤ s`, then `a * (K + θ ^ 2) * L ^ 3 ≤ s`. -/
lemma mul_add_sq_mul_pow_le {a C θ K L s : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hK : 2 ≤ K)
    (ha : 0 ≤ a) (hL : 0 ≤ L) (haC : 2 * a ≤ C) (h : C * K * L ^ 3 ≤ s) :
    a * (K + θ ^ 2) * L ^ 3 ≤ s := by
  grw [← h, ← haC, (by grind [pow_le_one₀ (n := 2) hθ hθ'] : K + θ ^ 2 ≤ 2 * K)]
  grind

/-- If `8 / θ ^ 2 ≤ C` and `C / 4 ≤ s`, then `2 ≤ θ ^ 2 * s`. -/
lemma two_le_sq_mul_of_div_four_le {θ C s : ℝ} (hθ : 0 < θ) (hC : 8 / θ ^ 2 ≤ C)
    (h : C / 4 ≤ s) : 2 ≤ θ ^ 2 * s := by
  grw [← h, ← hC]
  field_simp
  norm_num

/-- The bound on the size of the subgroups in Theorem 4.1 with `K + θ ^ 2` in place of `K` is at
most `(1 + 16 * θ) * (K * s)`. -/
lemma add_sq_mul_add_two_pow_mul_le {θ K s x : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) (hK : 2 ≤ K)
    (hs : 0 ≤ s) (h : 2 ^ 9 / θ ^ 3 * x ≤ s) :
    (K + θ ^ 2) * s + 2 ^ 6 * ((K + θ ^ 2) * x) ≤ (1 + 16 * θ) * (K * s) := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  have hx : 2 ^ 6 * x ≤ θ * s := by
    grind [mul_le_mul_of_nonneg_left (pow_le_of_le_one hθ.le hθ' (by norm_num) : θ ^ 3 ≤ θ) hs,
      mul_nonneg hs hθ.le]
  grind [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ K + θ ^ 2),
    mul_le_mul_of_nonneg_right (by nlinarith : θ ^ 2 * (1 + θ) ≤ 15 * θ * K) hs]

/-- The exponent `2 ^ 9 * (K / (K - 2)) * x` of Theorem 4.1 is at most `3 * θ * s` when
`2 + θ ^ 2 ≤ K`. -/
lemma two_pow_mul_div_sub_mul_le {θ K x s : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hK : 2 + θ ^ 2 ≤ K) (hx : 0 ≤ x) (h : 2 ^ 9 / θ ^ 3 * x ≤ s) :
    2 ^ 9 * (K / (K - 2)) * x ≤ 3 * θ * s := by
  have hθ2 : θ ^ 2 ≤ 1 := pow_le_one₀ hθ.le hθ'
  have hK' : K / (K - 2) ≤ 3 / θ ^ 2 := by
    rw [div_le_div_iff₀ (by grind [sq_pos_of_pos hθ]) (by positivity)]
    grind [mul_nonneg (by grind : (0 : ℝ) ≤ 3 - θ ^ 2) (sub_nonneg.2 hK),
      mul_nonneg (sq_nonneg θ) (sub_nonneg.2 hθ2)]
  grw [hK', ← h]
  field_simp
  rfl

/-- If `a ≤ θ ^ 2 * s`, then `θ * (s + a) + a / θ ≤ 3 * θ * s`. -/
lemma mul_add_add_div_le {θ s a : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) (ha : 0 ≤ a)
    (h : a ≤ θ ^ 2 * s) : θ * (s + a) + a / θ ≤ 3 * θ * s := by
  have h1 : a / θ ≤ θ * s := by
    rw [div_le_iff₀ hθ]
    grind
  have h2 : θ * a ≤ θ * s := by nlinarith [mul_nonneg hθ.le ha]
  grind

/-- Two factors `exp (3 * θ * s)` are at most `2 ^ (16 * θ * s)`. -/
lemma exp_mul_exp_le_two_rpow {θ s : ℝ} (h : 0 ≤ θ * s) :
    exp (3 * θ * s) * exp (3 * θ * s) ≤ 2 ^ (16 * θ * s) := by
  rw [← exp_add, rpow_def_of_pos two_pos, exp_le_exp]
  nlinarith [log_two_gt_d9]

/-- If `(C + 2 ^ 7 / δ ^ 2) / 4 ≤ s`, then `s + 1 ≤ 2 ^ (δ / 2 * s)`. -/
lemma add_one_le_two_rpow {δ C s : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (h : (C + 2 ^ 7 / δ ^ 2) / 4 ≤ s) : s + 1 ≤ 2 ^ (δ / 2 * s) := by
  have h' : 32 / δ ^ 2 ≤ s := by grind
  rw [div_le_iff₀ (by positivity)] at h'
  have hs : 0 ≤ s := by nlinarith [sq_pos_of_pos hδ]
  rw [rpow_def_of_pos two_pos]
  grw [← (by nlinarith [log_two_gt_d9, mul_nonneg hδ.le hs] :
    δ * s / 4 ≤ log 2 * (δ / 2 * s)), ← quadratic_le_exp_of_nonneg (by positivity)]
  nlinarith [mul_nonneg hδ.le hs]

end GivenDoubling
