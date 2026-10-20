/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Real estimates for the asymptotic counting theorems

The estimates on real numbers used to derive Theorems 1.1 and 1.3 of Campos, *On the number of
sets with a given doubling constant*, from Theorem 4.1. Theorem 4.1 is applied with $K + \theta^2$
in place of $K$, where $\theta$ is a small multiple of $\delta$. Here $x$ stands for the error term
$(K + \theta^2)^{1/6} s^{5/6} \sqrt{\log n}$ of Theorem 4.1, and the estimates assume
$2^9 x / \theta^3 \le s$.
-/

public section

open Real

namespace GivenDoubling

/-- If $2a \le C$ and $C K L^3 \le s$, then $a (K + \theta^2) L^3 \le s$. -/
lemma mul_add_sq_mul_pow_le {a C θ K L s : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hK : 2 ≤ K)
    (ha : 0 ≤ a) (hL : 0 ≤ L) (haC : 2 * a ≤ C) (h : C * K * L ^ 3 ≤ s) :
    a * (K + θ ^ 2) * L ^ 3 ≤ s := by
  have hθ2 : θ ^ 2 ≤ 1 := pow_le_one₀ hθ hθ'
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hL 3)) h
  grind [mul_nonneg ha (by grind : 0 ≤ K - θ ^ 2),
    mul_le_mul_of_nonneg_right haC (by grind : 0 ≤ K)]

/-- If $8 / \theta^2 \le C$ and $C / 4 \le s$, then $2 \le \theta^2 s$. -/
lemma two_le_sq_mul_of_div_four_le {θ C s : ℝ} (hθ : 0 < θ) (hC : 8 / θ ^ 2 ≤ C)
    (h : C / 4 ≤ s) : 2 ≤ θ ^ 2 * s := by
  rw [div_le_iff₀ (by positivity)] at hC
  grind [mul_le_mul_of_nonneg_right h (sq_nonneg θ)]

/-- The bound $K' s + 2^6 K' x$ on the size of the subgroups in Theorem 4.1 with
$K' = K + \theta^2$ is at most $(1 + 16 \theta) K s$. -/
lemma add_sq_mul_add_two_pow_mul_le {θ K s x : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) (hK : 2 ≤ K)
    (hs : 0 ≤ s) (h : 2 ^ 9 / θ ^ 3 * x ≤ s) :
    (K + θ ^ 2) * s + 2 ^ 6 * ((K + θ ^ 2) * x) ≤ (1 + 16 * θ) * (K * s) := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  have hθ3 : θ ^ 3 ≤ θ := pow_le_of_le_one hθ.le hθ' (by norm_num)
  have hx : 2 ^ 6 * x ≤ θ * s := by
    grind [mul_le_mul_of_nonneg_left hθ3 hs, mul_nonneg hs hθ.le]
  have hθ2 : θ ^ 2 * (1 + θ) ≤ 15 * θ * K := by nlinarith
  grind [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ K + θ ^ 2),
    mul_le_mul_of_nonneg_right hθ2 hs]

/-- The exponent $2^9 \frac{K'}{K' - 2} x$ of Theorem 4.1 with $K' \ge 2 + \theta^2$ is at most
$3 \theta s$. -/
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

/-- If $a \le \theta^2 s$, then $\theta (s + a) + a / \theta \le 3 \theta s$. -/
lemma mul_add_add_div_le {θ s a : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) (ha : 0 ≤ a)
    (h : a ≤ θ ^ 2 * s) : θ * (s + a) + a / θ ≤ 3 * θ * s := by
  have h1 : a / θ ≤ θ * s := by
    rw [div_le_iff₀ hθ]
    grind
  have h2 : θ * a ≤ θ * s := by nlinarith [mul_nonneg hθ.le ha]
  grind

/-- Two factors $e^{3 \theta s}$ are at most $2^{16 \theta s}$. -/
lemma exp_mul_exp_le_two_rpow {θ s : ℝ} (h : 0 ≤ θ * s) :
    exp (3 * θ * s) * exp (3 * θ * s) ≤ 2 ^ (16 * θ * s) := by
  rw [← exp_add, rpow_def_of_pos two_pos, exp_le_exp]
  nlinarith [log_two_gt_d9]

/-- If $(C + 2^7 / \delta^2) / 4 \le s$, then $s + 1 \le 2^{\delta s / 2}$. -/
lemma add_one_le_two_rpow {δ C s : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (h : (C + 2 ^ 7 / δ ^ 2) / 4 ≤ s) : s + 1 ≤ 2 ^ (δ / 2 * s) := by
  have h' : 32 / δ ^ 2 ≤ s := le_trans (by grind) h
  rw [div_le_iff₀ (by positivity)] at h'
  have hs : 0 ≤ s := by nlinarith [sq_pos_of_pos hδ]
  rw [rpow_def_of_pos two_pos]
  refine le_trans ?_ (exp_le_exp.2 (by nlinarith [log_two_gt_d9, mul_nonneg hδ.le hs] :
    δ * s / 4 ≤ log 2 * (δ / 2 * s)))
  refine le_trans ?_ (quadratic_le_exp_of_nonneg (by positivity))
  nlinarith [mul_nonneg hδ.le hs]

end GivenDoubling
