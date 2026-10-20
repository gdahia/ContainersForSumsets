/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Real estimates for the supersaturation of sums outside a set

The estimates on real numbers used in the proof of Corollary 3.2 of Campos, *On the number of sets
with a given doubling constant*. Here $a$ and $b$ stand for the sizes of the sets $A$ and $B$, and
$P$ for the number of pairs of elements of $B$ whose sum is not in $A$.
-/

public section

namespace PopularSums

/-- If $(1 + \varepsilon) a \le b$ and $b^2 - a b \le P$, then $\varepsilon^2 b^2 < P$. -/
lemma sq_mul_sq_lt_of_one_add_mul_le {ε a b P : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hb : 0 < b)
    (hab : (1 + ε) * a ≤ b) (hP : b * b ≤ P + a * b) : ε ^ 2 * b ^ 2 < P := by
  have h : ε * (b * b) ≤ (1 + ε) * P := by
    nlinarith [mul_le_mul_of_nonneg_right hab hb.le, mul_le_mul_of_nonneg_left hP hε.le]
  refine lt_of_mul_lt_mul_left ?_ (add_pos one_pos hε).le
  nlinarith [mul_pos (mul_pos hε hb) hb, mul_pos (mul_pos (mul_pos hε hε) hb) hb]

/-- If $1 \le e \le t < e + 1$, $8 e / 3 < X$ and $t (X - t) \le P$, then $e^2 < P$. -/
lemma sq_lt_of_mul_sub_le {e t X P : ℝ} (he : 1 ≤ e) (ht : e ≤ t) (ht' : t < e + 1)
    (hX : 8 / 3 * e < X) (h : t * (X - t) ≤ P) : e ^ 2 < P := by
  nlinarith [mul_lt_mul_of_pos_left hX (zero_lt_one.trans_le (he.trans ht)),
    mul_nonneg (sub_nonneg.2 ht) (by linarith : 0 ≤ e - (t - e)),
    mul_nonneg (zero_le_one.trans he) (by linarith : 0 ≤ e - (t - e))]

/-- If $(1/2 + \varepsilon) (a + \beta) < b < (1 + \varepsilon) a$ and
$\alpha \le \max(\beta, 2 b - (1 + 4 \varepsilon) a)$, then
$8 \varepsilon b / 3 < 2 b - \alpha - a$. -/
lemma mul_lt_two_mul_sub_sub {ε a b α β : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (ha : 0 ≤ a)
    (hb : 0 < b) (hα : α ≤ max β (2 * b - (1 + 4 * ε) * a)) (hlt : (1 / 2 + ε) * (a + β) < b)
    (hab : b < (1 + ε) * a) : 8 / 3 * (ε * b) < 2 * b - α - a := by
  obtain h | h := le_max_iff.1 hα
  · refine lt_of_mul_lt_mul_left ?_ (add_pos one_pos (mul_pos two_pos hε)).le
    nlinarith [mul_nonneg (mul_nonneg hε.le hb.le) (sub_nonneg.2 hε'),
      mul_le_mul_of_nonneg_left h hε.le]
  · nlinarith [mul_lt_mul_of_pos_left hab hε, mul_nonneg (mul_nonneg hε.le ha) (sub_nonneg.2 hε')]

/-- The maximum of a natural number $\beta$ and the floor of a real number $y$ is at most the
maximum of $\beta$ and $y$. -/
lemma natCast_max_floor_le (β : ℕ) (y : ℝ) : ((max β ⌊y⌋₊ : ℕ) : ℝ) ≤ max (β : ℝ) y := by
  rw [Nat.cast_max]
  refine max_le (le_max_left _ _) ?_
  obtain h | h := le_total 0 y
  · exact (Nat.floor_le h).trans (le_max_right _ _)
  · rw [Nat.floor_of_nonpos h, Nat.cast_zero]
    exact le_max_of_le_left (Nat.cast_nonneg β)

end PopularSums
