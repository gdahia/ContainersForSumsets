/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ContainersForSumsets.GivenDoubling.CountAsymptotic.ErrorTerm
import ContainersForSumsets.Sumset.Numerics
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity.Finset

/-!
# Real estimates for the number of sets with a given doubling

The estimates on real numbers used in the proof of Theorem 4.1 of Campos, *On the number of sets
with a given doubling constant*. Here $L$ stands for $\log |Y|$, and $x$ stands for
$K^{1/6} s^{5/6} \sqrt{L}$, so that $x^6 = K s^5 L^3$. The proof applies the container theorem
with $\varepsilon = 2^4 x / s$, which is $2^4 (K / s)^{1/6} \sqrt{L}$.

The file shows that $0 < \varepsilon < 1/4$, that the exponent of the container theorem is at
most $2^8 x$, and that the sum of $2^8 x$ and the exponent that comes from the ratio of binomial
coefficients is at most $2^9 \lambda x$, for $\lambda = K / (K - 2)$ and for $\lambda = \log s$.
-/

public section

open Real

namespace GivenDoubling

variable {K s L x β : ℝ}

/-- The product $K^{1/6} s^{5/6} \sqrt{L}$ is at least $1$ when its factors are. -/
lemma one_le_rpow_mul_rpow_mul_sqrt (hK : 1 ≤ K) (hs : 1 ≤ s) (hL : 1 ≤ L) :
    1 ≤ K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √L :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_rpow hK (by norm_num)) (one_le_rpow hs (by norm_num))) (one_le_sqrt.2 hL)

/-- If $x^6 = K s^5 L^3$ and $2^{36} K L^3 < s$, then $\varepsilon = 2^4 x / s$ is less than
$1/4$. -/
lemma two_pow_mul_div_lt (hs : 0 < s) (hx6 : x ^ 6 = K * s ^ 5 * L ^ 3)
    (h : 2 ^ 36 * K * L ^ 3 < s) : 2 ^ 4 * x / s < 1 / 4 := by
  refine lt_of_pow_lt_pow_left₀ 6 (by norm_num) ?_
  rw [div_pow, mul_pow, hx6, div_lt_iff₀ (by positivity)]
  grind [mul_lt_mul_of_pos_right h (pow_pos hs 5)]

/-- If $x^6 = K s^5 L^3$ and $m \le K s$, then the exponent
$2^{16} \varepsilon^{-2} \sqrt{m} L^{3/2}$ of the container theorem with
$\varepsilon = 2^4 x / s$ is at most $2^8 x$. -/
lemma two_pow_div_sq_mul_sqrt_mul_rpow_le {m : ℝ} (hx : 0 < x) (hs : 0 < s) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hx6 : x ^ 6 = K * s ^ 5 * L ^ 3) (hm : m ≤ K * s) :
    2 ^ 16 / (2 ^ 4 * x / s) ^ 2 * √m * L ^ (3 / 2 : ℝ) ≤ 2 ^ 8 * x := by
  have h : s ^ 2 * √(K * s) * (√L * L) = x ^ 3 := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, mul_pow,
      sq_sqrt (by positivity), sq_sqrt hL]
    linear_combination -hx6
  rw [(by norm_num : (3 / 2 : ℝ) = 1 / 2 + 1), rpow_add_one' hL (by norm_num), ← sqrt_eq_rpow]
  grw [hm]
  rw [(by field_simp : 2 ^ 16 / (2 ^ 4 * x / s) ^ 2 * √(K * s) * (√L * L) =
    2 ^ 8 / x ^ 2 * (s ^ 2 * √(K * s) * (√L * L))), h]
  field_simp
  rfl

/-- The hypothesis $2 \le \varepsilon K s$ of the bound for the size of a container. -/
lemma two_le_two_pow_mul_div_mul (hx : 1 ≤ x) (hs : 0 < s) (hK : 2 ≤ K) :
    2 ≤ 2 ^ 4 * x / s * (K * s) := by
  rw [(by field_simp : 2 ^ 4 * x / s * (K * s) = 2 ^ 4 * (x * K))]
  grind [mul_le_mul hx hK zero_le_two (zero_le_one.trans hx)]

/-- With $\varepsilon = 2^4 x / s$, $(1 + 4 \varepsilon) K s = K s + 2^6 K x$. -/
lemma one_add_four_mul_mul_eq (hs : 0 < s) :
    (1 + 4 * (2 ^ 4 * x / s)) * (K * s) = K * s + 2 ^ 6 * (K * x) := by
  field_simp
  ring

/-- The exponent of Theorem 4.1 with $\lambda = K / (K - 2)$. The sum of $2^8 x$ and the exponent
$(c X + 1) \frac{s}{X - s}$ from the ratio of binomial coefficients, with $c = 2 \varepsilon$ and
$X = (K s + \beta) / 2$, is at most $2^9 \frac{K}{K - 2} x$. -/
lemma two_pow_mul_add_mul_div_le (hx : 1 ≤ x) (hs : 0 < s) (hK : 2 < K) (hβ : 0 ≤ β) :
    2 ^ 8 * x + (2 * (2 ^ 4 * x / s) * ((K * s + β) / 2) + 1) * (s / ((K * s + β) / 2 - s)) ≤
      2 ^ 9 * (K / (K - 2)) * x := by
  have hd : 0 < (K * s + β) / 2 - s := by grind [mul_pos (sub_pos.2 hK) hs]
  have h1 : (K * s + β) / 2 / ((K * s + β) / 2 - s) ≤ K / (K - 2) := by
    rw [div_le_div_iff₀ hd (by grind)]
    grind
  have h2 : s / ((K * s + β) / 2 - s) ≤ K / (K - 2) := by
    rw [div_le_div_iff₀ hd (by grind)]
    nlinarith [mul_pos (sub_pos.2 hK) hs, mul_nonneg (sub_pos.2 hK).le hβ]
  have h3 : 1 ≤ K / (K - 2) := (one_le_div₀ (by grind)).2 (by grind)
  rw [(by field_simp :
    (2 * (2 ^ 4 * x / s) * ((K * s + β) / 2) + 1) * (s / ((K * s + β) / 2 - s)) =
      2 ^ 5 * (x * ((K * s + β) / 2 / ((K * s + β) / 2 - s))) + s / ((K * s + β) / 2 - s))]
  grind [mul_le_mul_of_nonneg_left h1 (by grind : 0 ≤ x),
    mul_le_mul_of_nonneg_left h3 (by grind : 0 ≤ x),
    mul_le_mul_of_nonneg_left hx (by grind : 0 ≤ K / (K - 2))]

/-- The exponent of Theorem 4.1 with $\lambda = \log s$. The sum of $2^8 x$ and the exponent
$(c (s + 1) + 1)(1 + l)$ from the ratio of binomial coefficients, with $c = 2 \varepsilon$, is at
most $2^9 l x$. Here $l$ stands for $\log s$. -/
lemma two_pow_mul_add_mul_one_add_le {l : ℝ} (hx : 1 ≤ x) (hs : 0 < s)
    (hε : 2 ^ 4 * x / s < 1 / 4) (hl : 1 ≤ l) :
    2 ^ 8 * x + (2 * (2 ^ 4 * x / s) * (s + 1) + 1) * (1 + l) ≤ 2 ^ 9 * l * x := by
  rw [(by field_simp : 2 * (2 ^ 4 * x / s) * (s + 1) = 2 ^ 5 * x + 2 * (2 ^ 4 * x / s))]
  grind [mul_le_mul_of_nonneg_right hε.le (by grind : 0 ≤ 1 + l),
    mul_nonneg (by grind : 0 ≤ x) (by grind : 0 ≤ l - 1),
    mul_nonneg (by grind : 0 ≤ x - 1) (by grind : 0 ≤ l)]

variable {n t : ℕ}

/-- A natural number $t$ with $2^{36} K (\log n)^3 < t$ is at least $2^4$. -/
lemma two_pow_le_natCast_of_lt (hK : 2 ≤ K) (hn : 2 ≤ n) (ht : 2 ^ 36 * K * log n ^ 3 < t) :
    (2 : ℝ) ^ 4 ≤ t := by
  grind [mul_le_mul hK (pow_le_pow_left₀ (by norm_num) (SumsetContainers.half_le_log_natCast hn) 3)
    (by norm_num) (by grind)]

/-- If $2^{36} K (\log n)^3 < t$, then $2 \le \log t$. -/
lemma two_le_log_natCast_of_lt (hK : 2 ≤ K) (hn : 2 ≤ n) (ht : 2 ^ 36 * K * log n ^ 3 < t) :
    2 ≤ log t := by
  grw [← two_pow_le_natCast_of_lt hK hn ht, log_pow]
  grind [(by simpa using SumsetContainers.half_le_log_natCast (n := 2) le_rfl : 1 / 2 ≤ log 2)]

/-- If $2^{36} K (\log n)^3 < t \le n$, then $2 \le \log n$. -/
lemma two_le_log_natCast_of_le (hK : 2 ≤ K) (hn : 2 ≤ n) (htn : t ≤ n)
    (ht : 2 ^ 36 * K * log n ^ 3 < t) : 2 ≤ log n :=
  (two_le_log_natCast_of_lt hK hn ht).trans (log_le_log
    (by grind [two_pow_le_natCast_of_lt hK hn ht]) (Nat.cast_le.2 htn))

/-- If $2^{36} K (\log n)^3 < t \le n$, then $1 \le K^{1/6} t^{5/6} \sqrt{\log n}$. -/
lemma one_le_rpow_mul_rpow_mul_sqrt_log (hK : 2 ≤ K) (hn : 2 ≤ n) (htn : t ≤ n)
    (ht : 2 ^ 36 * K * log n ^ 3 < t) : 1 ≤ K ^ (1 / 6 : ℝ) * t ^ (5 / 6 : ℝ) * √(log n) :=
  one_le_rpow_mul_rpow_mul_sqrt (by grind) (by grind [two_pow_le_natCast_of_lt hK hn ht])
    (by grind [two_le_log_natCast_of_le hK hn htn ht])

/-- If $2^{36} K (\log n)^3 < t \le n$, then $\varepsilon = 2^4 K^{1/6} t^{5/6} \sqrt{\log n} / t$
is less than $1/4$. -/
lemma two_pow_mul_rpow_mul_rpow_mul_sqrt_log_div_lt (hK : 2 ≤ K) (hn : 2 ≤ n) (htn : t ≤ n)
    (ht : 2 ^ 36 * K * log n ^ 3 < t) :
    2 ^ 4 * (K ^ (1 / 6 : ℝ) * t ^ (5 / 6 : ℝ) * √(log n)) / t < 1 / 4 :=
  two_pow_mul_div_lt (by grind [two_pow_le_natCast_of_lt hK hn ht])
    (rpow_mul_rpow_mul_sqrt_pow_six (by grind) (Nat.cast_nonneg t)
      (by grind [two_le_log_natCast_of_le hK hn htn ht])) ht

end GivenDoubling
