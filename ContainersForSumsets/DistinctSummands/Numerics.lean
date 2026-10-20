/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ContainersForSumsets.Sumset.Numerics
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity.Finset

/-!
# Estimates for the containers for sumsets with distinct summands

The estimates on natural and real numbers used in the proof of the container theorem for sumsets
$A + B$. Here $n$ stands for a bound on $|Y_1| + |Y_2|$, $L$ for $\log n$, $q$ for $m / L$ and
$b$ for $\lceil \sqrt q \rceil$. They bound the number of children of a triple, the exponents
$2 m L$ and $6 b D L$ by $2^{24} \varepsilon^{-2} \sqrt m L^{3/2}$, and they show that a set that
has shrunk often enough is empty.
-/

public section

open Real

namespace DistinctSummands

/-- If $a + b \le n$ and $n \ge 2$ then $2ab + 1 \le n^2$. -/
lemma two_mul_mul_add_one_le_sq {a b n : ℕ} (hn : 2 ≤ n) (h : a + b ≤ n) :
    2 * (a * b) + 1 ≤ n ^ 2 := by
  nlinarith [four_mul_le_sq_add a b, Nat.pow_le_pow_left h 2, Nat.pow_le_pow_left hn 2]

/-- If $a + b \le n$ and $n \ge 2$ then $(a + 1)(b + 1) \le n^2$. -/
lemma add_one_mul_add_one_le_sq {a b n : ℕ} (hn : 2 ≤ n) (h : a + b ≤ n) :
    (a + 1) * (b + 1) ≤ n ^ 2 := by
  nlinarith [four_mul_le_sq_add a b, Nat.pow_le_pow_left h 2, Nat.mul_le_mul hn hn,
    Nat.mul_le_mul hn h]

/-- If $m \le a^2 L$ then $\lceil \sqrt{m / L} \rceil \le a$. -/
lemma ceil_sqrt_div_le {a : ℕ} {m L : ℝ} (hL : 0 < L) (h : m ≤ a ^ 2 * L) : ⌈√(m / L)⌉₊ ≤ a :=
  Nat.ceil_le.2 (sqrt_le_iff.2 ⟨a.cast_nonneg, (div_le_iff₀ hL).2 h⟩)

/-- The constant of the container lemma for hypergraphs with two uniform parts, with $r_0 = 1$
and $R = \varepsilon^{-2}$, is $2^{-14} \varepsilon^2$. -/
lemma two_inv_pow_div_eq (ε : ℝ) :
    (2⁻¹ : ℝ) ^ ((1 + 3) * (1 + 2)) / (4 * (1 / ε ^ 2)) = 2⁻¹ ^ 14 * ε ^ 2 := by
  rw [mul_one_div, div_div_eq_mul_div]
  ring

/-- The exponent $2 m L$ of the case of small $m$ is at most the exponent of the container
theorem. -/
lemma two_mul_mul_le {ε L m : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (hL : 0 ≤ L) (hm : 0 ≤ m)
    (hmL : m ≤ 2 ^ 20 / ε ^ 2 * L) : 2 * m * L ≤ 2 ^ 24 / ε ^ 2 * √m * L ^ (3 / 2 : ℝ) := by
  refine (SumsetContainers.two_mul_mul_le hε hε' hL hm hmL).trans ?_
  gcongr <;> norm_num

/-- The exponent $6 b D L$ of the iteration, with $b \le \sqrt{m / L} + 1$ and
$D \le 3 L / (2^{-14} \varepsilon^2) + 1$, is at most the exponent of the container theorem when
$m$ is large. -/
lemma six_mul_mul_mul_le {ε L m b D : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (hL : 1 / 2 ≤ L)
    (hm : 2 ^ 20 / ε ^ 2 * L < m) (hb₀ : 0 ≤ b) (hb : b ≤ √(m / L) + 1)
    (hD : D ≤ 3 * (L / (2⁻¹ ^ 14 * ε ^ 2)) + 1) :
    6 * b * D * L ≤ 2 ^ 24 / ε ^ 2 * √m * L ^ (3 / 2 : ℝ) := by
  have h := SumsetContainers.seven_mul_mul_mul_le hε hε' hL hm hb
    (D := L / (2⁻¹ ^ 13 * ε ^ 2) + L / (2⁻¹ ^ 8 * ε ^ 2) + 1) (by positivity) le_rfl
  have hA : 3 * (L / (2⁻¹ ^ 14 * ε ^ 2)) = 6 * (L / (2⁻¹ ^ 13 * ε ^ 2)) := by
    field_simp
    norm_num
  have hbL : 0 ≤ b * L := by positivity
  rw [hA] at hD
  rw [(by ring : 2 ^ 24 / ε ^ 2 * √m * L ^ (3 / 2 : ℝ) =
    2 ^ 8 * (2 ^ 16 / ε ^ 2 * √m * L ^ (3 / 2 : ℝ)))]
  linarith [mul_le_mul_of_nonneg_left hD hbL,
    mul_nonneg hbL (by positivity : 0 ≤ L / (2⁻¹ ^ 13 * ε ^ 2)),
    mul_nonneg hbL (by positivity : 0 ≤ L / (2⁻¹ ^ 8 * ε ^ 2))]

/-- A set of size at most $(1 - \delta)^s y$ with $y \le n$ and $s > \log n / \delta$ is
empty. -/
lemma eq_zero_of_le_pow_mul {δ : ℝ} {c y n s : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hy : y ≤ n)
    (hs : log n / δ < s) (hc : (c : ℝ) ≤ (1 - δ) ^ s * y) : c = 0 := by
  obtain rfl | hy₀ := y.eq_zero_or_pos
  · simpa using hc
  · exact Nat.lt_one_iff.1 (mod_cast SumsetContainers.lt_one_of_le_pow_mul hδ hδ'
      (Nat.cast_pos.2 hy₀) (lt_of_le_of_lt (by gcongr : log y / δ ≤ log n / δ) hs) hc)

end DistinctSummands
