/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import ContainersForSumsets.GivenDoubling.CountAsymptotic.ErrorTerm
import ContainersForSumsets.Sumset.Numerics

/-!
# The parameter of the proof of the typical structure theorem

The proof of Theorem 5.1 of Campos, *On the number of sets with a given doubling constant*,
applies the container theorem with $\varepsilon = 2^6 (K / s)^{1/6} \sqrt{\log n}$. This file
collects the estimates on $\varepsilon$ that the proof uses. With
$x = K^{1/6} s^{5/6} \sqrt{\log n}$ we have $\varepsilon s = 2^6 x$, the exponent of the container
theorem is at most $\varepsilon s / 4$, and $\varepsilon \le 2^{-14}$ when
$2^{120} K (\log n)^3 \le s$.
-/

public section

open Real

namespace GivenDoubling

/-- The identity $K^{1/6} S^{5/6} = (K / S)^{1/6} S$. -/
private lemma rpow_mul_rpow_eq_div_rpow_mul {K S : ℝ} (hK : 0 ≤ K) (hS : 0 < S) :
    K ^ (1 / 6 : ℝ) * S ^ (5 / 6 : ℝ) = (K / S) ^ (1 / 6 : ℝ) * S := by
  rw [div_rpow hK hS.le, (by norm_num : (5 / 6 : ℝ) = 1 - 1 / 6), rpow_sub hS, rpow_one]
  ring

/-- The sixth power of $u^{1/6}$ is $u$. -/
private lemma rpow_one_sixth_pow_six {u : ℝ} (hu : 0 ≤ u) : (u ^ (1 / 6 : ℝ)) ^ 6 = u := by
  rw [← rpow_natCast, ← rpow_mul hu]
  norm_num

/-- The sixth power of $\sqrt L$ is $L^3$. -/
private lemma sqrt_pow_six {L : ℝ} (hL : 0 ≤ L) : √L ^ 6 = L ^ 3 := by
  rw [(by norm_num : 6 = 2 * 3), pow_mul, sq_sqrt hL]

/-- The power $L^{3/2}$ is $\sqrt L \cdot L$. -/
private lemma rpow_three_halves {L : ℝ} (hL : 0 ≤ L) : L ^ (3 / 2 : ℝ) = √L * L := by
  rw [sqrt_eq_rpow, ← rpow_add_one' hL (by norm_num)]
  norm_num

/-- If $u^6 S = K$ and $2^{120} K L^3 \le S$, then $2^6 u \sqrt L \le 2^{-14}$. -/
private lemma two_pow_mul_mul_sqrt_le {u K S L : ℝ} (hS : 0 < S) (hL : 0 ≤ L)
    (huS : u ^ 6 * S = K) (h : 2 ^ 120 * K * L ^ 3 ≤ S) : 2 ^ 6 * u * √L ≤ 1 / 2 ^ 14 := by
  subst huS
  have h' : 2 ^ 120 * (u ^ 6 * L ^ 3) ≤ 1 :=
    le_of_mul_le_mul_right (by grind : 2 ^ 120 * (u ^ 6 * L ^ 3) * S ≤ 1 * S) hS
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
  rw [mul_pow, mul_pow, sqrt_pow_six hL]
  grind

/-- If $u^6 S = K$ and $m \le K S$, then the exponent of the container theorem with
$\varepsilon = 2^6 u \sqrt L$ is at most $\varepsilon S / 4$. -/
private lemma div_sq_mul_sqrt_mul_rpow_le {u K S L m : ℝ} (hu : 0 < u) (hS : 0 ≤ S)
    (hL : 0 < L) (huS : u ^ 6 * S = K) (hm : m ≤ K * S) :
    2 ^ 16 / (2 ^ 6 * u * √L) ^ 2 * √m * L ^ (3 / 2 : ℝ) ≤ 2 ^ 6 * u * √L * S / 4 := by
  subst huS
  have hm' : √m ≤ u ^ 3 * S := sqrt_le_iff.2 ⟨by positivity, hm.trans_eq (by ring)⟩
  rw [rpow_three_halves hL.le, mul_pow, sq_sqrt hL.le, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  grind [mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ √L * L)]

/-- If $u^6 S = K$ with $2 \le K$, $1 \le S$ and $1 \le L$, then
$2^{37} S^5 \le (2^6 u \sqrt L S)^6$. -/
private lemma two_pow_mul_pow_le {u K S L : ℝ} (hK : 2 ≤ K) (hS : 1 ≤ S) (hL : 1 ≤ L)
    (huS : u ^ 6 * S = K) : 2 ^ 37 * S ^ 5 ≤ (2 ^ 6 * u * √L * S) ^ 6 := by
  subst huS
  have hKL : 2 * 1 ≤ u ^ 6 * S * L ^ 3 := mul_le_mul hK (one_le_pow₀ hL) zero_le_one (by grind)
  rw [mul_pow, mul_pow, mul_pow, sqrt_pow_six (by grind)]
  grind [mul_le_mul_of_nonneg_right hKL (by positivity : 0 ≤ S ^ 5)]

/-- If $2^{37} S^5 \le y^6$ and $1 \le S$, then $32 \le y$ and $S \le e^y$. -/
private lemma le_and_le_exp_of_pow_le {S y : ℝ} (hS : 1 ≤ S) (hy : 0 ≤ y)
    (h : 2 ^ 37 * S ^ 5 ≤ y ^ 6) : 32 ≤ y ∧ S ≤ exp y := by
  have hS5 : S ≤ S ^ 5 := le_self_pow₀ hS (by norm_num)
  refine ⟨le_of_pow_le_pow_left₀ (n := 6) (by norm_num) hy (by grind),
    le_trans ?_ (pow_div_factorial_le_exp y hy 6)⟩
  rw [le_div_iff₀ (by positivity)]
  norm_num [Nat.factorial]
  grind

/-- The bound $e^4 \le 81$. -/
private lemma exp_four_le : exp 4 ≤ 81 := by
  have h := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 4
  rw [← exp_nat_mul, Nat.cast_ofNat, mul_one] at h
  exact h.trans_eq (by norm_num)

/-- If $s < n$ and $2^{120} K (\log n)^3 \le s$ with $2 \le K$ and $0 < s$, then
$4 \le \log n$. -/
lemma four_le_log {n s : ℕ} {K : ℝ} (hK : 2 ≤ K) (hs : 0 < s) (hsn : s < n)
    (h : 2 ^ 120 * K * log n ^ 3 ≤ s) : 4 ≤ log n := by
  have hKL : 2 * (1 / 2 : ℝ) ^ 3 ≤ K * log n ^ 3 := mul_le_mul hK
    (pow_le_pow_left₀ (by norm_num) (SumsetContainers.half_le_log_natCast (by grind)) 3)
    (by norm_num) (by grind)
  rw [le_log_iff_exp_le (Nat.cast_pos.2 (by grind))]
  grind [exp_four_le, (mod_cast hsn : (s : ℝ) < n)]

/-- The parameter $\varepsilon = 2^6 (K / s)^{1/6} \sqrt{\log n}$ of the proof of Theorem 5.1 and
the estimates that it satisfies. -/
lemma exists_parameter {n s : ℕ} {K : ℝ} (hK : 2 ≤ K) (hs : 0 < s) (hsn : s < n)
    (h : 2 ^ 120 * K * log n ^ 3 ≤ s) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ^ 14 ∧ 32 ≤ ε * s ∧ (s : ℝ) ≤ exp (ε * s) ∧
      K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log n) = ε * s / 2 ^ 6 ∧
      K ^ (7 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log n) = K * (ε * s / 2 ^ 6) ∧
      ∀ m : ℝ, m ≤ K * s → 2 ^ 16 / ε ^ 2 * √m * log n ^ (3 / 2 : ℝ) ≤ ε * s / 4 := by
  have hL := four_le_log hK hs hsn h
  have hS : (1 : ℝ) ≤ s := mod_cast hs
  have huS : ((K / s) ^ (1 / 6 : ℝ)) ^ 6 * s = K := by
    rw [rpow_one_sixth_pow_six (by positivity)]
    field_simp
  have hx := rpow_mul_rpow_eq_div_rpow_mul (by grind : 0 ≤ K) (by grind : (0 : ℝ) < s)
  obtain ⟨hεs, hexp⟩ := le_and_le_exp_of_pow_le hS (by positivity)
    (two_pow_mul_pow_le (L := log n) hK hS (by grind) huS)
  refine ⟨2 ^ 6 * (K / s) ^ (1 / 6 : ℝ) * √(log n), by positivity,
    two_pow_mul_mul_sqrt_le (by grind) (by grind) huS h, hεs, hexp, ?_, ?_,
    fun m hm ↦ div_sq_mul_sqrt_mul_rpow_le (by positivity) (by grind) (by grind) huS hm⟩
  · rw [hx]
    ring
  · rw [rpow_seven_sixths (by grind), mul_assoc K, mul_assoc K, hx]
    ring

end GivenDoubling
