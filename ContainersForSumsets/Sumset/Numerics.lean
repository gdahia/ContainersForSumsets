/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Real estimates for the containers for sumsets

The estimates on real numbers used in the proof of Theorem 4.2 of Campos, *On the number of sets
with a given doubling constant*. They bound the exponents `2 * m * L` and `7 * b * D * L` by
`2 ^ 16 / ε ^ 2 * √m * L ^ (3 / 2)`, where `L` stands for `log #Y`, and they show that a pair
that has grown or shrunk often enough has left the range of the iteration.
-/

public section

open Real

namespace SumsetContainers

/-- A natural number that is at most `n ^ k` is at most `exp x` when `k * log n ≤ x`. -/
lemma natCast_le_exp_of_le_pow {N n k : ℕ} {x : ℝ} (hn : 0 < n) (h : N ≤ n ^ k)
    (hx : k * log n ≤ x) : (N : ℝ) ≤ exp x := by
  refine ((Nat.cast_le.2 h).trans_eq ?_).trans (exp_le_exp.2 hx)
  rw [exp_nat_mul, exp_log (mod_cast hn), Nat.cast_pow]

/-- The logarithm of a natural number that is at least `2` is at least `1 / 2`. -/
lemma half_le_log_natCast {n : ℕ} (hn : 2 ≤ n) : 1 / 2 ≤ log n := by
  have hn' : (2 : ℝ) ≤ n := mod_cast hn
  grind [one_sub_inv_le_log_of_pos (two_pos.trans_le hn'), inv_anti₀ two_pos hn']

/-- The power `L ^ (3 / 2)` is `√L * L`. -/
private lemma rpow_three_halves {L : ℝ} (hL : 0 ≤ L) : L ^ (3 / 2 : ℝ) = √L * L := by
  rw [sqrt_eq_rpow, ← rpow_add_one' hL (by norm_num)]
  norm_num

/-- The exponent `2 * m * L` of the case of small `m` is at most the exponent of
Theorem 4.2. -/
lemma two_mul_mul_le {ε L m : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (hL : 0 ≤ L) (hm : 0 ≤ m)
    (hmL : m ≤ 2 ^ 20 / ε ^ 2 * L) : 2 * m * L ≤ 2 ^ 16 / ε ^ 2 * √m * L ^ (3 / 2 : ℝ) := by
  have hs : √m ≤ 2 ^ 10 / ε * √L :=
    sqrt_le_iff.2 ⟨by positivity, by rwa [mul_pow, div_pow, sq_sqrt hL, ← pow_mul]⟩
  have h : 2 ^ 11 / ε ≤ 2 ^ 16 / ε ^ 2 := by
    rw [div_le_div_iff₀ hε (by positivity)]
    nlinarith
  have h' : 2 * √m ≤ 2 ^ 16 / ε ^ 2 * √L := by
    grind [mul_le_mul_of_nonneg_right h (sqrt_nonneg L)]
  rw [rpow_three_halves hL]
  nth_rw 1 [← mul_self_sqrt hm]
  grind [mul_le_mul_of_nonneg_right h' (mul_nonneg (sqrt_nonneg m) hL)]

/-- The bound on `7 * b * D * L` in terms of `u = 1 / ε ^ 2` and `w = √(m / L)`. -/
private lemma seven_mul_mul_mul_le_aux {u L w b D : ℝ} (hu : 16 ≤ u) (hL : 1 / 2 ≤ L)
    (hw : 2 ^ 12 ≤ w) (hb : b ≤ w + 1) (hD : 0 ≤ D)
    (hD' : D ≤ 2 ^ 13 * (L * u) + 2 ^ 8 * (L * u) + 1) :
    7 * b * D * L ≤ 2 ^ 16 * u * w * (L * L) := by
  have h1 : b ≤ (1 + 2⁻¹ ^ 12) * w := by grind
  have h2 : D ≤ (2 ^ 13 + 2 ^ 8 + 1) * (L * u) := by nlinarith
  have h := mul_le_mul h1 h2 hD (by positivity)
  have h' : 0 ≤ w * (L * u) * L := by positivity
  grind [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ L)]

/-- The exponent `7 * b * D * L` of the iteration, with `b ≤ √(m / L) + 1` and
`D ≤ L / (2 ^ (-13) * ε ^ 2) + L / (2 ^ (-8) * ε ^ 2) + 1`, is at most the exponent of
Theorem 4.2 when `m` is large. -/
lemma seven_mul_mul_mul_le {ε L m b D : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (hL : 1 / 2 ≤ L)
    (hm : 2 ^ 20 / ε ^ 2 * L < m) (hb : b ≤ √(m / L) + 1) (hD : 0 ≤ D)
    (hD' : D ≤ L / (2⁻¹ ^ 13 * ε ^ 2) + L / (2⁻¹ ^ 8 * ε ^ 2) + 1) :
    7 * b * D * L ≤ 2 ^ 16 / ε ^ 2 * √m * L ^ (3 / 2 : ℝ) := by
  have hL0 : 0 < L := by grind
  have hu : 16 ≤ (ε ^ 2)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by positivity)]
    nlinarith
  rw [div_eq_mul_inv] at hm ⊢
  have hw : 2 ^ 12 ≤ √(m / L) := by
    rw [le_sqrt' (by norm_num), le_div_iff₀ hL0]
    grind [mul_le_mul_of_nonneg_right hu hL0.le]
  have hm' : √m = √(m / L) * √L := by rw [← sqrt_mul' _ hL0.le, div_mul_cancel₀ _ hL0.ne']
  rw [rpow_three_halves hL0.le, hm']
  refine (seven_mul_mul_mul_le_aux hu hL hw hb hD (hD'.trans_eq ?_)).trans_eq ?_
  · field_simp
  · nth_rw 3 [← mul_self_sqrt hL0.le]
    ring

/-- A set of size at least `g * (δ * (m / L))` with `g > L / δ` has more than `m` elements. -/
lemma lt_of_div_lt_of_mul_le {δ L m g a : ℝ} (hδ : 0 < δ) (hL : 0 < L) (hm : 0 < m)
    (hg : L / δ < g) (ha : g * (δ * (m / L)) ≤ a) : m < a := by
  rw [div_lt_iff₀ hδ] at hg
  have h : L * (m / L) = m := by field_simp
  grind [mul_lt_mul_of_pos_right hg (div_pos hm hL)]

/-- A set of size at most `(1 - δ) ^ s * n` with `s > log n / δ` has less than one element. -/
lemma lt_one_of_le_pow_mul {δ n c : ℝ} {s : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hn : 0 < n)
    (hs : log n / δ < s) (hc : c ≤ (1 - δ) ^ s * n) : c < 1 := by
  rw [div_lt_iff₀ hδ] at hs
  have h1 : (1 - δ) ^ s ≤ exp (-δ) ^ s :=
    pow_le_pow_left₀ (by grind) (one_sub_le_exp_neg δ) s
  have h2 : exp (s * -δ) < exp (-log n) := exp_lt_exp.2 (by grind)
  rw [← exp_nat_mul] at h1
  rw [exp_neg, exp_log hn] at h2
  exact hc.trans_lt ((mul_lt_mul_of_pos_right (h1.trans_lt h2) hn).trans_eq
    (inv_mul_cancel₀ hn.ne'))

end SumsetContainers
