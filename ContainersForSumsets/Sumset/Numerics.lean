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
# Real estimates for the containers for sumsets

The estimates on real numbers used in the proof of Theorem 4.2 of Campos, *On the number of sets
with a given doubling constant*. Write `L` for `log #Y`. They bound the exponents `2 * m * L` and
`7 * b * D * L` by `2 ^ 16 / ε ^ 2 * √m * L ^ (3 / 2)`, and they show that a pair that has grown or
shrunk often enough has left the range of the iteration.
-/

public section

open Real

namespace SumsetContainers

/-- A natural number that is at most `n ^ k` is at most `exp x` when `k * log n ≤ x`. -/
lemma natCast_le_exp_of_le_pow {N n k : ℕ} {x : ℝ} (hn : 0 < n) (h : N ≤ n ^ k)
    (hx : k * log n ≤ x) : N ≤ exp x := by
  grw [h, ← hx]
  rw [exp_natCast_mul, exp_log (mod_cast hn), Nat.cast_pow]

/-- The logarithm of a natural number `2 ≤ n` is at least `1 / 2`. -/
lemma half_le_log_natCast {n : ℕ} (hn : 2 ≤ n) : 1 / 2 ≤ log n := by
  have hn' : (2 : ℝ) ≤ n := mod_cast hn
  grind [one_sub_inv_le_log_of_pos (two_pos.trans_le hn'), inv_anti₀ two_pos hn']

/-- If `0 < ε` and `ε < 1 / 4`, then `2 ^ 24 ≤ 2 ^ 20 / ε ^ 2`. -/
lemma two_pow_le_div {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) :
    2 ^ 24 ≤ 2 ^ 20 / ε ^ 2 :=
  (le_div_iff₀ (by positivity)).2 (by nlinarith)

/-- If `16 ≤ q`, then `b = ⌈√q⌉₊` is positive, `b ≤ q / 2` and `q ≤ b ^ 2`. -/
lemma ceil_sqrt_bounds {q : ℝ} (hq : 16 ≤ q) :
    0 < ⌈√q⌉₊ ∧ ⌈√q⌉₊ ≤ q / 2 ∧ q ≤ ⌈√q⌉₊ ^ 2 := by
  have h := sq_sqrt (by linarith : 0 ≤ q)
  have h₄ : 4 ≤ √q := (le_sqrt' (by norm_num)).2 (by linarith)
  refine ⟨Nat.ceil_pos.2 (by linarith), ?_, ?_⟩
  · nlinarith [Nat.ceil_lt_add_one (sqrt_nonneg q)]
  · grw [← Nat.le_ceil, h]

/-- The power `L ^ (3 / 2)` is `√L * L`. -/
lemma rpow_three_halves {L : ℝ} (hL : 0 ≤ L) : L ^ (3 / 2 : ℝ) = √L * L := by
  rw [sqrt_eq_rpow, ← rpow_add_one' hL (by norm_num)]
  norm_num

/-- The exponent `2 * m * L` of the case of small `m` is at most the exponent of Theorem 4.2. -/
lemma two_mul_mul_le {ε L m : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (hL : 0 ≤ L) (hm : 0 ≤ m)
    (hmL : m ≤ 2 ^ 20 / ε ^ 2 * L) : 2 * m * L ≤ 2 ^ 16 / ε ^ 2 * √m * L ^ (3 / 2 : ℝ) := by
  have hs : √m ≤ 2 ^ 10 / ε * √L :=
    sqrt_le_iff.2 ⟨by positivity, by rwa [mul_pow, div_pow, sq_sqrt hL, ← pow_mul]⟩
  have h : 2 ^ 11 / ε ≤ 2 ^ 16 / ε ^ 2 := by
    rw [div_le_div_iff₀ hε (by positivity)]
    nlinarith
  have h' : 2 * √m ≤ 2 ^ 16 / ε ^ 2 * √L := by
    grw [hs, ← h]
    exact le_of_eq (by ring)
  rw [rpow_three_halves hL]
  nth_rw 1 [← mul_self_sqrt hm]
  linarith [mul_le_mul_of_nonneg_right h' (mul_nonneg (sqrt_nonneg m) hL)]

/-- The bound of `seven_mul_mul_mul_le` in terms of `u = (ε ^ 2)⁻¹` and `w = √(m / L)`. -/
private lemma seven_mul_mul_mul_le_of_le_add_one {u L w b D : ℝ} (hu : 16 ≤ u) (hL : 1 / 2 ≤ L)
    (hw : 2 ^ 12 ≤ w) (hb : b ≤ w + 1) (hD : 0 ≤ D)
    (hD' : D ≤ 2 ^ 13 * (L * u) + 2 ^ 8 * (L * u) + 1) :
    7 * b * D * L ≤ 2 ^ 16 * u * w * (L * L) := by
  have h : b * D ≤ (1 + 2⁻¹ ^ 12) * w * ((2 ^ 13 + 2 ^ 8 + 1) * (L * u)) :=
    mul_le_mul (by linarith) (by nlinarith) hD (by positivity)
  linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ L),
    (by positivity : 0 ≤ w * (L * u) * L)]

/-- The exponent `7 * b * D * L` of the iteration is at most the exponent of Theorem 4.2 when `m`
is large. -/
lemma seven_mul_mul_mul_le {ε L m b D : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (hL : 1 / 2 ≤ L)
    (hm : 2 ^ 20 / ε ^ 2 * L < m) (hb : b ≤ √(m / L) + 1) (hD : 0 ≤ D)
    (hD' : D ≤ L / (2⁻¹ ^ 13 * ε ^ 2) + L / (2⁻¹ ^ 8 * ε ^ 2) + 1) :
    7 * b * D * L ≤ 2 ^ 16 / ε ^ 2 * √m * L ^ (3 / 2 : ℝ) := by
  have hL0 : 0 < L := by linarith
  have hu : 16 ≤ (ε ^ 2)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by positivity)]
    nlinarith
  rw [div_eq_mul_inv] at hm ⊢
  have hw : 2 ^ 12 ≤ √(m / L) := by
    rw [le_sqrt' (by norm_num), le_div_iff₀ hL0]
    linarith [mul_le_mul_of_nonneg_right hu hL0.le]
  rw [rpow_three_halves hL0.le, ← div_mul_cancel₀ m hL0.ne', sqrt_mul' _ hL0.le]
  grw [seven_mul_mul_mul_le_of_le_add_one hu hL hw hb hD (by field_simp at hD' ⊢; exact hD')]
  linear_combination -(2 ^ 16 * (ε ^ 2)⁻¹ * √(m / L) * L) * mul_self_sqrt hL0.le

/-- A set of size at least `g * (δ * (m / L))` with `L / δ < g` has more than `m` elements. -/
lemma lt_of_div_lt_of_mul_le {δ L m g a : ℝ} (hδ : 0 < δ) (hL : 0 < L) (hm : 0 < m)
    (hg : L / δ < g) (ha : g * (δ * (m / L)) ≤ a) : m < a := by
  rw [div_lt_iff₀ hδ] at hg
  grind [mul_lt_mul_of_pos_right hg (div_pos hm hL), mul_div_cancel₀ m hL.ne']

/-- A set of size at most `(1 - δ) ^ s * n` with `log n / δ < s` has less than one element. -/
lemma lt_one_of_le_pow_mul {δ n c : ℝ} {s : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hn : 0 < n)
    (hs : log n / δ < s) (hc : c ≤ (1 - δ) ^ s * n) : c < 1 := by
  rw [div_lt_iff₀ hδ] at hs
  have h : (1 - δ) ^ s < n⁻¹ := by
    grw [one_sub_le_exp_neg δ, ← exp_natCast_mul]
    rw [← exp_log hn, ← exp_neg]
    exact exp_lt_exp.2 (by grind)
  grw [hc, h, inv_mul_cancel₀ hn.ne']

end SumsetContainers
