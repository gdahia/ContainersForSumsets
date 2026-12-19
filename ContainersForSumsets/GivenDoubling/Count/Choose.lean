/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Lemma

/-!
# Ratios of binomial coefficients

Estimates for the proof of Theorem 4.1 of Campos, *On the number of sets with a given doubling
constant*. For natural numbers `s ≤ N` and `M`, and a real number `0 ≤ D` with `M - N ≤ D`,
`M.choose s ≤ N.choose s * exp (D * ∑ i ∈ range s, ((N : ℝ) - i)⁻¹)`.

Two bounds for the exponent follow. With `N = ⌊X⌋₊` and `M = ⌊(1 + c) * X⌋₊` the exponent is at
most `(c * (s + 1) + 1) * (1 + log s)` when `s ≤ X`, and at most `(c * X + 1) * (s / (X - s))` when
`s < X`.
-/

public section

open Finset Real

namespace GivenDoubling

/-- If `2 ≤ K`, then `s ≤ ⌊K * s / 2⌋₊`. -/
lemma le_floor_mul_div_two {K : ℝ} (hK : 2 ≤ K) (s : ℕ) : s ≤ ⌊K * s / 2⌋₊ :=
  Nat.le_floor (by grind [mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg s)])

/-- If `2 ≤ K`, then `s ≤ ⌊(K * s + β) / 2⌋₊`. -/
lemma le_floor_mul_add_div_two {K : ℝ} (hK : 2 ≤ K) (s β : ℕ) : s ≤ ⌊(K * s + β) / 2⌋₊ := by
  grw [← (by grind [Nat.cast_nonneg (α := ℝ) β] : K * s / 2 ≤ (K * s + β) / 2)]
  exact le_floor_mul_div_two hK s

/-- The recurrence `n.choose (s + 1) * (s + 1) = n.choose s * (n - s)` in the real numbers. -/
private lemma natCast_choose_succ_mul_eq {n s : ℕ} (h : s ≤ n) :
    (n.choose (s + 1) : ℝ) * (s + 1) = n.choose s * (n - s) := by
  rw [← Nat.cast_sub h, ← Nat.cast_add_one]
  exact mod_cast Nat.choose_succ_right_eq n s

/-- The bound `choose_le_choose_mul_exp` with `D = M - N`, for `N ≤ M`. -/
private lemma choose_le_choose_mul_exp_of_le {N M : ℕ} (h : N ≤ M) {s : ℕ} (hs : s ≤ N) :
    M.choose s ≤ N.choose s * exp ((M - N) * ∑ i ∈ range s, ((N : ℝ) - i)⁻¹) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hNs : (0 : ℝ) < N - s := sub_pos.2 (mod_cast hs)
    have he : (M : ℝ) - s ≤ (N - s) * exp ((M - N) * ((N : ℝ) - s)⁻¹) := by
      grw [← add_one_le_exp]
      field_simp
      grind
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < s + 1)
    rw [natCast_choose_succ_mul_eq (by grind), mul_right_comm,
      natCast_choose_succ_mul_eq (by grind), sum_range_succ, mul_add, exp_add]
    grw [ih (by grind), he]
    · grind
    · exact sub_nonneg.2 (mod_cast by grind)

/-- For `s ≤ N` and a real number `0 ≤ D` with `M - N ≤ D`, the ratio of `M.choose s` to
`N.choose s` is at most `exp (D * ∑ i ∈ range s, ((N : ℝ) - i)⁻¹)`. -/
private lemma choose_le_choose_mul_exp {N M s : ℕ} {D : ℝ} (hs : s ≤ N) (hD : 0 ≤ D)
    (hM : (M : ℝ) - N ≤ D) :
    M.choose s ≤ N.choose s * exp (D * ∑ i ∈ range s, ((N : ℝ) - i)⁻¹) := by
  have hsum : 0 ≤ ∑ i ∈ range s, ((N : ℝ) - i)⁻¹ :=
    sum_nonneg fun i hi ↦ inv_nonneg.2 (sub_nonneg.2 (mod_cast by grind))
  obtain h | h := le_total M N
  · grw [h, ← one_le_exp (by positivity), mul_one]
  · grw [choose_le_choose_mul_exp_of_le h hs, hM]

/-- For `s ≤ N`, each of the `s` terms of the sum is at most the last one. -/
private lemma sum_inv_sub_le_mul_inv {N s : ℕ} (hs : s ≤ N) :
    ∑ i ∈ range s, ((N : ℝ) - i)⁻¹ ≤ s * ((N : ℝ) - s + 1)⁻¹ := by
  have hs' : (s : ℝ) ≤ N := mod_cast hs
  grw [sum_le_card_nsmul _ _ ((N : ℝ) - s + 1)⁻¹ ?_]
  · simp
  · intro i hi
    have hi' : (i : ℝ) + 1 ≤ s := mod_cast mem_range.1 hi
    exact inv_anti₀ (by grind) (by grind)

/-- The harmonic number of `s`, summed in the reverse order. -/
private lemma cast_harmonic_eq_sum_inv_sub (s : ℕ) :
    harmonic s = ∑ i ∈ range s, ((s : ℝ) - i)⁻¹ := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [harmonic_succ, Rat.cast_add, ih, sum_range_succ']
    simp [add_sub_add_right_eq_sub]

/-- The bound for the exponent of `choose_le_choose_mul_exp` when `D ≤ c * (N + 1) + 1`. -/
private lemma mul_sum_inv_sub_le {N s : ℕ} {c D : ℝ} (hs : s ≤ N) (hc : 0 ≤ c)
    (hD : D ≤ c * (N + 1) + 1) :
    D * ∑ i ∈ range s, ((N : ℝ) - i)⁻¹ ≤ (c * (s + 1) + 1) * (1 + log s) := by
  have hs' : (s : ℝ) ≤ N := mod_cast hs
  grw [← harmonic_le_one_add_log s, cast_harmonic_eq_sum_inv_sub, mul_sum, mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' : (i : ℝ) + 1 ≤ s := mod_cast mem_range.1 hi
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by grind) (by grind)]
  grw [hD]
  · grind [mul_nonneg (mul_nonneg hc (sub_nonneg.2 hs')) (by positivity : (0 : ℝ) ≤ i + 1)]
  · grind

/-- For `s ≤ X` and `0 ≤ c`, the ratio of `⌊(1 + c) * X⌋₊.choose s` to `⌊X⌋₊.choose s` is at most
`exp ((c * (s + 1) + 1) * (1 + log s))`. -/
lemma choose_floor_le_exp_log_mul_choose_floor {s : ℕ} {X c : ℝ} (hX : s ≤ X) (hc : 0 ≤ c) :
    ⌊(1 + c) * X⌋₊.choose s ≤ exp ((c * (s + 1) + 1) * (1 + log s)) * ⌊X⌋₊.choose s := by
  have hX0 : 0 ≤ X := (Nat.cast_nonneg s).trans hX
  have hs : s ≤ ⌊X⌋₊ := Nat.le_floor hX
  grw [choose_le_choose_mul_exp hs (by positivity : (0 : ℝ) ≤ c * (⌊X⌋₊ + 1) + 1) ?_,
    mul_sum_inv_sub_le hs hc le_rfl, mul_comm]
  grind [Nat.floor_le (by positivity : 0 ≤ (1 + c) * X), Nat.lt_floor_add_one X,
    mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one X).le hc]

/-- For `s < X` and `0 ≤ c`, the ratio of `⌊(1 + c) * X⌋₊.choose s` to `⌊X⌋₊.choose s` is at most
`exp ((c * X + 1) * (s / (X - s)))`. -/
lemma choose_floor_le_exp_div_mul_choose_floor {s : ℕ} {X c : ℝ} (hX : s < X) (hc : 0 ≤ c) :
    ⌊(1 + c) * X⌋₊.choose s ≤ exp ((c * X + 1) * (s / (X - s))) * ⌊X⌋₊.choose s := by
  have hX0 : 0 ≤ X := (Nat.cast_nonneg s).trans hX.le
  have hs : s ≤ ⌊X⌋₊ := Nat.le_floor hX.le
  have hN := Nat.lt_floor_add_one X
  grw [choose_le_choose_mul_exp hs (by positivity : 0 ≤ c * X + 1)
    (by grind [Nat.floor_le (by positivity : 0 ≤ (1 + c) * X)]), sum_inv_sub_le_mul_inv hs,
    div_eq_mul_inv, mul_comm]
  gcongr
  grind

end GivenDoubling
