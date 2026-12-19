/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.Complex.Exponential
import ContainersForSumsets.GivenDoubling.Count.Choose
import ContainersForSumsets.GivenDoubling.CountAsymptotic.Numerics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Lemma

/-!
# Ratios of binomial coefficients with close upper arguments

The asymptotic counting theorems of Campos, *On the number of sets with a given doubling
constant*, compare `N'.choose s` with `N.choose s` for `s ≤ N ≤ N'`. For `s ≤ N`,
`(N + a).choose s ≤ (s + a).choose s * N.choose s`, and `(s + a).choose s ≤ exp (3 * θ * s)` when
`a ≤ θ ^ 2 * s`. This file proves these bounds and applies them to `N = ⌊(K * s + β) / 2⌋₊` and to
`N = ⌊K * s / 2⌋₊`.
-/

public section

open Real

namespace GivenDoubling

/-- For `s ≤ N`, adding `a` to the upper argument costs at most a factor of
`(s + a).choose s`. -/
private lemma choose_add_le_choose_add_mul_choose {N s : ℕ} (h : s ≤ N) (a : ℕ) :
    (N + a).choose s ≤ (s + a).choose s * N.choose s := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le h
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 := Nat.choose_mul_succ_eq (s + M + a) s
    have h2 := Nat.choose_mul_succ_eq (s + a) s
    rw [(by grind : s + M + a + 1 - s = M + a + 1)] at h1
    rw [(by grind : s + a + 1 - s = a + 1)] at h2
    refine Nat.le_of_mul_le_mul_right (c := (M + a + 1) * (a + 1)) ?_ (by positivity)
    rw [← add_assoc, ← add_assoc, ← mul_assoc, ← h1, mul_assoc]
    grw [ih, Nat.le.intro (k := s * M) (by ring :
      (s + M + a + 1) * (a + 1) + s * M = (s + a + 1) * (M + a + 1))]
    exact le_of_eq (by linear_combination ((s + M).choose s * (M + a + 1)) * h2)

/-- For every `0 < θ`, `n.choose a ≤ exp (θ * n + a / θ)`. -/
private lemma natCast_choose_le_exp {θ : ℝ} (hθ : 0 < θ) (n a : ℕ) :
    n.choose a ≤ exp (θ * n + a / θ) := by
  rw [exp_add, div_eq_mul_one_div (a : ℝ), exp_natCast_mul]
  grw [Nat.choose_le_pow_div a n, ← pow_div_factorial_le_exp (θ * n) (by positivity) a,
    ← (by grind [add_one_le_exp (1 / θ)] : 1 / θ ≤ exp (1 / θ))]
  rw [mul_pow, one_div, inv_pow]
  field_simp
  rfl

/-- For `s ≤ N` and `a ≤ θ ^ 2 * s`, adding `a` to the upper argument costs at most a factor of
`exp (3 * θ * s)`. -/
private lemma natCast_choose_add_le_exp_mul_choose {θ : ℝ} {N s a : ℕ} (hθ : 0 < θ)
    (hθ' : θ ≤ 1) (h : s ≤ N) (ha : a ≤ θ ^ 2 * s) :
    (N + a).choose s ≤ exp (3 * θ * s) * N.choose s := by
  grw [choose_add_le_choose_add_mul_choose h a]
  rw [Nat.cast_mul, Nat.choose_symm_add]
  grw [natCast_choose_le_exp hθ (s + a) a]
  rw [Nat.cast_add]
  grw [mul_add_add_div_le hθ hθ' (Nat.cast_nonneg a) ha]

/-- Replacing `K` by `K + θ ^ 2` in `⌊(K * s + β) / 2⌋₊.choose s` costs a factor of at most
`exp (3 * θ * s)` when `2 ≤ θ ^ 2 * s`. -/
lemma natCast_choose_floor_le_exp_mul_choose_floor {θ K : ℝ} {s β : ℕ} (hθ : 0 < θ)
    (hθ' : θ ≤ 1) (hK : 2 ≤ K) (hs : 2 ≤ θ ^ 2 * s) :
    ⌊((K + θ ^ 2) * s + β) / 2⌋₊.choose s ≤
      exp (3 * θ * s) * ⌊(K * s + β) / 2⌋₊.choose s := by
  grw [← natCast_choose_add_le_exp_mul_choose (a := ⌈θ ^ 2 * s / 2⌉₊) hθ hθ'
    (le_floor_mul_add_div_two hK s β) (by grind [Nat.ceil_lt_add_one (by positivity :
      0 ≤ θ ^ 2 * s / 2)]), ← Nat.floor_add_natCast (by positivity)]
  gcongr
  grind [Nat.le_ceil (θ ^ 2 * s / 2)]

/-- If `2 ≤ K`, then replacing `K * s` by `K * s + 1` in `⌊K * s / 2⌋₊.choose s` costs a factor of
at most `s + 1`. -/
lemma natCast_choose_floor_add_one_le {K : ℝ} (hK : 2 ≤ K) (s : ℕ) :
    ⌊(K * s + 1) / 2⌋₊.choose s ≤ ((s : ℝ) + 1) * ⌊K * s / 2⌋₊.choose s := by
  have h := choose_add_le_choose_add_mul_choose (le_floor_mul_div_two hK s) 1
  rw [Nat.choose_succ_self_right, ← Nat.floor_add_one (by positivity)] at h
  grw [(by grind : (K * s + 1) / 2 ≤ K * s / 2 + 1)]
  exact_mod_cast h

end GivenDoubling
