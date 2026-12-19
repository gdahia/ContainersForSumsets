/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Lemma

/-!
# Comparing binomial coefficients

Estimates for binomial coefficients used in the proof of Theorem 5.1 of Campos, *On the number of
sets with a given doubling constant*. They compare `b.choose c` with `N.choose c` when `b` is close
to `N`, and `N.choose (s - j)` with `N.choose s` when `s` is small compared to `N`.
-/

public section

open Finset Real

namespace GivenDoubling

/-- If `b - i ≤ ρ * (N - i)` for all `i < c`, then the ratio of the descending factorials of `b` and
`N` is at most `ρ ^ c`. -/
private lemma cast_descFactorial_le_pow_mul_descFactorial {b N c : ℕ} {ρ : ℝ}
    (h : ∀ i < c, (b - i : ℕ) ≤ ρ * (N - i : ℕ)) :
    b.descFactorial c ≤ ρ ^ c * N.descFactorial c := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    Nat.cast_prod]
  grw [prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) fun i hi ↦ h i (mem_range.1 hi)]
  rw [prod_mul_distrib, prod_const, card_range]

/-- If `b - i ≤ ρ * (N - i)` for all `i < c`, then `b.choose c ≤ ρ ^ c * N.choose c`. -/
private lemma cast_choose_le_pow_mul_choose {b N c : ℕ} {ρ : ℝ}
    (h : ∀ i < c, (b - i : ℕ) ≤ ρ * (N - i : ℕ)) : b.choose c ≤ ρ ^ c * N.choose c := by
  have h' := cast_descFactorial_le_pow_mul_descFactorial h
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul, mul_left_comm] at h'
  exact le_of_mul_le_mul_left h' (by positivity)

/-- For `c + j ≤ s`, the ratio of `N.choose c` to `N.choose (c + j)` is at most
`(s / (N - s)) ^ j`. -/
private lemma choose_mul_sub_pow_le {N s c : ℕ} (j : ℕ) (h : c + j ≤ s) :
    N.choose c * (N - s) ^ j ≤ N.choose (c + j) * s ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← add_assoc]
    grw [ih (by grind), (by grind : N - s ≤ N - (c + j))]
    rw [mul_right_comm, ← Nat.choose_succ_right_eq]
    grw [(by grind : c + j + 1 ≤ s)]
    grind

/-- For `j ≤ s` and `s ≤ N`, the ratio of `N.choose (s - j)` to `N.choose s` is at most
`(s / (N - s)) ^ j`. -/
private lemma cast_choose_sub_mul_pow_le {N s j : ℕ} (hjs : j ≤ s) (hs : s ≤ N) :
    N.choose (s - j) * ((N : ℝ) - s) ^ j ≤ N.choose s * s ^ j := by
  have h := choose_mul_sub_pow_le (N := N) (s := s) (c := s - j) j (by grind)
  rw [Nat.sub_add_cancel hjs] at h
  rw [← Nat.cast_sub hs]
  exact_mod_cast h

/-- The bound `τ.choose j ≤ (τ * exp 1 / j) ^ j`, without division. -/
private lemma cast_choose_mul_pow_le (τ j : ℕ) :
    τ.choose j * (j : ℝ) ^ j ≤ τ ^ j * exp j := by
  grw [Nat.choose_le_pow_div j τ, ← pow_div_factorial_le_exp _ (Nat.cast_nonneg j) j]
  rw [div_mul_eq_mul_div, mul_div_assoc]

/-- For `M ≤ N` and `i < N`, the ratio of `M - i` to `N - i` is at most `M / N`. -/
private lemma cast_sub_le_div_mul_cast_sub {M N i : ℕ} (hMN : M ≤ N) (hi : i < N) :
    (M - i : ℕ) ≤ (M / N : ℝ) * (N - i : ℕ) := by
  rw [Nat.cast_sub hi.le, div_mul_eq_mul_div, le_div_iff₀ (mod_cast i.zero_le.trans_lt hi)]
  obtain h | h := le_total i M
  · rw [Nat.cast_sub h]
    grind [mul_le_mul_of_nonneg_left (mod_cast hMN : (M : ℝ) ≤ N) (Nat.cast_nonneg (α := ℝ) i)]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg M) (sub_nonneg.2 (mod_cast hi.le))

/-- If `M ≤ (1 - ε) * (N + 1)` and `s ≤ N`, then `(M / N) ^ s ≤ exp (1 - ε * s)`. -/
private lemma div_pow_le_exp {M N ε : ℝ} {s : ℕ} (hN : 0 < N) (hM : 0 ≤ M)
    (hs : s ≤ N) (h : M ≤ (1 - ε) * (N + 1)) : (M / N) ^ s ≤ exp (1 - ε * s) := by
  have h' : M / N ≤ exp (-ε + 1 / N) := by
    rw [div_le_iff₀ hN, exp_add]
    grw [h, one_sub_le_exp_neg ε, ← add_one_le_exp (1 / N)]
    field_simp
    grind
  grw [h', ← exp_natCast_mul]
  rw [exp_le_exp, mul_add, mul_one_div]
  grind [(div_le_one hN).2 hs]

/-- If `M ≤ N`, `M ≤ (1 - ε) * (N + 1)` and `s ≤ N`, then the ratio of `M.choose s` to `N.choose s`
is at most `exp (1 - ε * s)`. -/
lemma cast_choose_le_exp_mul_choose {M N s : ℕ} {ε : ℝ} (hN : 0 < N) (hMN : M ≤ N) (hs : s ≤ N)
    (h : M ≤ (1 - ε) * (N + 1)) : M.choose s ≤ exp (1 - ε * s) * N.choose s := by
  grw [cast_choose_le_pow_mul_choose fun i hi ↦ cast_sub_le_div_mul_cast_sub hMN (hi.trans_le hs),
    div_pow_le_exp (mod_cast hN) (Nat.cast_nonneg M) (mod_cast hs) h]

/-- If `b ≤ N + 2 * ε * W`, `W / 4 ≤ N - s`, `i ≤ s` and `s ≤ N`, then
`b - i ≤ (1 + 8 * ε) * (N - i)`. -/
private lemma cast_sub_le_one_add_mul_cast_sub {b N s i : ℕ} {ε W : ℝ} (hε : 0 ≤ ε)
    (hi : i ≤ s) (hs : s ≤ N) (hW : W / 4 ≤ N - s) (hb : b ≤ N + 2 * ε * W) :
    (b - i : ℕ) ≤ (1 + 8 * ε) * (N - i : ℕ) := by
  rw [Nat.cast_sub (hi.trans hs)]
  obtain h | h := le_total b i
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.2 (mod_cast hi.trans hs))
  · rw [Nat.cast_sub h]
    grind [mul_le_mul_of_nonneg_left (hW.trans (sub_le_sub_left (mod_cast hi : (i : ℝ) ≤ s) _)) hε]

/-- If `b ≤ N + 2 * ε * W` and `W / 4 ≤ N - s`, then for `c ≤ s` the ratio of `b.choose c` to
`N.choose c` is at most `exp (8 * ε * s)`. -/
lemma cast_choose_le_exp_mul_choose_of_le_add {b N s c : ℕ} {ε W : ℝ} (hε : 0 ≤ ε)
    (hc : c ≤ s) (hs : s ≤ N) (hW : W / 4 ≤ N - s) (hb : b ≤ N + 2 * ε * W) :
    b.choose c ≤ exp (8 * ε * s) * N.choose c := by
  grw [cast_choose_le_pow_mul_choose fun i hi ↦
    cast_sub_le_one_add_mul_cast_sub hε (hi.trans_le hc).le hs hW hb, add_comm 1 (8 * ε),
    add_one_le_exp, ← exp_natCast_mul, hc, mul_comm (s : ℝ)]

/-- If `128 * a ≤ 5 * z`, then `exp 1 * a ≤ exp (-1) * z`. -/
private lemma exp_one_mul_le_exp_neg_one_mul {a z : ℝ} (ha : 0 ≤ a) (h : 128 * a ≤ 5 * z) :
    exp 1 * a ≤ exp (-1) * z := by
  rw [exp_neg, ← div_eq_inv_mul, le_div_iff₀ (exp_pos 1)]
  grind [mul_le_mul_of_nonneg_right
    (by nlinarith [exp_one_lt_three, exp_pos 1] : exp 1 * exp 1 ≤ 9) ha]

/-- If `128 * a ≤ 5 * z`, then `exp j * a ^ j ≤ exp (-j) * z ^ j`. -/
private lemma exp_mul_pow_le_exp_neg_mul_pow {a z : ℝ} (ha : 0 ≤ a) (h : 128 * a ≤ 5 * z)
    (j : ℕ) : exp j * a ^ j ≤ exp (-j) * z ^ j := by
  have h' := pow_le_pow_left₀ (by positivity) (exp_one_mul_le_exp_neg_one_mul ha h) j
  rwa [mul_pow, mul_pow, ← exp_natCast_mul, ← exp_natCast_mul, mul_one, mul_neg_one] at h'

/-- If `128 * (τ * s) ≤ 5 * (j * (N - s))`, then `τ.choose j * N.choose (s - j)` is at most
`exp (-j) * N.choose s`. -/
lemma cast_choose_mul_choose_le_exp_neg_mul_choose {τ N s j : ℕ} (hj : j ≠ 0) (hjs : j ≤ s)
    (hs : s < N) (h : 128 * (τ * s) ≤ 5 * (j * ((N : ℝ) - s))) :
    (τ.choose j : ℝ) * N.choose (s - j) ≤ exp (-j) * N.choose s := by
  have hNs : (0 : ℝ) < N - s := sub_pos.2 (mod_cast hs)
  have hj' : (0 : ℝ) < j := mod_cast Nat.pos_of_ne_zero hj
  have h₁ := mul_le_mul (cast_choose_mul_pow_le τ j) (cast_choose_sub_mul_pow_le hjs hs.le)
    (by positivity) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (exp_mul_pow_le_exp_neg_mul_pow (by positivity) h j)
    (Nat.cast_nonneg (α := ℝ) (N.choose s))
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < ((j : ℝ) * (N - s)) ^ j)
  simp only [mul_pow] at h₂ ⊢
  grind

end GivenDoubling
