/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

import ContainersForSumsets.GivenDoubling.Count.Choose
import ContainersForSumsets.GivenDoubling.CountAsymptotic.Numerics
public import Mathlib.Analysis.Complex.Exponential

/-!
# Ratios of binomial coefficients

The asymptotic counting theorems of Campos, *On the number of sets with a given doubling
constant*, compare $\binom{N'}{s}$ with $\binom{N}{s}$ for $s \le N \le N'$. For $s \le N$,
$$\binom{N + a}{s} \le \binom{s + a}{s} \binom{N}{s},$$
and $\binom{s + a}{s} \le e^{3 \theta s}$ when $a \le \theta^2 s$. This file proves these bounds and
applies them to $N = \lfloor (K s + \beta) / 2 \rfloor$ and $N = \lfloor K s / 2 \rfloor$.
-/

public section

open Real

namespace GivenDoubling

/-- For $s \le N$, $\binom{N + a}{s} \le \binom{s + a}{s} \binom{N}{s}$. -/
private lemma choose_add_le_choose_add_mul_choose {N s : ℕ} (h : s ≤ N) (a : ℕ) :
    (N + a).choose s ≤ (s + a).choose s * N.choose s := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le h
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← add_assoc, ← add_assoc]
    have h1 := Nat.choose_mul_succ_eq (s + M + a) s
    have h2 := Nat.choose_mul_succ_eq (s + a) s
    rw [(by grind : s + M + a + 1 - s = M + a + 1)] at h1
    rw [(by grind : s + a + 1 - s = a + 1)] at h2
    refine Nat.le_of_mul_le_mul_right (c := (M + a + 1) * (a + 1)) ?_ (by positivity)
    have h3 := Nat.mul_le_mul ih (Nat.le.intro (k := s * M) (by ring) :
      (s + M + a + 1) * (a + 1) ≤ (s + a + 1) * (M + a + 1))
    refine le_of_eq_of_le ?_ (h3.trans_eq ?_)
    · rw [← mul_assoc, ← h1, mul_assoc]
    · linear_combination ((s + M).choose s * (M + a + 1)) * h2

/-- For every $\theta > 0$, $\binom{n}{a} \le e^{\theta n + a / \theta}$. -/
private lemma natCast_choose_le_exp {θ : ℝ} (hθ : 0 < θ) (n a : ℕ) :
    (n.choose a : ℝ) ≤ exp (θ * n + a / θ) := by
  refine (Nat.choose_le_pow_div a n).trans ?_
  have h1 := pow_div_factorial_le_exp (x := θ * n) (by positivity) a
  have h2 : (1 / θ) ^ a ≤ exp (1 / θ) ^ a :=
    pow_le_pow_left₀ (by positivity) (by grind [add_one_le_exp (1 / θ)]) a
  rw [exp_add, div_eq_mul_one_div (a : ℝ), exp_nat_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul h1 h2 (by positivity) (exp_pos _).le)
  rw [mul_pow, one_div, inv_pow]
  field_simp

/-- For $s \le N$ and $a \le \theta^2 s$, $\binom{N + a}{s} \le e^{3 \theta s} \binom{N}{s}$. -/
private lemma natCast_choose_add_le_exp_mul_choose {θ : ℝ} {N s a : ℕ} (hθ : 0 < θ)
    (hθ' : θ ≤ 1) (h : s ≤ N) (ha : (a : ℝ) ≤ θ ^ 2 * s) :
    ((N + a).choose s : ℝ) ≤ exp (3 * θ * s) * N.choose s := by
  refine (Nat.cast_le.2 (choose_add_le_choose_add_mul_choose h a)).trans ?_
  rw [Nat.cast_mul, Nat.choose_symm_add]
  gcongr
  refine (natCast_choose_le_exp hθ (s + a) a).trans ?_
  rw [exp_le_exp, Nat.cast_add]
  exact mul_add_add_div_le hθ hθ' (Nat.cast_nonneg a) ha

/-- Replacing $K$ by $K + \theta^2$ in $\binom{\lfloor (K s + \beta) / 2 \rfloor}{s}$ costs a
factor of at most $e^{3 \theta s}$ when $2 \le \theta^2 s$. -/
lemma natCast_choose_floor_le_exp_mul_choose_floor {θ K : ℝ} {s β : ℕ} (hθ : 0 < θ)
    (hθ' : θ ≤ 1) (hK : 2 ≤ K) (hs : 2 ≤ θ ^ 2 * s) :
    (⌊((K + θ ^ 2) * s + β) / 2⌋₊.choose s : ℝ) ≤
      exp (3 * θ * s) * (⌊(K * s + β) / 2⌋₊.choose s : ℝ) := by
  have h0 : 0 ≤ (K * s + β) / 2 := by positivity
  refine (Nat.cast_le.2 (Nat.choose_le_choose s ((Nat.floor_le_floor ?_).trans_eq
    (Nat.floor_add_natCast h0 ⌈θ ^ 2 * s / 2⌉₊)))).trans
    (natCast_choose_add_le_exp_mul_choose hθ hθ' (le_floor_mul_add_div_two hK s β) ?_)
  · grind [Nat.le_ceil (θ ^ 2 * s / 2)]
  · grind [Nat.ceil_lt_add_one (by positivity : 0 ≤ θ ^ 2 * s / 2)]

/-- If $2 \le K$, then
$\binom{\lfloor (K s + 1) / 2 \rfloor}{s} \le (s + 1) \binom{\lfloor K s / 2 \rfloor}{s}$. -/
lemma natCast_choose_floor_add_one_le {K : ℝ} (hK : 2 ≤ K) (s : ℕ) :
    (⌊(K * s + 1) / 2⌋₊.choose s : ℝ) ≤ (s + 1) * ⌊K * s / 2⌋₊.choose s := by
  have h0 : 0 ≤ K * s / 2 := by positivity
  have h := (Nat.choose_le_choose s ((Nat.floor_le_floor
    (by grind : (K * s + 1) / 2 ≤ K * s / 2 + 1)).trans_eq (Nat.floor_add_one h0))).trans
    (choose_add_le_choose_add_mul_choose (le_floor_mul_div_two hK s) 1)
  rw [Nat.choose_succ_self_right] at h
  exact_mod_cast h

end GivenDoubling
