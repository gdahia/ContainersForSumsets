/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Comparing binomial coefficients

Estimates for binomial coefficients used in the proof of Theorem 5.1 of Campos, *On the number of
sets with a given doubling constant*. They compare $\binom{b}{c}$ with $\binom{N}{c}$ when $b$ is
close to $N$, and $\binom{N}{s - j}$ with $\binom{N}{s}$ when $s$ is small compared to $N$.
-/

public section

open Finset Real

namespace GivenDoubling

/-- If $b - i \le \rho (N - i)$ for all $i < c$, then
$b (b - 1) \cdots (b - c + 1) \le \rho^c N (N - 1) \cdots (N - c + 1)$. -/
private lemma cast_descFactorial_le_pow_mul_descFactorial {b N c : ℕ} {ρ : ℝ}
    (h : ∀ i < c, ((b - i : ℕ) : ℝ) ≤ ρ * ((N - i : ℕ) : ℝ)) :
    (b.descFactorial c : ℝ) ≤ ρ ^ c * N.descFactorial c := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    Nat.cast_prod]
  refine (prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _)
    fun i hi ↦ h i (mem_range.1 hi)).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_range]

/-- If $b - i \le \rho (N - i)$ for all $i < c$, then
$\binom{b}{c} \le \rho^c \binom{N}{c}$. -/
lemma cast_choose_le_pow_mul_choose {b N c : ℕ} {ρ : ℝ}
    (h : ∀ i < c, ((b - i : ℕ) : ℝ) ≤ ρ * ((N - i : ℕ) : ℝ)) :
    (b.choose c : ℝ) ≤ ρ ^ c * N.choose c := by
  have h' := cast_descFactorial_le_pow_mul_descFactorial h
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul, mul_left_comm] at h'
  exact le_of_mul_le_mul_left h' (by positivity)

/-- For $c + j \le s$, the ratio of $\binom{N}{c}$ to $\binom{N}{c + j}$ is at most
$(s / (N - s))^j$. -/
lemma choose_mul_sub_pow_le {N s c : ℕ} (j : ℕ) (h : c + j ≤ s) :
    N.choose c * (N - s) ^ j ≤ N.choose (c + j) * s ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₁ : N.choose c * (N - s) ^ j * (N - s) ≤ N.choose (c + j) * s ^ j * (N - (c + j)) :=
      Nat.mul_le_mul (ih (by grind)) (by grind)
    have h₂ : N.choose (c + j + 1) * (c + j + 1) * s ^ j ≤ N.choose (c + j + 1) * s * s ^ j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    rw [pow_succ, pow_succ, ← mul_assoc, ← add_assoc]
    refine (h₁.trans_eq ?_).trans (h₂.trans_eq (by ring))
    rw [mul_right_comm, ← Nat.choose_succ_right_eq]

/-- For $j \le s \le N$, the ratio of $\binom{N}{s - j}$ to $\binom{N}{s}$ is at most
$(s / (N - s))^j$. -/
private lemma cast_choose_sub_mul_pow_le {N s j : ℕ} (hjs : j ≤ s) (hs : s ≤ N) :
    (N.choose (s - j) : ℝ) * (N - s) ^ j ≤ N.choose s * s ^ j := by
  have h := choose_mul_sub_pow_le (N := N) (s := s) (c := s - j) j (by grind)
  rw [Nat.sub_add_cancel hjs] at h
  rw [← Nat.cast_sub hs]
  exact_mod_cast h

/-- The bound $\binom{\tau}{j} \le (e \tau / j)^j$, without division. -/
lemma cast_choose_mul_pow_le (τ j : ℕ) : (τ.choose j : ℝ) * j ^ j ≤ τ ^ j * exp j := by
  refine (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div j τ) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp _ (Nat.cast_nonneg j) j)
    (by positivity)

/-- For $M \le N$ and $i < N$, the ratio of $M - i$ to $N - i$ is at most $M / N$. -/
private lemma cast_sub_le_div_mul_cast_sub {M N i : ℕ} (hMN : M ≤ N) (hi : i < N) :
    ((M - i : ℕ) : ℝ) ≤ M / N * ((N - i : ℕ) : ℝ) := by
  rw [Nat.cast_sub hi.le, div_mul_eq_mul_div, le_div_iff₀ (mod_cast i.zero_le.trans_lt hi)]
  obtain h | h := le_total i M
  · rw [Nat.cast_sub h]
    grind [mul_le_mul_of_nonneg_left (mod_cast hMN : (M : ℝ) ≤ N) (Nat.cast_nonneg (α := ℝ) i)]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg M) (sub_nonneg.2 (mod_cast hi.le))

/-- If $M \le (1 - \varepsilon)(N + 1)$ and $s \le N$, then
$(M / N)^s \le e^{1 - \varepsilon s}$. -/
private lemma div_pow_le_exp {M N ε : ℝ} {s : ℕ} (hN : 0 < N) (hM : 0 ≤ M)
    (hs : s ≤ N) (h : M ≤ (1 - ε) * (N + 1)) : (M / N) ^ s ≤ exp (1 - ε * s) := by
  have h₁ : (1 - ε) * (1 / N + 1) ≤ exp (-ε) * exp (1 / N) :=
    mul_le_mul (one_sub_le_exp_neg ε) (add_one_le_exp _) (by positivity) (exp_nonneg _)
  have h₂ : M / N ≤ exp (-ε + 1 / N) := by
    rw [div_le_iff₀ hN, exp_add]
    refine h.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h₁ hN.le))
    field_simp
    ring
  refine (pow_le_pow_left₀ (by positivity) h₂ s).trans ?_
  rw [← exp_nat_mul, exp_le_exp, mul_add, mul_one_div]
  grind [(div_le_one hN).2 hs]

/-- If $M \le N$, $M \le (1 - \varepsilon)(N + 1)$ and $s \le N$, then
$\binom{M}{s} \le e^{1 - \varepsilon s} \binom{N}{s}$. -/
lemma cast_choose_le_exp_mul_choose {M N s : ℕ} {ε : ℝ} (hN : 0 < N)
    (hMN : M ≤ N) (hs : s ≤ N) (h : (M : ℝ) ≤ (1 - ε) * (N + 1)) :
    (M.choose s : ℝ) ≤ exp (1 - ε * s) * N.choose s := by
  refine (cast_choose_le_pow_mul_choose fun i hi ↦
    cast_sub_le_div_mul_cast_sub hMN (hi.trans_le hs)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (div_pow_le_exp (mod_cast hN) (Nat.cast_nonneg M) (mod_cast hs) h) (Nat.cast_nonneg _)

/-- If $b \le N + 2 \varepsilon W$, $W / 4 \le N - s$ and $i \le s \le N$, then
$b - i \le (1 + 8 \varepsilon)(N - i)$. -/
private lemma cast_sub_le_one_add_mul_cast_sub {b N s i : ℕ} {ε W : ℝ} (hε : 0 ≤ ε)
    (hi : i ≤ s) (hs : s ≤ N) (hW : W / 4 ≤ N - s) (hb : (b : ℝ) ≤ N + 2 * ε * W) :
    ((b - i : ℕ) : ℝ) ≤ (1 + 8 * ε) * ((N - i : ℕ) : ℝ) := by
  rw [Nat.cast_sub (hi.trans hs)]
  obtain h | h := le_total b i
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.2 (mod_cast hi.trans hs))
  · rw [Nat.cast_sub h]
    grind [mul_le_mul_of_nonneg_left (hW.trans (sub_le_sub_left (mod_cast hi : (i : ℝ) ≤ s) _)) hε]

/-- If $b \le N + 2 \varepsilon W$ and $W / 4 \le N - s$, then for $c \le s$ we have
$\binom{b}{c} \le e^{8 \varepsilon s} \binom{N}{c}$. -/
lemma cast_choose_le_exp_mul_choose_of_le_add {b N s c : ℕ} {ε W : ℝ} (hε : 0 ≤ ε)
    (hc : c ≤ s) (hs : s ≤ N) (hW : W / 4 ≤ N - s) (hb : (b : ℝ) ≤ N + 2 * ε * W) :
    (b.choose c : ℝ) ≤ exp (8 * ε * s) * N.choose c := by
  refine (cast_choose_le_pow_mul_choose fun i hi ↦
    cast_sub_le_one_add_mul_cast_sub hε (hi.trans_le hc).le hs hW hb).trans ?_
  gcongr
  refine (pow_le_pow_left₀ (by positivity)
    ((add_comm _ _).trans_le (add_one_le_exp _)) c).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  grind [mul_le_mul_of_nonneg_left (mod_cast hc : (c : ℝ) ≤ s) hε]

/-- If $128 a \le 5 z$, then $e \cdot a \le e^{-1} z$. -/
private lemma exp_one_mul_le_exp_neg_one_mul {a z : ℝ} (ha : 0 ≤ a) (h : 128 * a ≤ 5 * z) :
    exp 1 * a ≤ exp (-1) * z := by
  have he : exp 1 * exp 1 ≤ 9 := by nlinarith [exp_one_lt_three, exp_pos 1]
  rw [exp_neg, ← div_eq_inv_mul, le_div_iff₀ (exp_pos 1)]
  grind [mul_le_mul_of_nonneg_right he ha]

/-- If $128 a \le 5 z$, then $e^j a^j \le e^{-j} z^j$. -/
private lemma exp_mul_pow_le_exp_neg_mul_pow {a z : ℝ} (ha : 0 ≤ a) (h : 128 * a ≤ 5 * z)
    (j : ℕ) : exp j * a ^ j ≤ exp (-j) * z ^ j := by
  have h' := pow_le_pow_left₀ (by positivity) (exp_one_mul_le_exp_neg_one_mul ha h) j
  rwa [mul_pow, mul_pow, ← exp_nat_mul, ← exp_nat_mul, mul_one, mul_neg_one] at h'

/-- If $128 \tau s \le 5 j (N - s)$, then
$\binom{\tau}{j} \binom{N}{s - j} \le e^{-j} \binom{N}{s}$. -/
lemma cast_choose_mul_choose_le_exp_neg_mul_choose {τ N s j : ℕ} (hj : j ≠ 0) (hjs : j ≤ s)
    (hs : s < N) (h : 128 * (τ * s : ℝ) ≤ 5 * (j * (N - s))) :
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
