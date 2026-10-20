/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Ratios of binomial coefficients

Estimates for the proof of Theorem 4.1 of Campos, *On the number of sets with a given doubling
constant*. For natural numbers $s \le N$ and $M$, and a real number $D \ge M - N$,
$$\binom{M}{s} \le \binom{N}{s} \exp\Big(D \sum_{i < s} \frac{1}{N - i}\Big).$$

Two bounds for the exponent follow. With $N = \lfloor X \rfloor$ and
$M = \lfloor (1 + c) X \rfloor$ the exponent is at most $(c (s + 1) + 1)(1 + \log s)$ when
$s \le X$, and at most $(c X + 1) \frac{s}{X - s}$ when $s < X$.
-/

public section

open Finset Real

namespace GivenDoubling

/-- If $2 \le K$, then $s \le \lfloor K s / 2 \rfloor$. -/
lemma le_floor_mul_div_two {K : ℝ} (hK : 2 ≤ K) (s : ℕ) : s ≤ ⌊K * s / 2⌋₊ :=
  Nat.le_floor (by grind [mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg s)])

/-- If $2 \le K$, then $s \le \lfloor (K s + \beta) / 2 \rfloor$. -/
lemma le_floor_mul_add_div_two {K : ℝ} (hK : 2 ≤ K) (s β : ℕ) : s ≤ ⌊(K * s + β) / 2⌋₊ :=
  (le_floor_mul_div_two hK s).trans
    (Nat.floor_le_floor (by grind [Nat.cast_nonneg (α := ℝ) β]))

/-- For $s \le n$, $\binom{n}{s + 1} (s + 1) = \binom{n}{s} (n - s)$ as real numbers. -/
private lemma natCast_choose_succ_mul_eq {n s : ℕ} (h : s ≤ n) :
    (n.choose (s + 1) : ℝ) * (s + 1) = n.choose s * (n - s) := by
  rw [← Nat.cast_sub h, ← Nat.cast_add_one]
  exact mod_cast Nat.choose_succ_right_eq n s

/-- For $s \le N \le M$, $\binom{M}{s} \le \binom{N}{s} \exp((M - N) \sum_{i < s} 1 / (N - i))$. -/
private lemma choose_le_choose_mul_exp_of_le {N M : ℕ} (h : N ≤ M) {s : ℕ} (hs : s ≤ N) :
    (M.choose s : ℝ) ≤ N.choose s * exp ((M - N) * ∑ i ∈ range s, ((N : ℝ) - i)⁻¹) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hNs : (0 : ℝ) < N - s := sub_pos.2 (mod_cast hs)
    have he : (M : ℝ) - s ≤ (N - s) * exp ((M - N) * ((N : ℝ) - s)⁻¹) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (add_one_le_exp _) hNs.le)
      field_simp
      ring
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < s + 1)
    rw [natCast_choose_succ_mul_eq (by grind), mul_right_comm,
      natCast_choose_succ_mul_eq (by grind), sum_range_succ, mul_add, exp_add]
    exact (mul_le_mul (ih (by grind)) he (sub_nonneg.2 (mod_cast by grind))
      (by positivity)).trans_eq (by ring)

/-- For $s \le N$ and a real number $D \ge 0$ with $M - N \le D$,
$\binom{M}{s} \le \binom{N}{s} \exp(D \sum_{i < s} 1 / (N - i))$. -/
lemma choose_le_choose_mul_exp {N M s : ℕ} {D : ℝ} (hs : s ≤ N) (hD : 0 ≤ D)
    (hM : (M : ℝ) - N ≤ D) :
    (M.choose s : ℝ) ≤ N.choose s * exp (D * ∑ i ∈ range s, ((N : ℝ) - i)⁻¹) := by
  have hsum : 0 ≤ ∑ i ∈ range s, ((N : ℝ) - i)⁻¹ :=
    sum_nonneg fun i hi ↦ inv_nonneg.2 (sub_nonneg.2 (mod_cast by grind))
  obtain h | h := le_total M N
  · exact (Nat.cast_le.2 (Nat.choose_le_choose s h)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))
  · exact (choose_le_choose_mul_exp_of_le h hs).trans (by gcongr)

/-- For $s \le N$, $\sum_{i < s} 1 / (N - i) \le s / (N - s + 1)$. -/
private lemma sum_inv_sub_le_mul_inv {N s : ℕ} (hs : s ≤ N) :
    ∑ i ∈ range s, ((N : ℝ) - i)⁻¹ ≤ s * ((N : ℝ) - s + 1)⁻¹ := by
  have hs' : (s : ℝ) ≤ N := mod_cast hs
  refine (sum_le_card_nsmul _ _ ((N : ℝ) - s + 1)⁻¹ ?_).trans_eq (by simp)
  intro i hi
  have hi' : (i : ℝ) + 1 ≤ s := mod_cast mem_range.1 hi
  exact inv_anti₀ (by grind) (by grind)

/-- The harmonic number $1 + 1/2 + \dots + 1/s$ is $\sum_{i < s} 1 / (s - i)$. -/
private lemma cast_harmonic_eq_sum_inv_sub (s : ℕ) :
    ((harmonic s : ℚ) : ℝ) = ∑ i ∈ range s, ((s : ℝ) - i)⁻¹ := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [harmonic_succ, Rat.cast_add, ih, sum_range_succ']
    simp [add_sub_add_right_eq_sub]

/-- For $s \le N$ and $D \le c (N + 1) + 1$,
$D \sum_{i < s} 1 / (N - i) \le (c (s + 1) + 1)(1 + \log s)$. -/
private lemma mul_sum_inv_sub_le {N s : ℕ} {c D : ℝ} (hs : s ≤ N) (hc : 0 ≤ c)
    (hD : D ≤ c * (N + 1) + 1) :
    D * ∑ i ∈ range s, ((N : ℝ) - i)⁻¹ ≤ (c * (s + 1) + 1) * (1 + log s) := by
  have hs' : (s : ℝ) ≤ N := mod_cast hs
  grw [← harmonic_le_one_add_log s, cast_harmonic_eq_sum_inv_sub, mul_sum, mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' : (i : ℝ) + 1 ≤ s := mod_cast mem_range.1 hi
  refine (mul_le_mul_of_nonneg_right hD (inv_nonneg.2 (by grind))).trans ?_
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by grind) (by grind)]
  grind [mul_nonneg (mul_nonneg hc (sub_nonneg.2 hs')) (by positivity : (0 : ℝ) ≤ i + 1)]

/-- For $s \le X$ and $c \ge 0$,
$\binom{\lfloor (1 + c) X \rfloor}{s} \le e^{(c (s + 1) + 1)(1 + \log s)}
\binom{\lfloor X \rfloor}{s}$. -/
lemma choose_floor_le_exp_log_mul_choose_floor {s : ℕ} {X c : ℝ} (hX : s ≤ X) (hc : 0 ≤ c) :
    (⌊(1 + c) * X⌋₊.choose s : ℝ) ≤
      exp ((c * (s + 1) + 1) * (1 + log s)) * ⌊X⌋₊.choose s := by
  have hX0 : 0 ≤ X := (Nat.cast_nonneg s).trans hX
  have hs : s ≤ ⌊X⌋₊ := Nat.le_floor hX
  rw [mul_comm (exp _)]
  refine (choose_le_choose_mul_exp hs (by positivity : (0 : ℝ) ≤ c * (⌊X⌋₊ + 1) + 1) ?_).trans ?_
  · grind [Nat.floor_le (by positivity : 0 ≤ (1 + c) * X), Nat.lt_floor_add_one X,
      mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one X).le hc]
  · grw [mul_sum_inv_sub_le hs hc le_rfl]

/-- For $s < X$ and $c \ge 0$,
$\binom{\lfloor (1 + c) X \rfloor}{s} \le e^{(c X + 1) s / (X - s)} \binom{\lfloor X \rfloor}{s}$.
-/
lemma choose_floor_le_exp_div_mul_choose_floor {s : ℕ} {X c : ℝ} (hX : s < X) (hc : 0 ≤ c) :
    (⌊(1 + c) * X⌋₊.choose s : ℝ) ≤ exp ((c * X + 1) * (s / (X - s))) * ⌊X⌋₊.choose s := by
  have hX0 : 0 ≤ X := (Nat.cast_nonneg s).trans hX.le
  have hs : s ≤ ⌊X⌋₊ := Nat.le_floor hX.le
  have hN := Nat.lt_floor_add_one X
  rw [mul_comm (exp _)]
  refine (choose_le_choose_mul_exp hs (by positivity : 0 ≤ c * X + 1)
    (by grind [Nat.floor_le (by positivity : 0 ≤ (1 + c) * X)])).trans ?_
  grw [sum_inv_sub_le_mul_inv hs, div_eq_mul_inv]
  gcongr
  grind

end GivenDoubling
