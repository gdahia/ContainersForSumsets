/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity.Finset

/-!
# Real estimates for the containers for sumsets

The estimates on real numbers used in the proof of Theorem 4.2 of Campos, *On the number of sets
with a given doubling constant*. Write $L = \log |Y|$. They bound the exponents $2 m L$ and
$7 b D L$ by $2^{16} \varepsilon^{-2} \sqrt{m} L^{3/2}$, and they show that a pair that has grown
or shrunk often enough has left the range of the iteration.
-/

public section

open Real

namespace SumsetContainers

/-- A natural number that is at most $n^k$ is at most $e^x$ when $k \log n \le x$. -/
lemma natCast_le_exp_of_le_pow {N n k : ℕ} {x : ℝ} (hn : 0 < n) (h : N ≤ n ^ k)
    (hx : k * log n ≤ x) : (N : ℝ) ≤ exp x := by
  refine ((Nat.cast_le.2 h).trans_eq ?_).trans (exp_le_exp.2 hx)
  rw [exp_nat_mul, exp_log (mod_cast hn), Nat.cast_pow]

/-- The logarithm of a natural number $n \ge 2$ is at least $1 / 2$. -/
lemma half_le_log_natCast {n : ℕ} (hn : 2 ≤ n) : 1 / 2 ≤ log n := by
  have hn' : (2 : ℝ) ≤ n := mod_cast hn
  grind [one_sub_inv_le_log_of_pos (two_pos.trans_le hn'), inv_anti₀ two_pos hn']

/-- If $0 < \varepsilon < 1 / 4$ then $2^{20} / \varepsilon^2 \ge 2^{24}$. -/
lemma two_pow_le_div {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) :
    2 ^ 24 ≤ 2 ^ 20 / ε ^ 2 :=
  (le_div_iff₀ (by positivity)).2 (by nlinarith)

/-- If $q \ge 16$ then $b = \lceil \sqrt{q} \rceil$ is positive, $b \le q / 2$ and $q \le b^2$. -/
lemma ceil_sqrt_bounds {q : ℝ} (hq : 16 ≤ q) :
    0 < ⌈√q⌉₊ ∧ (⌈√q⌉₊ : ℝ) ≤ q / 2 ∧ q ≤ (⌈√q⌉₊ : ℝ) ^ 2 := by
  have h := sq_sqrt (by linarith : 0 ≤ q)
  have h₄ : 4 ≤ √q := (le_sqrt' (by norm_num)).2 (by linarith)
  refine ⟨Nat.ceil_pos.2 (by linarith), ?_, h.symm.le.trans ?_⟩
  · nlinarith [Nat.ceil_lt_add_one (sqrt_nonneg q)]
  · exact pow_le_pow_left₀ (sqrt_nonneg q) (Nat.le_ceil _) 2

/-- The power $L^{3/2}$ is $\sqrt{L} L$. -/
private lemma rpow_three_halves {L : ℝ} (hL : 0 ≤ L) : L ^ (3 / 2 : ℝ) = √L * L := by
  rw [sqrt_eq_rpow, ← rpow_add_one' hL (by norm_num)]
  norm_num

/-- The exponent $2 m L$ of the case of small $m$ is at most the exponent
$2^{16} \varepsilon^{-2} \sqrt{m} L^{3/2}$ of Theorem 4.2. -/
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

/-- If $u \ge 16$, $L \ge 1 / 2$, $w \ge 2^{12}$, $b \le w + 1$ and
$0 \le D \le (2^{13} + 2^8) L u + 1$, then $7 b D L \le 2^{16} u w L^2$. -/
private lemma seven_mul_mul_mul_le_of_le_add_one {u L w b D : ℝ} (hu : 16 ≤ u) (hL : 1 / 2 ≤ L)
    (hw : 2 ^ 12 ≤ w) (hb : b ≤ w + 1) (hD : 0 ≤ D)
    (hD' : D ≤ 2 ^ 13 * (L * u) + 2 ^ 8 * (L * u) + 1) :
    7 * b * D * L ≤ 2 ^ 16 * u * w * (L * L) := by
  have h : b * D ≤ (1 + 2⁻¹ ^ 12) * w * ((2 ^ 13 + 2 ^ 8 + 1) * (L * u)) :=
    mul_le_mul (by grind) (by nlinarith) hD (by positivity)
  grind [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ L),
    (by positivity : 0 ≤ w * (L * u) * L)]

/-- The exponent $7 b D L$ of the iteration, with $b \le \sqrt{m / L} + 1$ and
$D \le L / (2^{-13} \varepsilon^2) + L / (2^{-8} \varepsilon^2) + 1$, is at most the exponent
$2^{16} \varepsilon^{-2} \sqrt{m} L^{3/2}$ of Theorem 4.2 when $m$ is large. -/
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
  rw [rpow_three_halves hL0.le, ← div_mul_cancel₀ m hL0.ne', sqrt_mul' _ hL0.le]
  refine (seven_mul_mul_mul_le_of_le_add_one hu hL hw hb hD (hD'.trans_eq ?_)).trans_eq ?_
  · field_simp
  · nth_rw 3 [← mul_self_sqrt hL0.le]
    ring

/-- A set of size at least $g \delta m / L$ with $g > L / \delta$ has more than $m$ elements. -/
lemma lt_of_div_lt_of_mul_le {δ L m g a : ℝ} (hδ : 0 < δ) (hL : 0 < L) (hm : 0 < m)
    (hg : L / δ < g) (ha : g * (δ * (m / L)) ≤ a) : m < a := by
  rw [div_lt_iff₀ hδ] at hg
  grind [mul_lt_mul_of_pos_right hg (div_pos hm hL), mul_div_cancel₀ m hL.ne']

/-- A set of size at most $(1 - \delta)^s n$ with $s > \log n / \delta$ has less than one
element. -/
lemma lt_one_of_le_pow_mul {δ n c : ℝ} {s : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hn : 0 < n)
    (hs : log n / δ < s) (hc : c ≤ (1 - δ) ^ s * n) : c < 1 := by
  rw [div_lt_iff₀ hδ] at hs
  have h : (1 - δ) ^ s < n⁻¹ := by
    refine (pow_le_pow_left₀ (by grind) (one_sub_le_exp_neg δ) s).trans_lt ?_
    rw [← exp_nat_mul, ← exp_log hn, ← exp_neg]
    exact exp_lt_exp.2 (by grind)
  exact hc.trans_lt ((mul_lt_mul_of_pos_right h hn).trans_eq (inv_mul_cancel₀ hn.ne'))

end SumsetContainers
