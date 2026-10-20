/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import ContainersForSumsets.PopularSums.MissingSums
import ContainersForSumsets.PopularSums.NearProgression
public import Mathlib.Data.Finset.Prod

/-!
# Large containers are close to progressions

Let $A$ and $B$ be finite sets of integers with $|A| \le W$ and $|B| > (1 - \varepsilon) W / 2$
such that at most $\varepsilon^2 |B|^2$ pairs of elements of $B$ have their sum outside $A$. Then
$|B| \le W / 2 + \varepsilon W + 1$, and all but at most $5 \varepsilon W$ elements of $B$ lie in
an arithmetic progression with at most $W / 2 + 2^{11} \varepsilon W$ terms. This is the step of
the proof of Theorem 5.1 of Campos, *On the number of sets with a given doubling constant*, that
combines Corollary 3.2 with the theorem of Mazur on sets with few popular sums.
-/

public section

open Finset
open scoped Pointwise

namespace GivenDoubling

/-- Corollary 3.2 for sets of integers. If at most $\varepsilon^2 |B|^2$ pairs of elements of $B$
have their sum outside $A$, then $|B| \le (1 / 2 + \varepsilon)(|A| + 1)$. -/
lemma cast_card_le_of_card_filter_add_notMem_le {A B : Finset ℤ} {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) (hB : 1 ≤ ε * #B)
    (h : (#((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A) : ℝ) ≤ ε ^ 2 * #B ^ 2) :
    (#B : ℝ) ≤ (1 / 2 + ε) * (#A + 1) :=
  mod_cast PopularSums.card_le_of_card_filter_add_notMem_le hε hε' hB (β := 1)
    (fun _ hH _ ↦ Int.natCard_addSubgroup_le_one_of_finite hH) h

/-- If $(1 - \varepsilon) W / 2 < b \le W$ and $\varepsilon W \le t$, then
$t W + \varepsilon^2 b^2 \le (2 + 8 \varepsilon) b t$. -/
private lemma mul_add_sq_mul_sq_le {ε W b t : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hW : 0 < W)
    (hb : (1 - ε) * W / 2 < b) (hb' : b ≤ W) (ht : ε * W ≤ t) :
    t * W + ε ^ 2 * b ^ 2 ≤ (2 + 8 * ε) * b * t := by
  have hb₀ : 0 < b := by nlinarith
  have hεW : 0 < ε * W := mul_pos hε hW
  have h : (1 + ε) * W ≤ (2 + 8 * ε) * b := by
    grind [mul_lt_mul_of_pos_left hb (by positivity : 0 < 2 + 8 * ε),
      mul_le_mul_of_nonneg_right hε' hεW.le]
  grind [pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hb' hε.le) 2,
    mul_le_mul_of_nonneg_left ht hεW.le, mul_le_mul_of_nonneg_right h (hεW.le.trans ht)]

/-- If $(1 - \varepsilon) W / 2 < b$ and $t \le 2 \varepsilon W$, then
$8 \varepsilon b + 5 t \le b / 4$. -/
private lemma eight_mul_mul_add_five_mul_le {ε W b t : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2 ^ 14)
    (hW : 0 ≤ W) (hb : (1 - ε) * W / 2 < b) (ht : t ≤ 2 * ε * W) :
    8 * ε * b + 5 * t ≤ b / 4 := by
  have hb4 : W ≤ 4 * b := by grind [mul_le_mul_of_nonneg_right hε' hW]
  grind [mul_le_mul_of_nonneg_left hb4 hε,
    mul_le_mul_of_nonneg_right hε' (by grind : 0 ≤ b)]

/-- If $b \le (1 / 2 + \varepsilon)(W + 1)$ and $t \le 2 \varepsilon W$, then
$(1 + 16 \varepsilon) b + 6 t \le W / 2 + 2^{11} \varepsilon W$. -/
private lemma add_six_mul_le {ε W b t : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4) (hW : 1 ≤ ε * W)
    (hb : b ≤ (1 / 2 + ε) * (W + 1)) (ht : t ≤ 2 * ε * W) :
    (1 + 2 * (8 * ε)) * b + 6 * t ≤ W / 2 + 2 ^ 11 * ε * W := by
  grind [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1 + 2 * (8 * ε)),
    mul_le_mul_of_nonneg_right hε' (by grind : 0 ≤ ε * W), mul_le_mul_of_nonneg_right hε' hε]

/-- The hypothesis of the theorem of Mazur for a large container. -/
private lemma cast_sum_min_addConvolution_le {A B : Finset ℤ} {ε W : ℝ} {t : ℕ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) (hW : 0 < W) (hA : (#A : ℝ) ≤ W) (hB : (1 - ε) * W / 2 < #B)
    (hB' : (#B : ℝ) ≤ W) (ht : ε * W ≤ t)
    (h : (#((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A) : ℝ) ≤ ε ^ 2 * #B ^ 2) :
    ((∑ x ∈ B + B, min (B.addConvolution B x) t : ℕ) : ℝ) ≤ (2 + 8 * ε) * #B * t := by
  refine ((Nat.cast_le.2 (PopularSums.sum_min_addConvolution_le_mul_card_add A B t)).trans ?_).trans
    (mul_add_sq_mul_sq_le hε hε' hW hB hB' ht)
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg t)) h

/-- The theorem of Mazur for a large container $B$ with a threshold $t$ between
$\varepsilon W$ and $2 \varepsilon W$. -/
private lemma exists_progression_of_le_of_le {A B : Finset ℤ} {ε W : ℝ} {t : ℕ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 2 ^ 14) (hW : 4 ≤ ε * W) (hA : (#A : ℝ) ≤ W) (hB : (1 - ε) * W / 2 < #B)
    (hb : (#B : ℝ) ≤ (1 / 2 + ε) * (W + 1)) (ht : ε * W ≤ t) (ht' : t ≤ 2 * ε * W)
    (h : (#((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A) : ℝ) ≤ ε ^ 2 * #B ^ 2) :
    ∃ (a d : ℤ) (L : ℕ), (L : ℝ) ≤ W / 2 + 2 ^ 11 * ε * W ∧
      (#(B \ (range L).image fun i : ℕ ↦ a + i * d) : ℝ) ≤ 5 * ε * W := by
  have hW₀ : 0 < W := by nlinarith
  have hε₄ : ε ≤ 1 / 4 := hε'.trans (by norm_num)
  obtain ⟨a, d, L, hL, hT⟩ := PopularSums.exists_progression_of_sum_min_addConvolution_le (S := B)
    (δ := 8 * ε) (Nat.cast_pos.1 (by grind : (0 : ℝ) < t)) (by positivity)
    (eight_mul_mul_add_five_mul_le hε.le hε' hW₀.le hB ht')
    (cast_sum_min_addConvolution_le hε hε₄ hW₀ hA hB
      (by grind [mul_le_mul_of_nonneg_right hε' hW₀.le]) ht h)
  refine ⟨a, d, L, hL.trans (add_six_mul_le hε.le hε₄ (by grind) hb ht'), ?_⟩
  grind [(mod_cast hT : (2 * #(B \ (range L).image fun i : ℕ ↦ a + i * d) : ℝ) ≤ 5 * t)]

/-- A large container $B$ has at most $W / 2 + \varepsilon W + 1$ elements, and all but at most
$5 \varepsilon W$ of them lie in a progression with at most $W / 2 + 2^{11} \varepsilon W$
terms. -/
lemma exists_progression_of_card_filter_add_notMem_le {A B : Finset ℤ} {ε W : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 2 ^ 14) (hW : 4 ≤ ε * W) (hA : (#A : ℝ) ≤ W) (hB : (1 - ε) * W / 2 < #B)
    (h : (#((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A) : ℝ) ≤ ε ^ 2 * #B ^ 2) :
    (#B : ℝ) ≤ W / 2 + ε * W + 1 ∧ ∃ (a d : ℤ) (L : ℕ), (L : ℝ) ≤ W / 2 + 2 ^ 11 * ε * W ∧
      (#(B \ (range L).image fun i : ℕ ↦ a + i * d) : ℝ) ≤ 5 * ε * W := by
  have hW₀ : 0 < W := by nlinarith
  have hεW : ε * W ≤ 1 / 2 ^ 14 * W := mul_le_mul_of_nonneg_right hε' hW₀.le
  have hb : (#B : ℝ) ≤ (1 / 2 + ε) * (W + 1) :=
    (cast_card_le_of_card_filter_add_notMem_le hε (hε'.trans (by norm_num))
      (by grind [mul_lt_mul_of_pos_left hB hε, mul_le_mul_of_nonneg_left hεW hε.le]) h).trans
      (by gcongr)
  refine ⟨by grind, exists_progression_of_le_of_le hε hε' hW hA hB hb ?_
    (Nat.floor_le (by positivity)) h⟩
  grind [Nat.lt_floor_add_one (2 * ε * W)]

end GivenDoubling
