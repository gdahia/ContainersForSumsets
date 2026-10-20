/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import ContainersForSumsets.GivenDoubling.AlmostInProgression
import ContainersForSumsets.GivenDoubling.Structure.Choose
import ContainersForSumsets.GivenDoubling.Structure.Intersection
import ContainersForSumsets.GivenDoubling.Structure.LargeContainer

/-!
# Sets in a container that are not almost in a progression

Let $(B, A)$ be a container of Theorem 4.2 for $m = \lfloor K s \rfloor$ and
$Y = \{1, \dots, n\}$. The number of $s$-element subsets of $B$ that are not almost in a
progression is at most $e^{-\varepsilon s / 2} \binom{\lfloor K s / 2 \rfloor}{s}$. If
$|B| \le (1 - \varepsilon) K s / 2$ this bounds the number of all $s$-element subsets of $B$.
Otherwise $B$ is close to a progression, and a set that is not almost in a progression contains
many of the few elements of $B$ outside the progression. This is the main step of the proof of
Theorem 5.1 of Campos, *On the number of sets with a given doubling constant*.
-/

public section

open Finset Real

namespace GivenDoubling

variable {s : ℕ} {K ε : ℝ}

/-- A subset $J$ of $B$ with few elements outside a progression that contains the rest of $B$ is
almost in a progression. -/
lemma almostInProgression_of_card_inter_sdiff_le {J B : Finset ℤ} {τ ℓ : ℝ} {a d : ℤ} {L : ℕ}
    (hJ : J ⊆ B) (hL : (L : ℝ) ≤ ℓ)
    (hτ : (#(J ∩ (B \ (range L).image fun i : ℕ ↦ a + i * d)) : ℝ) ≤ τ) :
    AlmostInProgression J τ ℓ :=
  ⟨_, inter_subset_left, hτ, a, d, L, hL, fun z hz ↦ by grind⟩

/-- If $b \le (1 - \varepsilon) K s / 2$, then
$\binom{b}{s} \le e^{-\varepsilon s / 2} \binom{\lfloor K s / 2 \rfloor}{s}$. -/
private lemma cast_choose_le_of_le (hK : 2 ≤ K) (hs : 0 < s) (hε : ε ≤ 1) (hεs : 2 ≤ ε * s)
    {b : ℕ} (hb : (b : ℝ) ≤ (1 - ε) * (K * s) / 2) :
    (b.choose s : ℝ) ≤ exp (-(ε * s / 2)) * (⌊K * s / 2⌋₊).choose s := by
  have hsK : (s : ℝ) ≤ K * s / 2 := by
    grind [mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) s)]
  have hbK : (b : ℝ) ≤ K * s / 2 :=
    hb.trans (by grind [mul_le_mul_of_nonneg_left hK (zero_le_two.trans hεs)])
  refine (cast_choose_le_exp_mul_choose (ε := ε)
    (Nat.floor_pos.2 ((mod_cast hs : (1 : ℝ) ≤ s).trans hsK)) (Nat.le_floor hbK)
    (Nat.le_floor hsK) (hb.trans ?_)).trans ?_
  · grind [mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (K * s / 2)).le (sub_nonneg.2 hε)]
  · gcongr
    grind

/-- The bound for one term of the sum over $j$ when $K \le 100$. The term vanishes. -/
private lemma cast_choose_mul_choose_le_of_le {τ b j : ℕ} (hK : K ≤ 100) (hε : 0 < ε)
    (hτ : (τ : ℝ) ≤ 5 * ε * (K * s)) (hj : 2 ^ 9 * (ε * s) < j) :
    (τ.choose j : ℝ) * b.choose (s - j) ≤ exp (8 * ε * s - j) * (⌊K * s / 2⌋₊).choose s := by
  have hK' := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ ε * s)
  rw [Nat.choose_eq_zero_of_lt (Nat.cast_lt.1 (hτ.trans_lt (hj.trans_le' (by grind)))),
    Nat.cast_zero, zero_mul]
  positivity

/-- If $8 \le K$ and $1 \le s$, then $K s / 4 \le \lfloor K s / 2 \rfloor - s$. -/
private lemma div_four_le_floor_sub (hK : 8 ≤ K) (hs : (1 : ℝ) ≤ s) :
    K * s / 4 ≤ (⌊K * s / 2⌋₊ : ℝ) - s := by
  grind [Nat.lt_floor_add_one (K * s / 2), mul_le_mul_of_nonneg_right hK (by grind : (0 : ℝ) ≤ s)]

/-- The bound for one term of the sum over $j$ when $100 < K$. -/
private lemma cast_choose_mul_choose_le_of_lt {τ b j : ℕ} (hK : 100 < K) (hε : 0 < ε)
    (hεs : 32 ≤ ε * s) (hτ : (τ : ℝ) ≤ 5 * ε * (K * s))
    (hb : (b : ℝ) ≤ K * s / 2 + ε * (K * s) + 1) (hj : 2 ^ 9 * (ε * s) < j) (hjs : j ≤ s) :
    (τ.choose j : ℝ) * b.choose (s - j) ≤ exp (8 * ε * s - j) * (⌊K * s / 2⌋₊).choose s := by
  have hj₀ : 0 < j := (Nat.cast_pos (α := ℝ)).1 (hj.trans_le' (by positivity))
  have hs : (1 : ℝ) ≤ s := mod_cast hj₀.trans_le hjs
  have hNs := div_four_le_floor_sub (K := K) (by grind) hs
  have hsN : s < ⌊K * s / 2⌋₊ := (Nat.cast_lt (α := ℝ)).1
    (by grind [mul_le_mul_of_nonneg_left hs (by grind : (0 : ℝ) ≤ K)])
  rw [sub_eq_add_neg, exp_add, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (cast_choose_le_exp_mul_choose_of_le_add hε.le
    (Nat.sub_le s j) hsN.le hNs (by grind [Nat.lt_floor_add_one (K * s / 2),
      mul_le_mul_of_nonneg_left hK.le (by positivity : 0 ≤ ε * s)])) (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (exp_nonneg _)
  exact cast_choose_mul_choose_le_exp_neg_mul_choose hj₀.ne' hjs hsN
    (by grind [mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg s),
      mul_le_mul hj.le hNs (by positivity) (Nat.cast_nonneg j)])

/-- The bound $\binom{\tau}{j} \binom{b}{s - j} \le
e^{8 \varepsilon s - j} \binom{\lfloor K s / 2 \rfloor}{s}$ for one term of the sum over $j$. -/
private lemma cast_choose_mul_choose_le {τ b j : ℕ} (hε : 0 < ε) (hεs : 32 ≤ ε * s)
    (hτ : (τ : ℝ) ≤ 5 * ε * (K * s)) (hb : (b : ℝ) ≤ K * s / 2 + ε * (K * s) + 1)
    (hj : 2 ^ 9 * (ε * s) < j) (hjs : j ≤ s) :
    (τ.choose j : ℝ) * b.choose (s - j) ≤ exp (8 * ε * s - j) * (⌊K * s / 2⌋₊).choose s := by
  obtain hK | hK := le_or_gt K 100
  · exact cast_choose_mul_choose_le_of_le hK hε hτ hj
  · exact cast_choose_mul_choose_le_of_lt hK hε hεs hτ hb hj hjs

/-- If $x \le e^y$, then $x e^{-504 y} \le e^{-y / 2}$. -/
private lemma mul_exp_neg_le {x y : ℝ} (hy : 0 ≤ y) (hx : x ≤ exp y) :
    x * exp (-(504 * y)) ≤ exp (-(y / 2)) := by
  refine (mul_le_mul_of_nonneg_right hx (exp_nonneg _)).trans ?_
  rw [← exp_add, exp_le_exp]
  grind

/-- The sum over $j > 2^9 \varepsilon s$ of $\binom{\tau}{j} \binom{b}{s - j}$ is at most
$e^{-\varepsilon s / 2} \binom{\lfloor K s / 2 \rfloor}{s}$. -/
private lemma cast_sum_choose_mul_choose_le {τ b : ℕ} (hε : 0 < ε) (hεs : 32 ≤ ε * s)
    (hexp : (s : ℝ) ≤ exp (ε * s)) (hτ : (τ : ℝ) ≤ 5 * ε * (K * s))
    (hb : (b : ℝ) ≤ K * s / 2 + ε * (K * s) + 1) :
    ((∑ j ∈ Ioc ⌊2 ^ 9 * (ε * s)⌋₊ s, τ.choose j * b.choose (s - j) : ℕ) : ℝ) ≤
      exp (-(ε * s / 2)) * (⌊K * s / 2⌋₊).choose s := by
  push_cast
  refine (sum_le_card_nsmul _ _ (exp (-(504 * (ε * s))) * (⌊K * s / 2⌋₊).choose s) ?_).trans ?_
  · intro j hj
    obtain ⟨hj₁, hj₂⟩ := mem_Ioc.1 hj
    have hj := Nat.lt_of_floor_lt hj₁
    refine (cast_choose_mul_choose_le hε hεs hτ hb hj hj₂).trans ?_
    gcongr
    grind
  · rw [Nat.card_Ioc, nsmul_eq_mul, ← mul_assoc]
    gcongr
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) (exp_nonneg _)).trans ?_
    exact mul_exp_neg_le (by positivity) hexp

/-- A container with more than $(1 - \varepsilon) K s / 2$ elements has at most
$e^{-\varepsilon s / 2} \binom{\lfloor K s / 2 \rfloor}{s}$ subsets with $s$ elements that are
not almost in a progression. -/
private lemma cast_card_le_of_lt_card (hK : 2 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1 / 2 ^ 14)
    (hεs : 32 ≤ ε * s) (hexp : (s : ℝ) ≤ exp (ε * s)) {A B : Finset ℤ} (hA : (#A : ℝ) ≤ K * s)
    (hB : (1 - ε) * (K * s) / 2 < #B)
    (hAB : (#((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A) : ℝ) ≤ ε ^ 2 * #B ^ 2)
    {ℬ : Finset (Finset ℤ)}
    (hℬ : ∀ J ∈ ℬ, J ⊆ B ∧ #J = s ∧
      ¬AlmostInProgression J (2 ^ 9 * (ε * s)) (K * s / 2 + 2 ^ 11 * (ε * (K * s)))) :
    (#ℬ : ℝ) ≤ exp (-(ε * s / 2)) * (⌊K * s / 2⌋₊).choose s := by
  obtain ⟨hb, a, d, L, hL, hT⟩ := exists_progression_of_card_filter_add_notMem_le hε hε'
    (by grind [mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ ε * s)]) hA hB hAB
  refine (Nat.cast_le.2 (card_le_sum_choose_mul_choose (θ := ⌊2 ^ 9 * (ε * s)⌋₊) ?_)).trans
    (cast_sum_choose_mul_choose_le hε hεs hexp hT hb)
  intro J hJ
  obtain ⟨hJB, hJs, hJ⟩ := hℬ J hJ
  refine ⟨hJB, hJs, (Nat.floor_lt (by positivity)).2 ?_⟩
  by_contra! h
  exact hJ (almostInProgression_of_card_inter_sdiff_le hJB (hL.trans_eq (by ring)) h)

/-- Let $(B, A)$ be a container for $m = \lfloor K s \rfloor$ and $Y = \{1, \dots, n\}$. The
number of $s$-element subsets of $B$ that are not almost in a progression is at most
$e^{-\varepsilon s / 2} \binom{\lfloor K s / 2 \rfloor}{s}$. -/
lemma cast_card_le_exp_mul_choose {n : ℕ} (hK : 2 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1 / 2 ^ 14)
    (hεs : 32 ≤ ε * s) (hexp : (s : ℝ) ≤ exp (ε * s)) (hn : 4 ≤ log n) {A B : Finset ℤ}
    (hA : #A ≤ ⌊K * s⌋₊)
    (hAB : #B * log n ≤ ⌊K * s⌋₊ ∨
      (#((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A) : ℝ) ≤ ε ^ 2 * #B ^ 2)
    {ℬ : Finset (Finset ℤ)}
    (hℬ : ∀ J ∈ ℬ, J ⊆ B ∧ #J = s ∧
      ¬AlmostInProgression J (2 ^ 9 * (ε * s)) (K * s / 2 + 2 ^ 11 * (ε * (K * s)))) :
    (#ℬ : ℝ) ≤ exp (-(ε * s / 2)) * (⌊K * s / 2⌋₊).choose s := by
  have hKs : 0 ≤ K * s := by positivity
  have hm := Nat.floor_le hKs
  obtain hB | hB := le_or_gt (#B : ℝ) ((1 - ε) * (K * s) / 2)
  · refine (Nat.cast_le.2 ((card_le_card ?_).trans_eq (card_powersetCard s B))).trans
      (cast_choose_le_of_le hK ((Nat.cast_pos (α := ℝ)).1 (pos_of_mul_pos_right
        (by grind) hε.le)) (hε'.trans (by norm_num)) (by grind) hB)
    intro J hJ
    obtain ⟨hJB, hJs, -⟩ := hℬ J hJ
    exact mem_powersetCard.2 ⟨hJB, hJs⟩
  · refine cast_card_le_of_lt_card hK hε hε' hεs hexp ((Nat.cast_le.2 hA).trans hm) hB
      (hAB.resolve_left (not_le.2 (hm.trans_lt ?_))) hℬ
    grind [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg #B),
      mul_le_mul_of_nonneg_right hε' hKs]

end GivenDoubling
