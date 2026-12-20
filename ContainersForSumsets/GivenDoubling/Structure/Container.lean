/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.GivenDoubling.AlmostInProgression
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ContainersForSumsets.GivenDoubling.Structure.Choose
import ContainersForSumsets.GivenDoubling.Structure.Intersection
import ContainersForSumsets.GivenDoubling.Structure.LargeContainer
import Mathlib.Tactic.Lemma

/-!
# Sets in a container that are not almost in a progression

Let `(B, A)` be a container of Theorem 4.2 for `m = ⌊K * s⌋₊` and `Y = Icc 1 n`. The number of
subsets of `B` with `s` elements that are not almost in a progression is at most
`exp (-(ε * s / 2)) * ⌊K * s / 2⌋₊.choose s`. If `#B ≤ (1 - ε) * (K * s) / 2` this bounds the
number of all subsets of `B` with `s` elements. Otherwise `B` is close to a progression, and a set
that is not almost in a progression contains many of the few elements of `B` outside the
progression. This is the main step of the proof of Theorem 5.1 of Campos, *On the number of sets
with a given doubling constant*.
-/

public section

open Finset Real
open scoped Pointwise

namespace GivenDoubling

variable {s : ℕ} {K ε : ℝ}

/-- A subset `J` of `B` with few elements outside a progression that contains the rest of `B` is
almost in a progression. -/
private lemma almostInProgression_of_card_inter_sdiff_le {J B : Finset ℤ} {τ ℓ : ℝ} {a d : ℤ}
    {L : ℕ} (hJ : J ⊆ B) (hL : L ≤ ℓ)
    (hτ : #(J ∩ (B \ (a +ᵥ range L • {d}))) ≤ τ) : AlmostInProgression J τ ℓ :=
  ⟨_, inter_subset_left, hτ, a, d, L, hL, fun z hz ↦ by grind⟩

/-- If `b ≤ (1 - ε) * (K * s) / 2`, then the ratio of `b.choose s` to `⌊K * s / 2⌋₊.choose s` is at
most `exp (-(ε * s / 2))`. -/
private lemma cast_choose_le_of_le (hK : 2 ≤ K) (hs : 0 < s) (hε : ε ≤ 1) (hεs : 2 ≤ ε * s)
    {b : ℕ} (hb : b ≤ (1 - ε) * (K * s) / 2) :
    b.choose s ≤ exp (-(ε * s / 2)) * ⌊K * s / 2⌋₊.choose s := by
  have hsK : s ≤ K * s / 2 := by
    grind [mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) s)]
  have hbK : b ≤ K * s / 2 := by
    grind [mul_le_mul_of_nonneg_left hK (zero_le_two.trans hεs)]
  grw [cast_choose_le_exp_mul_choose (ε := ε)
    (Nat.floor_pos.2 ((mod_cast hs : (1 : ℝ) ≤ s).trans hsK)) (Nat.le_floor hbK)
    (Nat.le_floor hsK) ?_]
  · gcongr
    grind
  · grind [mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (K * s / 2)).le (sub_nonneg.2 hε)]

/-- The bound for one term of the sum over `j` when `K ≤ 100`. The term vanishes. -/
private lemma cast_choose_mul_choose_le_of_le {τ b j : ℕ} (hK : K ≤ 100) (hε : 0 < ε)
    (hτ : τ ≤ 5 * ε * (K * s)) (hj : 2 ^ 9 * (ε * s) < j) :
    (τ.choose j : ℝ) * b.choose (s - j) ≤ exp (8 * ε * s - j) * ⌊K * s / 2⌋₊.choose s := by
  have hK' := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ ε * s)
  rw [Nat.choose_eq_zero_of_lt (Nat.cast_lt.1 (hτ.trans_lt (hj.trans_le' (by linarith)))),
    Nat.cast_zero, zero_mul]
  positivity

/-- If `8 ≤ K` and `1 ≤ s`, then `K * s / 4 ≤ ⌊K * s / 2⌋₊ - s`. -/
private lemma div_four_le_floor_sub (hK : 8 ≤ K) (hs : (1 : ℝ) ≤ s) :
    K * s / 4 ≤ ⌊K * s / 2⌋₊ - s := by
  grind [Nat.lt_floor_add_one (K * s / 2), mul_le_mul_of_nonneg_right hK (by grind : (0 : ℝ) ≤ s)]

/-- The bound for one term of the sum over `j` when `100 < K`. -/
private lemma cast_choose_mul_choose_le_of_lt {τ b j : ℕ} (hK : 100 < K) (hε : 0 < ε)
    (hεs : 32 ≤ ε * s) (hτ : τ ≤ 5 * ε * (K * s)) (hb : b ≤ K * s / 2 + ε * (K * s) + 1)
    (hj : 2 ^ 9 * (ε * s) < j) (hjs : j ≤ s) :
    (τ.choose j : ℝ) * b.choose (s - j) ≤ exp (8 * ε * s - j) * ⌊K * s / 2⌋₊.choose s := by
  have hj₀ : 0 < j := (Nat.cast_pos (α := ℝ)).1 (hj.trans_le' (by positivity))
  have hs : (1 : ℝ) ≤ s := mod_cast hj₀.trans_le hjs
  have hNs := div_four_le_floor_sub (K := K) (by linarith) hs
  have hsN : s < ⌊K * s / 2⌋₊ := (Nat.cast_lt (α := ℝ)).1
    (by linarith [mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ K)])
  rw [sub_eq_add_neg, exp_add, mul_assoc]
  grw [cast_choose_le_exp_mul_choose_of_le_add hε.le (Nat.sub_le s j) hsN.le hNs
    (by linarith [Nat.lt_floor_add_one (K * s / 2),
      mul_le_mul_of_nonneg_left hK.le (by positivity : 0 ≤ ε * s)]), mul_left_comm,
    cast_choose_mul_choose_le_exp_neg_mul_choose hj₀.ne' hjs hsN
      (by linarith [mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg s),
        mul_le_mul hj.le hNs (by positivity) (Nat.cast_nonneg j)])]

/-- The bound `exp (8 * ε * s - j) * ⌊K * s / 2⌋₊.choose s` for one term of the sum over `j`. -/
private lemma cast_choose_mul_choose_le {τ b j : ℕ} (hε : 0 < ε) (hεs : 32 ≤ ε * s)
    (hτ : τ ≤ 5 * ε * (K * s)) (hb : b ≤ K * s / 2 + ε * (K * s) + 1)
    (hj : 2 ^ 9 * (ε * s) < j) (hjs : j ≤ s) :
    (τ.choose j : ℝ) * b.choose (s - j) ≤ exp (8 * ε * s - j) * ⌊K * s / 2⌋₊.choose s := by
  obtain hK | hK := le_or_gt K 100
  · exact cast_choose_mul_choose_le_of_le hK hε hτ hj
  · exact cast_choose_mul_choose_le_of_lt hK hε hεs hτ hb hj hjs

/-- If `x ≤ exp y`, then `x * exp (-(504 * y)) ≤ exp (-(y / 2))`. -/
private lemma mul_exp_neg_le {x y : ℝ} (hy : 0 ≤ y) (hx : x ≤ exp y) :
    x * exp (-(504 * y)) ≤ exp (-(y / 2)) := by
  grw [hx, ← exp_add]
  gcongr
  linarith

/-- The sum over `j` with `2 ^ 9 * (ε * s) < j` of `τ.choose j * b.choose (s - j)` is at most
`exp (-(ε * s / 2)) * ⌊K * s / 2⌋₊.choose s`. -/
private lemma cast_sum_choose_mul_choose_le {τ b : ℕ} (hε : 0 < ε) (hεs : 32 ≤ ε * s)
    (hexp : s ≤ exp (ε * s)) (hτ : τ ≤ 5 * ε * (K * s))
    (hb : b ≤ K * s / 2 + ε * (K * s) + 1) :
    (∑ j ∈ Ioc ⌊2 ^ 9 * (ε * s)⌋₊ s, τ.choose j * b.choose (s - j) : ℕ) ≤
      exp (-(ε * s / 2)) * ⌊K * s / 2⌋₊.choose s := by
  push_cast
  grw [sum_le_card_nsmul _ _ (exp (-(504 * (ε * s))) * ⌊K * s / 2⌋₊.choose s) ?_]
  · grw [Nat.card_Ioc, nsmul_eq_mul, ← mul_assoc, Nat.sub_le, mul_exp_neg_le (by positivity) hexp]
  · intro j hj
    obtain ⟨hj₁, hj₂⟩ := mem_Ioc.1 hj
    have hj := Nat.lt_of_floor_lt hj₁
    grw [cast_choose_mul_choose_le hε hεs hτ hb hj hj₂]
    gcongr
    linarith

/-- A container with more than `(1 - ε) * (K * s) / 2` elements has at most
`exp (-(ε * s / 2)) * ⌊K * s / 2⌋₊.choose s` subsets with `s` elements that are not almost in a
progression. -/
private lemma cast_card_le_of_lt_card (hK : 2 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1 / 2 ^ 14)
    (hεs : 32 ≤ ε * s) (hexp : s ≤ exp (ε * s)) {A B : Finset ℤ} (hA : #A ≤ K * s)
    (hB : (1 - ε) * (K * s) / 2 < #B)
    (hAB : #((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A) ≤ ε ^ 2 * #B ^ 2)
    {ℬ : Finset (Finset ℤ)}
    (hℬ : ∀ J ∈ ℬ, J ⊆ B ∧ #J = s ∧
      ¬AlmostInProgression J (2 ^ 9 * (ε * s)) (K * s / 2 + 2 ^ 11 * (ε * (K * s)))) :
    #ℬ ≤ exp (-(ε * s / 2)) * ⌊K * s / 2⌋₊.choose s := by
  obtain ⟨hb, a, d, L, hL, hT⟩ := exists_progression_of_card_filter_add_notMem_le hε hε'
    (by linarith [mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ ε * s)]) hA hB hAB
  grw [card_le_sum_choose_mul_choose (θ := ⌊2 ^ 9 * (ε * s)⌋₊) ?_,
    cast_sum_choose_mul_choose_le hε hεs hexp hT hb]
  intro J hJ
  obtain ⟨hJB, hJs, hJ⟩ := hℬ J hJ
  refine ⟨hJB, hJs, (Nat.floor_lt (by positivity)).2 ?_⟩
  by_contra! h
  exact hJ (almostInProgression_of_card_inter_sdiff_le hJB (by linarith) h)

/-- Let `(B, A)` be a container for `m = ⌊K * s⌋₊` and `Y = Icc 1 n`. The number of subsets of `B`
with `s` elements that are not almost in a progression is at most
`exp (-(ε * s / 2)) * ⌊K * s / 2⌋₊.choose s`. -/
lemma cast_card_le_exp_mul_choose {n : ℕ} (hK : 2 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1 / 2 ^ 14)
    (hεs : 32 ≤ ε * s) (hexp : s ≤ exp (ε * s)) (hn : 4 ≤ log n) {A B : Finset ℤ}
    (hA : #A ≤ ⌊K * s⌋₊)
    (hAB : #B * log n ≤ ⌊K * s⌋₊ ∨
      #((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A) ≤ ε ^ 2 * #B ^ 2)
    {ℬ : Finset (Finset ℤ)}
    (hℬ : ∀ J ∈ ℬ, J ⊆ B ∧ #J = s ∧
      ¬AlmostInProgression J (2 ^ 9 * (ε * s)) (K * s / 2 + 2 ^ 11 * (ε * (K * s)))) :
    #ℬ ≤ exp (-(ε * s / 2)) * ⌊K * s / 2⌋₊.choose s := by
  have hKs : 0 ≤ K * s := by positivity
  have hm := Nat.floor_le hKs
  obtain hB | hB := le_or_gt (#B : ℝ) ((1 - ε) * (K * s) / 2)
  · have hsub : ℬ ⊆ B.powersetCard s := by
      intro J hJ
      obtain ⟨hJB, hJs, -⟩ := hℬ J hJ
      exact mem_powersetCard.2 ⟨hJB, hJs⟩
    grw [hsub, card_powersetCard, cast_choose_le_of_le hK ((Nat.cast_pos (α := ℝ)).1
      (pos_of_mul_pos_right (by linarith) hε.le)) (by linarith) (by linarith) hB]
  · refine cast_card_le_of_lt_card hK hε hε' hεs hexp (by grw [hA, hm]) hB
      (hAB.resolve_left (not_le.2 (hm.trans_lt ?_))) hℬ
    linarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) #B),
      mul_le_mul_of_nonneg_right hε' hKs]

end GivenDoubling
