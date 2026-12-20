/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.GivenDoubling.AlmostInProgression
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ContainersForSumsets.GivenDoubling.Structure.Container
import ContainersForSumsets.GivenDoubling.Structure.Interval
import ContainersForSumsets.GivenDoubling.Structure.Parameters
import ContainersForSumsets.Sumset.Containers
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset

/-!
# The typical structure of a set with a given doubling

Theorem 5.1 of Campos, *On the number of sets with a given doubling constant*. Let `2 ≤ K` with
`2 ^ 120 * K * log n ^ 3 ≤ s` and write `x` for `K ^ (1 / 6) * s ^ (5 / 6) * √(log n)`. Among the
sets `J ⊆ Icc 1 n` with `#J = s` and `#(J + J) ≤ K * s`, the proportion of those that are not
contained, up to at most `2 ^ 15 * x` elements, in an arithmetic progression with at most
`K * s / 2 + 2 ^ 17 * (K * x)` terms is at most `exp (-x)`.

## Main statements

* `GivenDoubling.card_filter_not_exists_progression_le_exp_mul`: Theorem 5.1.
-/

public section

open Finset Real
open scoped Pointwise

namespace GivenDoubling

variable {n s : ℕ} {K ε : ℝ} {ℬ 𝒥 : Finset (Finset ℤ)}

/-- The sets with `#(J + J) ≤ K * s` are covered by the containers of a family `𝒜`, and each
container has few subsets with `s` elements that are not almost in a progression. -/
private lemma cast_card_le_card_mul (hK : 2 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1 / 2 ^ 14)
    (hεs : 32 ≤ ε * s) (hexp : s ≤ exp (ε * s)) (hn : 4 ≤ log n)
    {𝒜 : Finset (Finset ℤ × Finset ℤ)}
    (hcover : ∀ J ⊆ Icc (1 : ℤ) n, ∀ I : Finset ℤ, J + J ⊆ I → #I ≤ ⌊K * s⌋₊ →
      ∃ B A, (B, A) ∈ 𝒜 ∧ A ⊆ I ∧ J ⊆ B)
    (h𝒜 : ∀ B A, (B, A) ∈ 𝒜 → B ⊆ Icc (1 : ℤ) n ∧ A ⊆ Icc (1 : ℤ) n + Icc (1 : ℤ) n ∧
      #A ≤ ⌊K * s⌋₊ ∧ (#B * log n ≤ ⌊K * s⌋₊ ∨
        #((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A) ≤ ε ^ 2 * #B ^ 2))
    (hℬ : ∀ J ∈ ℬ, J ⊆ Icc (1 : ℤ) n ∧ #J = s ∧ #(J + J) ≤ K * s ∧
      ¬AlmostInProgression J (2 ^ 9 * (ε * s)) (K * s / 2 + 2 ^ 11 * (ε * (K * s)))) :
    #ℬ ≤ #𝒜 * (exp (-(ε * s / 2)) * ⌊K * s / 2⌋₊.choose s) := by
  have hsub : ℬ ⊆ 𝒜.biUnion fun (B, _) ↦ {J ∈ ℬ | J ⊆ B} := by
    intro J hJ
    obtain ⟨hJn, -, hJK, -⟩ := hℬ J hJ
    obtain ⟨B, A, hp, -, hJB⟩ := hcover J hJn (J + J) Subset.rfl (Nat.le_floor hJK)
    exact mem_biUnion.2 ⟨(B, A), hp, mem_filter.2 ⟨hJ, hJB⟩⟩
  grw [hsub, card_biUnion_le, Nat.cast_sum, ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  rintro ⟨B, A⟩ hp
  obtain ⟨-, -, hA, hAB⟩ := h𝒜 B A hp
  refine cast_card_le_exp_mul_choose hK hε hε' hεs hexp hn hA hAB ?_
  intro J hJ
  obtain ⟨hJ, hJB⟩ := mem_filter.1 hJ
  obtain ⟨-, hJs, -, hJ'⟩ := hℬ J hJ
  exact ⟨hJB, hJs, hJ'⟩

/-- Theorem 5.1 in terms of the parameter `ε` of the container theorem, when `K * s / 2 ≤ n`. The
subsets of `Icc 1 ⌊K * s / 2⌋₊` with `s` elements give the lower bound for `#𝒥`. -/
private lemma cast_card_le_exp_mul_card (hK : 2 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1 / 2 ^ 14)
    (hεs : 32 ≤ ε * s) (hexp : s ≤ exp (ε * s)) (hn : 4 ≤ log n) (hKn : K * s / 2 ≤ n)
    (hc : ∀ m : ℝ, m ≤ K * s → 2 ^ 16 / ε ^ 2 * √m * log n ^ (3 / 2 : ℝ) ≤ ε * s / 4)
    (hℬ : ∀ J ∈ ℬ, J ⊆ Icc (1 : ℤ) n ∧ #J = s ∧ #(J + J) ≤ K * s ∧
      ¬AlmostInProgression J (2 ^ 9 * (ε * s)) (K * s / 2 + 2 ^ 11 * (ε * (K * s))))
    (h𝒥 : ∀ J ⊆ Icc (1 : ℤ) n, #J = s → #(J + J) ≤ K * s → J ∈ 𝒥) :
    #ℬ ≤ exp (-(ε * s / 4)) * #𝒥 := by
  have hKs : 0 ≤ K * s := by positivity
  obtain ⟨𝒜, h𝒜, hprop, hcover⟩ :=
    SumsetContainers.exists_family_card_le_exp_forall_exists_subset ⌊K * s⌋₊ (Icc (1 : ℤ) n) hε
      (by linarith)
  simp only [Int.card_Icc, add_sub_cancel_right, Int.toNat_natCast] at h𝒜 hprop
  grw [cast_card_le_card_mul hK hε hε' hεs hexp hn hcover hprop hℬ, h𝒜, hc _ (Nat.floor_le hKs),
    choose_le_card_of_forall_mem (Nat.floor_le_of_le hKn)
      (by linarith [Nat.floor_le (div_nonneg hKs zero_le_two)]) h𝒥, ← mul_assoc, ← exp_add]
  gcongr
  linarith

/-- If every member of `ℬ` is almost in a progression, then at most `c` members of `ℬ` are not,
for every `0 ≤ c`. -/
private lemma cast_card_le_of_forall_almostInProgression {τ ℓ c : ℝ} (hc : 0 ≤ c)
    (hℬ : ∀ J ∈ ℬ, J ⊆ Icc (1 : ℤ) n ∧ #J = s ∧ #(J + J) ≤ K * s ∧ ¬AlmostInProgression J τ ℓ)
    (h : ∀ J ∈ ℬ, AlmostInProgression J τ ℓ) : #ℬ ≤ c := by
  rw [eq_empty_of_forall_notMem (s := ℬ) ?_, card_empty, Nat.cast_zero]
  · exact hc
  · intro J hJ
    obtain ⟨-, -, -, hJ'⟩ := hℬ J hJ
    exact hJ' (h J hJ)

/-- Theorem 5.1 for finite sets `ℬ` and `𝒥` of sets of integers. -/
private lemma cast_card_le_exp_neg_mul_card (hK : 2 ≤ K) (hs : 2 ^ 120 * K * log n ^ 3 ≤ s)
    (hℬ : ∀ J ∈ ℬ, J ⊆ Icc (1 : ℤ) n ∧ #J = s ∧ #(J + J) ≤ K * s ∧
      ¬AlmostInProgression J (2 ^ 15 * (K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log n)))
        (K * s / 2 + 2 ^ 17 * (K ^ (7 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log n))))
    (h𝒥 : ∀ J ⊆ Icc (1 : ℤ) n, #J = s → #(J + J) ≤ K * s → J ∈ 𝒥) :
    #ℬ ≤ exp (-(K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log n))) * #𝒥 := by
  obtain rfl | hs₀ := s.eq_zero_or_pos
  · refine cast_card_le_of_forall_almostInProgression (by positivity) hℬ ?_
    intro J hJ
    obtain ⟨-, hJs, -⟩ := hℬ J hJ
    exact almostInProgression_of_subset_Icc (n := 0) (card_eq_zero.1 hJs ▸ empty_subset _)
      (by positivity) (by simp)
  obtain hn | hn := le_or_gt (n : ℝ)
    (K * s / 2 + 2 ^ 17 * (K ^ (7 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log n)))
  · refine cast_card_le_of_forall_almostInProgression (by positivity) hℬ ?_
    intro J hJ
    obtain ⟨hJn, -⟩ := hℬ J hJ
    exact almostInProgression_of_subset_Icc hJn (by positivity) hn
  have hKn : K * s / 2 < n := by
    linarith [(by positivity : 0 ≤ K ^ (7 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log n))]
  have hsn : s < n := (Nat.cast_lt (α := ℝ)).1
    (by linarith [mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) s)])
  obtain ⟨ε, hε, hε', hεs, hexp, hx, hx', hc⟩ := exists_parameter hK hs₀ hsn hs
  rw [hx, hx'] at hℬ
  grw [hx, cast_card_le_exp_mul_card hK hε hε' hεs hexp (four_le_log hK hs₀ hsn hs) hKn.le hc ?_
    h𝒥]
  · gcongr
    linarith
  · intro J hJ
    obtain ⟨hJn, hJs, hJK, hJ⟩ := hℬ J hJ
    exact ⟨hJn, hJs, hJK, fun h ↦ hJ (h.mono (by linarith) (by linarith))⟩

open Classical in
/-- Theorem 5.1 for the predicate `AlmostInProgression`. -/
lemma card_not_almostInProgression_le {n s : ℕ} {K : ℝ} (hK : 2 ≤ K)
    (hs : 2 ^ 120 * K * log n ^ 3 ≤ s) :
    #{J ∈ (Icc (1 : ℤ) n).powersetCard s | #(J + J) ≤ K * s ∧
        ¬AlmostInProgression J (2 ^ 15 * (K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log n)))
          (K * s / 2 + 2 ^ 17 * (K ^ (7 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log n)))} ≤
      exp (-(K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log n))) *
        #{J ∈ (Icc (1 : ℤ) n).powersetCard s | #(J + J) ≤ K * s} := by
  refine cast_card_le_exp_neg_mul_card hK hs ?_ ?_
  · intro J hJ
    simpa [and_assoc] using hJ
  · intro J hJ hJs hJK
    exact mem_filter.2 ⟨mem_powersetCard.2 ⟨hJ, hJs⟩, hJK⟩

open Classical in
/-- **Theorem 5.1**. Let `2 ≤ K` with `2 ^ 120 * K * log n ^ 3 ≤ s` and write `x` for
`K ^ (1 / 6) * s ^ (5 / 6) * √(log n)`. Among the sets `J ⊆ Icc 1 n` with `#J = s` and
`#(J + J) ≤ K * s`, the number of those for which no `T ⊆ J` with `#T ≤ 2 ^ 15 * x` leaves `J \ T`
inside an arithmetic progression with at most `K * s / 2 + 2 ^ 17 * (K * x)` terms is at most
`exp (-x)` times the number of all of them. -/
theorem card_filter_not_exists_progression_le_exp_mul {n s : ℕ} {K : ℝ} (hK : 2 ≤ K)
    (hs : 2 ^ 120 * K * log n ^ 3 ≤ s) :
    #{J ∈ (Icc (1 : ℤ) n).powersetCard s | #(J + J) ≤ K * s ∧
        ¬∃ T ⊆ J, #T ≤ 2 ^ 15 * (K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log n)) ∧
          ∃ (a d : ℤ) (L : ℕ),
            L ≤ K * s / 2 + 2 ^ 17 * (K ^ (7 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log n)) ∧
            J \ T ⊆ a +ᵥ range L • {d}} ≤
      exp (-(K ^ (1 / 6 : ℝ) * s ^ (5 / 6 : ℝ) * √(log n))) *
        #{J ∈ (Icc (1 : ℤ) n).powersetCard s | #(J + J) ≤ K * s} := by
  convert card_not_almostInProgression_le hK hs using 4
  rfl

end GivenDoubling
