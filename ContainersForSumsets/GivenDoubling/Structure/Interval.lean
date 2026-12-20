/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.GivenDoubling.AlmostInProgression
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Group.Pointwise.Finset.Interval
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Lemma

/-!
# Subsets of an interval of integers

Two facts about subsets of `Icc 1 N` used in the proof of Theorem 5.1 of Campos, *On the number of
sets with a given doubling constant*. Such a set lies in a progression with `N` terms, and its
sumset has at most `2 * N` elements. The second fact gives the lower bound `N.choose s` for the
number of sets `J ⊆ Icc 1 n` with `#J = s` and `#(J + J) ≤ K * s` when `N ≤ n` and
`2 * N ≤ K * s`.
-/

public section

open Finset
open scoped Pointwise

namespace GivenDoubling

/-- A subset of `Icc 1 n` is almost in a progression with parameters `0 ≤ τ` and `n ≤ ℓ`. -/
lemma almostInProgression_of_subset_Icc {J : Finset ℤ} {n : ℕ} {τ ℓ : ℝ} (hJ : J ⊆ Icc 1 n)
    (hτ : 0 ≤ τ) (hn : n ≤ ℓ) : AlmostInProgression J τ ℓ := by
  refine ⟨∅, empty_subset _, by simpa using hτ, 1, 1, n, hn, ?_⟩
  intro z hz
  obtain ⟨h₁, h₂⟩ := mem_Icc.1 (hJ (sdiff_subset hz))
  simp only [mem_vadd_finset, mem_smul, mem_range, mem_singleton]
  exact ⟨z - 1, ⟨(z - 1).toNat, by grind, 1, rfl, by grind [nsmul_eq_mul]⟩, by simp⟩

/-- The sumset of a subset of `Icc 1 N` has at most `2 * N` elements. -/
private lemma card_add_self_le_of_subset_Icc {J : Finset ℤ} {N : ℕ} (hJ : J ⊆ Icc 1 N) :
    #(J + J) ≤ 2 * N := by
  grw [hJ, Icc_add_Icc_subset, Int.card_Icc]
  grind

/-- If `N ≤ n` and `2 * N ≤ K * s`, then there are at least `N.choose s` sets `J ⊆ Icc 1 n` with
`#J = s` and `#(J + J) ≤ K * s`. -/
lemma choose_le_card_of_forall_mem {n s N : ℕ} {K : ℝ} (hN : N ≤ n) (hK : 2 * N ≤ K * s)
    {𝒥 : Finset (Finset ℤ)}
    (h : ∀ J ⊆ Icc (1 : ℤ) n, #J = s → #(J + J) ≤ K * s → J ∈ 𝒥) : N.choose s ≤ #𝒥 := by
  have hsub : (Icc (1 : ℤ) N).powersetCard s ⊆ 𝒥 := by
    intro J hJ
    obtain ⟨hJN, rfl⟩ := mem_powersetCard.1 hJ
    refine h J (hJN.trans (Icc_subset_Icc_right (mod_cast hN))) rfl ?_
    grw [card_add_self_le_of_subset_Icc hJN, ← hK]
    simp
  simpa using card_le_card hsub

end GivenDoubling
