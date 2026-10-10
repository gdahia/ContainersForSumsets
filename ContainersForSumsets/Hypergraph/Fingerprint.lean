/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.Hypergraph.Construction
import ContainersForSumsets.Hypergraph.RoundBasic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The fingerprint determines the container

The fingerprint of the algorithm with selection sets `F` is contained in `F`, has at most
`r₀ * b` and `r₁ * b` elements, and the algorithm with the fingerprint as selection sets
produces the same container.
-/

public section

open Finset

namespace AsymmetricContainers

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {P : Params}
  {H : Multiset (Finset α × Finset β)} {F : Finset α × Finset β}

lemma fingerprint_fst_subset : (fingerprint P H F).1 ⊆ F.1 :=
  biUnion_subset.2 fun _ _ ↦ run_sel_subset

lemma fingerprint_snd_subset : (fingerprint P H F).2 ⊆ F.2 :=
  biUnion_subset.2 fun _ _ ↦ run_sel_subset

lemma card_fingerprint_fst_le (h : stopIdx P H F < P.r₀ + P.r₁) :
    #(fingerprint P H F).1 ≤ P.r₀ * P.b := by
  refine (card_biUnion_le_card_mul _ _ _ fun _ _ ↦ card_run_sel_le).trans ?_
  rw [Nat.card_Ico]
  exact Nat.mul_le_mul_right _ (by grind)

lemma card_fingerprint_snd_le : #(fingerprint P H F).2 ≤ P.r₁ * P.b := by
  refine (card_biUnion_le_card_mul _ _ _ fun _ _ ↦ card_run_sel_le).trans ?_
  rw [card_range]
  exact Nat.mul_le_mul_right _ (min_le_right _ _)

lemma le_stopIdx_of_fingerprint_fst_nonempty (h : (fingerprint P H F).1.Nonempty) :
    P.r₁ ≤ stopIdx P H F := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨s, hs, -⟩ := mem_biUnion.1 hv
  grind

private lemma round₁_fingerprint_of_level {s : ℕ}
    (hl : level P H (fingerprint P H F) s = level P H F s) (hs : s ≤ stopIdx P H F)
    (hlt : s < P.r₁) : round₁ P H (fingerprint P H F) s = round₁ P H F s := by
  rw [round₁, hl]
  exact run_eq_of_subset fingerprint_snd_subset
    (subset_biUnion_of_mem (fun s ↦ (round₁ P H F s).sel) (by grind))

private lemma round₀_fingerprint_of_level {s : ℕ}
    (hl : level P H (fingerprint P H F) s = level P H F s) (hs : s ≤ stopIdx P H F)
    (hle : P.r₁ ≤ s) : round₀ P H (fingerprint P H F) s = round₀ P H F s := by
  rw [round₀, hl]
  exact run_eq_of_subset fingerprint_fst_subset
    (subset_biUnion_of_mem (fun s ↦ (round₀ P H F s).sel) (by grind))

/-- Up to the round after the one at which the algorithm stops, the hypergraphs of the algorithm
with the fingerprint as selection sets are those of the original algorithm. -/
private lemma level_fingerprint {s : ℕ} (hs : s ≤ stopIdx P H F + 1) :
    level P H (fingerprint P H F) s = level P H F s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    obtain hlt | hle := lt_or_ge s P.r₁
    · rw [level_succ_of_lt hlt, level_succ_of_lt hlt,
        round₁_fingerprint_of_level (ih (by grind)) (by grind) hlt]
    · rw [level_succ_of_le hle, level_succ_of_le hle,
        round₀_fingerprint_of_level (ih (by grind)) (by grind) hle]

private lemma round₁_fingerprint {s : ℕ} (hs : s ≤ stopIdx P H F) (hlt : s < P.r₁) :
    round₁ P H (fingerprint P H F) s = round₁ P H F s :=
  round₁_fingerprint_of_level (level_fingerprint (by grind)) hs hlt

private lemma round₀_fingerprint {s : ℕ} (hs : s ≤ stopIdx P H F) (hle : P.r₁ ≤ s) :
    round₀ P H (fingerprint P H F) s = round₀ P H F s :=
  round₀_fingerprint_of_level (level_fingerprint (by grind)) hs hle

private lemma stops_fingerprint_iff {s : ℕ} (hs : s ≤ stopIdx P H F) :
    Stops P H (fingerprint P H F) s ↔ Stops P H F s := by
  rw [Stops, Stops, level_fingerprint (by grind)]

/-- If the algorithm stops, `stopIdx` is the first round at which it does. -/
private lemma stopIdx_eq_iff (h : ∃ s, Stops P H F s) {n : ℕ} :
    stopIdx P H F = n ↔ Stops P H F n ∧ ∀ k < n, ¬Stops P H F k := by
  classical
  rw [stopIdx, dite_eq_left h]
  exact Nat.find_eq_iff h

/-- The algorithm run with its own fingerprint as selection sets stops at the same round. -/
private lemma stopIdx_fingerprint (h : ∃ s, Stops P H F s) :
    stopIdx P H (fingerprint P H F) = stopIdx P H F := by
  have hF := (stopIdx_eq_iff h).1 rfl
  have hS := (stops_fingerprint_iff le_rfl).2 hF.1
  exact (stopIdx_eq_iff ⟨_, hS⟩).2
    ⟨hS, fun k hk hk' ↦ hF.2 k hk ((stops_fingerprint_iff hk.le).1 hk')⟩

/-- The algorithm run with its own fingerprint as selection sets produces the same
container. -/
theorem container_fingerprint (V₁ : Finset β) (h : ∃ s, Stops P H F s) :
    container P H V₁ (fingerprint P H F) = container P H V₁ F := by
  rw [container, container, stopIdx_fingerprint h]
  split_ifs with hlt
  · rw [round₁_fingerprint le_rfl hlt]
  · rw [round₀_fingerprint le_rfl (not_lt.1 hlt)]

end AsymmetricContainers
