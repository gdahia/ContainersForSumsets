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

The fingerprint $(S_0, S_1)$ of the algorithm with selection sets $F_0$ and $F_1$ satisfies
$S_0 \subseteq F_0$, $S_1 \subseteq F_1$, $|S_0| \le r_0 b$ and $|S_1| \le r_1 b$, and the
algorithm with the fingerprint as selection sets produces the same container.
-/

public section

open Finset

namespace AsymmetricContainers

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {P : Params}
  {H : Multiset (Finset α × Finset β)} {F₀ : Finset α} {F₁ : Finset β} {s : ℕ}

lemma fingerprint₀_subset : fingerprint₀ P H F₀ F₁ ⊆ F₀ :=
  biUnion_subset.2 fun _ _ ↦ run_sel_subset

lemma fingerprint₁_subset : fingerprint₁ P H F₀ F₁ ⊆ F₁ :=
  biUnion_subset.2 fun _ _ ↦ run_sel_subset

lemma card_fingerprint₀_le (h : stopRound P H F₀ F₁ < P.r₀ + P.r₁) :
    #(fingerprint₀ P H F₀ F₁) ≤ P.r₀ * P.b := by
  refine (card_biUnion_le_card_mul _ _ _ fun _ _ ↦ card_run_sel_le).trans ?_
  rw [Nat.card_Ico]
  exact Nat.mul_le_mul_right _ (by grind)

lemma card_fingerprint₁_le : #(fingerprint₁ P H F₀ F₁) ≤ P.r₁ * P.b := by
  refine (card_biUnion_le_card_mul _ _ _ fun _ _ ↦ card_run_sel_le).trans ?_
  rw [card_range]
  exact Nat.mul_le_mul_right _ (min_le_right _ _)

lemma le_stopRound_of_fingerprint₀_nonempty (h : (fingerprint₀ P H F₀ F₁).Nonempty) :
    P.r₁ ≤ stopRound P H F₀ F₁ := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨s, hs, -⟩ := mem_biUnion.1 hv
  grind

private lemma round₁_fingerprint_of_level
    (hl : level P H (fingerprint₀ P H F₀ F₁) (fingerprint₁ P H F₀ F₁) s = level P H F₀ F₁ s)
    (hs : s ≤ stopRound P H F₀ F₁) (hlt : s < P.r₁) :
    round₁ P H (fingerprint₀ P H F₀ F₁) (fingerprint₁ P H F₀ F₁) s = round₁ P H F₀ F₁ s := by
  rw [round₁, hl]
  exact run_eq_of_subset fingerprint₁_subset
    (subset_biUnion_of_mem (fun s ↦ (round₁ P H F₀ F₁ s).sel) (by grind))

private lemma round₀_fingerprint_of_level
    (hl : level P H (fingerprint₀ P H F₀ F₁) (fingerprint₁ P H F₀ F₁) s = level P H F₀ F₁ s)
    (hs : s ≤ stopRound P H F₀ F₁) (hle : P.r₁ ≤ s) :
    round₀ P H (fingerprint₀ P H F₀ F₁) (fingerprint₁ P H F₀ F₁) s = round₀ P H F₀ F₁ s := by
  rw [round₀, hl]
  exact run_eq_of_subset fingerprint₀_subset
    (subset_biUnion_of_mem (fun s ↦ (round₀ P H F₀ F₁ s).sel) (by grind))

/-- Up to the round after the one at which the algorithm stops, the hypergraphs of the algorithm
with the fingerprint as selection sets are those of the original algorithm. -/
private lemma level_fingerprint (hs : s ≤ stopRound P H F₀ F₁ + 1) :
    level P H (fingerprint₀ P H F₀ F₁) (fingerprint₁ P H F₀ F₁) s = level P H F₀ F₁ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    obtain hlt | hle := lt_or_ge s P.r₁
    · rw [level_succ_of_lt hlt, level_succ_of_lt hlt,
        round₁_fingerprint_of_level (ih (by grind)) (by grind) hlt]
    · rw [level_succ_of_le hle, level_succ_of_le hle,
        round₀_fingerprint_of_level (ih (by grind)) (by grind) hle]

private lemma round₁_fingerprint (hs : s ≤ stopRound P H F₀ F₁) (hlt : s < P.r₁) :
    round₁ P H (fingerprint₀ P H F₀ F₁) (fingerprint₁ P H F₀ F₁) s = round₁ P H F₀ F₁ s :=
  round₁_fingerprint_of_level (level_fingerprint (by grind)) hs hlt

private lemma round₀_fingerprint (hs : s ≤ stopRound P H F₀ F₁) (hle : P.r₁ ≤ s) :
    round₀ P H (fingerprint₀ P H F₀ F₁) (fingerprint₁ P H F₀ F₁) s = round₀ P H F₀ F₁ s :=
  round₀_fingerprint_of_level (level_fingerprint (by grind)) hs hle

private lemma stops_fingerprint_iff (hs : s ≤ stopRound P H F₀ F₁) :
    Stops P H (fingerprint₀ P H F₀ F₁) (fingerprint₁ P H F₀ F₁) s ↔ Stops P H F₀ F₁ s := by
  rw [Stops, Stops, level_fingerprint (by grind)]

/-- The algorithm run with its own fingerprint as selection sets stops at the same round. -/
private lemma stopRound_fingerprint (h : ∃ s, Stops P H F₀ F₁ s) :
    stopRound P H (fingerprint₀ P H F₀ F₁) (fingerprint₁ P H F₀ F₁) = stopRound P H F₀ F₁ := by
  have hS := (stops_fingerprint_iff le_rfl).2 (stops_stopRound h)
  refine (stopRound_le hS).antisymm (not_lt.1 ?_)
  intro hlt
  exact not_stops_of_lt_stopRound hlt
    ((stops_fingerprint_iff hlt.le).1 (stops_stopRound ⟨_, hS⟩))

/-- The algorithm run with its own fingerprint as selection sets produces the same first set of
the container. -/
lemma container₀_fingerprint (h : ∃ s, Stops P H F₀ F₁ s) :
    container₀ P H (fingerprint₀ P H F₀ F₁) (fingerprint₁ P H F₀ F₁) = container₀ P H F₀ F₁ := by
  obtain hs | hs := lt_or_ge (stopRound P H F₀ F₁) P.r₁
  · rw [container₀_of_lt hs, container₀_of_lt (by rwa [stopRound_fingerprint h])]
  · rw [container₀_of_le hs, container₀_of_le (by rwa [stopRound_fingerprint h]),
      stopRound_fingerprint h, round₀_fingerprint le_rfl hs]

/-- The algorithm run with its own fingerprint as selection sets produces the same second set of
the container. -/
lemma container₁_fingerprint (V₁ : Finset β) (h : ∃ s, Stops P H F₀ F₁ s) :
    container₁ P H V₁ (fingerprint₀ P H F₀ F₁) (fingerprint₁ P H F₀ F₁) =
      container₁ P H V₁ F₀ F₁ := by
  obtain hs | hs := lt_or_ge (stopRound P H F₀ F₁) P.r₁
  · rw [container₁_of_lt hs, container₁_of_lt (by rwa [stopRound_fingerprint h]),
      stopRound_fingerprint h, round₁_fingerprint le_rfl hs]
  · rw [container₁_of_le hs, container₁_of_le (by rwa [stopRound_fingerprint h])]

end AsymmetricContainers
