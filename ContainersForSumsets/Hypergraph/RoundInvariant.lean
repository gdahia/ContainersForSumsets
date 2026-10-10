/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.Hypergraph.Round

/-!
# Invariants of a round

Properties of a round are proved as invariants of its steps. This file describes the result of
a step without reference to the choice of the processed vertex, gives the induction principle
along a round, and proves that the available edges are edges of the original hypergraph at
every step.
-/

public section

open Finset

namespace AsymmetricContainers

variable {γ κ : Type*} [DecidableEq γ] [DecidableEq κ] {b : ℕ} {τ : ℕ → ℕ → ℝ} {F : Finset γ}
  {G : Multiset (Finset γ × Finset κ)}

omit [DecidableEq κ] in
lemma vdeg_maxVertex_pos {G : Multiset (Finset γ × Finset κ)} (h : ∃ v, 0 < vdeg G v) :
    0 < vdeg G (maxVertex G h) :=
  h.choose_spec.trans_le (vdeg_le_vdeg_maxVertex h _)

lemma availAfter_le (τ : ℕ → ℕ → ℝ) (st : RoundState γ κ) (v : γ)
    (L : Multiset (Finset γ × Finset κ)) : availAfter τ st v L ≤ st.avail := by
  classical exact Multiset.filter_le _ _

lemma mem_availAfter {st : RoundState γ κ} {v : γ} {L : Multiset (Finset γ × Finset κ)}
    {e : Finset γ × Finset κ} :
    e ∈ availAfter τ st v L ↔ e ∈ st.avail ∧ v ∉ e.1 ∧
      ∀ T : Finset γ × Finset κ, T.1 ⊆ e.1 → T.2 ⊆ e.2 → T ≠ (∅, ∅) → ¬IsHeavy τ L T := by
  classical exact Multiset.mem_filter

/-- A step either leaves the state unchanged or processes a vertex `v` of positive degree in the
available edges, while fewer than `b` vertices are selected. -/
lemma step_eq_or (b : ℕ) (τ : ℕ → ℕ → ℝ) (F : Finset γ) (st : RoundState γ κ) :
    step b τ F st = st ∨ ∃ v, 0 < vdeg st.avail v ∧ #st.sel < b ∧
      step b τ F st =
        { avail := availAfter τ st v (linkAfter F st v)
          link := linkAfter F st v
          sel := if v ∈ F then insert v st.sel else st.sel
          rej := if v ∈ F then st.rej else insert v st.rej } := by
  by_cases h : #st.sel < b ∧ ∃ v, 0 < vdeg st.avail v
  · exact .inr ⟨_, vdeg_maxVertex_pos h.2, h.1, step_of_pos h⟩
  · exact .inl (step_of_not h)

/-- A property of the initial state that is preserved by every step holds along the round. -/
lemma runTo_induction {P : RoundState γ κ → Prop} (h₀ : P ⟨G, 0, ∅, ∅⟩)
    (h : ∀ st, P st → P (step b τ F st)) (k : ℕ) : P (runTo b τ F G k) := by
  induction k with
  | zero => exact h₀
  | succ k ih => exact runTo_succ b τ F G k ▸ h _ ih

lemma runTo_avail_le (k : ℕ) : (runTo b τ F G k).avail ≤ G := by
  refine runTo_induction (P := fun st ↦ st.avail ≤ G) le_rfl (fun st hst ↦ ?_) k
  obtain h | ⟨v, -, -, h⟩ := step_eq_or b τ F st <;> rw [h]
  exacts [hst, (availAfter_le ..).trans hst]

end AsymmetricContainers
