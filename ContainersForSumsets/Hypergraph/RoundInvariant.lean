/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.Hypergraph.Round
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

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
  {G L : Multiset (Finset γ × Finset κ)} {st : RoundState γ κ} {v : γ} {e₀ T₀ : Finset γ}
  {e₁ T₁ : Finset κ}

omit [DecidableEq κ] in
lemma vdeg_maxVertex_pos (h : ∃ v, 0 < vdeg G v) : 0 < vdeg G (maxVertex G h) :=
  h.choose_spec.trans_le (vdeg_le_vdeg_maxVertex h _)

lemma availAfter_le (τ : ℕ → ℕ → ℝ) (st : RoundState γ κ) (v : γ)
    (L : Multiset (Finset γ × Finset κ)) : availAfter τ st v L ≤ st.avail := by
  classical exact Multiset.filter_le _ _

private lemma mem_availAfter :
    (e₀, e₁) ∈ availAfter τ st v L ↔ (e₀, e₁) ∈ st.avail ∧ v ∉ e₀ ∧
      ∀ T₀ T₁, T₀ ⊆ e₀ → T₁ ⊆ e₁ → (T₀, T₁) ≠ (∅, ∅) → ¬IsHeavy τ L (T₀, T₁) := by
  classical exact Multiset.mem_filter

lemma notMem_of_mem_availAfter (he : (e₀, e₁) ∈ availAfter τ st v L) : v ∉ e₀ := by
  grind [mem_availAfter]

/-- No nonempty pair contained in an edge that is available after a step is heavy in the new
link. -/
lemma not_isHeavy_of_mem_availAfter (he : (e₀, e₁) ∈ availAfter τ st v L) (h₀ : T₀ ⊆ e₀)
    (h₁ : T₁ ⊆ e₁) (hT : (T₀, T₁) ≠ (∅, ∅)) : ¬IsHeavy τ L (T₀, T₁) := by
  obtain ⟨-, -, h⟩ := mem_availAfter.1 he
  exact h T₀ T₁ h₀ h₁ hT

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
  · obtain ⟨hb, hv⟩ := h
    exact .inr ⟨_, vdeg_maxVertex_pos hv, hb, step_of_pos hb hv⟩
  · exact .inl (step_of_not h)

/-- A property of the initial state that is preserved by every step holds along the round. -/
lemma runTo_induction {P : RoundState γ κ → Prop} (h₀ : P ⟨G, 0, ∅, ∅⟩)
    (h : ∀ st, P st → P (step b τ F st)) (k : ℕ) : P (runTo b τ F G k) := by
  induction k with
  | zero => exact h₀
  | succ k ih => exact runTo_succ b τ F G k ▸ h _ ih

private lemma step_avail_le (st : RoundState γ κ) : (step b τ F st).avail ≤ st.avail := by
  obtain h | ⟨v, -, -, h⟩ := step_eq_or b τ F st <;> rw [h]
  exact availAfter_le ..

lemma runTo_avail_le (k : ℕ) : (runTo b τ F G k).avail ≤ G :=
  runTo_induction (P := fun st ↦ st.avail ≤ G) le_rfl (fun st hst ↦ (step_avail_le st).trans hst) k

end AsymmetricContainers
