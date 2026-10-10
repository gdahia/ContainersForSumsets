/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.Hypergraph.Round
import ContainersForSumsets.Hypergraph.RoundInvariant

/-!
# Basic properties of a round

The available edges are edges of the original hypergraph, the selected vertices lie in the
selection set and the rejected ones do not, every edge of the link is an original edge with a
selected vertex removed, and the round only depends on the selection set through the selected
vertices.
-/

public section

open Finset

namespace AsymmetricContainers

variable {γ κ : Type*} [DecidableEq γ] [DecidableEq κ] {b : ℕ} {τ : ℕ → ℕ → ℝ} {F F' : Finset γ}
  {G : Multiset (Finset γ × Finset κ)}

lemma run_avail_le : (run b τ F G).avail ≤ G :=
  runTo_avail_le _

lemma run_sel_subset : (run b τ F G).sel ⊆ F := by
  refine runTo_induction (P := fun st ↦ st.sel ⊆ F) (empty_subset _) (fun st hst ↦ ?_) _
  obtain h | ⟨v, -, -, h⟩ := step_eq_or b τ F st <;> rw [h]
  · exact hst
  · grind

lemma disjoint_run_rej : Disjoint (run b τ F G).rej F := by
  refine runTo_induction (P := fun st ↦ Disjoint st.rej F) (disjoint_empty_left _)
    (fun st hst ↦ ?_) _
  obtain h | ⟨v, -, -, h⟩ := step_eq_or b τ F st <;> rw [h]
  · exact hst
  · grind

lemma card_run_sel_le : #(run b τ F G).sel ≤ b := by
  refine runTo_induction (P := fun st ↦ #st.sel ≤ b) (Nat.zero_le _) (fun st hst ↦ ?_) _
  obtain h | ⟨v, -, hb, h⟩ := step_eq_or b τ F st <;> rw [h]
  · exact hst
  · grind [card_insert_le]

private lemma exists_mem_of_mem_runTo (k : ℕ) {v : γ}
    (hv : v ∈ (runTo b τ F G k).sel ∪ (runTo b τ F G k).rej) : ∃ e ∈ G, v ∈ e.1 := by
  induction k with
  | zero => simp at hv
  | succ k ih =>
    rw [runTo_succ] at hv
    obtain h | ⟨u, hu, -, h⟩ := step_eq_or b τ F (runTo b τ F G k)
    · exact ih (h ▸ hv)
    · obtain ⟨e, he, hue⟩ := Multiset.countP_pos.1 hu
      grind [Multiset.mem_of_le (runTo_avail_le k) he]

lemma exists_mem_of_mem_run_sel {v : γ} (hv : v ∈ (run b τ F G).sel) : ∃ e ∈ G, v ∈ e.1 :=
  exists_mem_of_mem_runTo _ (mem_union_left _ hv)

lemma exists_mem_of_mem_run_rej {v : γ} (hv : v ∈ (run b τ F G).rej) : ∃ e ∈ G, v ∈ e.1 :=
  exists_mem_of_mem_runTo _ (mem_union_right _ hv)

omit [DecidableEq κ] in
private lemma mem_linkAfter {st : RoundState γ κ} {v : γ} {e : Finset γ × Finset κ} :
    e ∈ linkAfter F st v ↔
      e ∈ st.link ∨ v ∈ F ∧ ∃ A ∈ st.avail, v ∈ A.1 ∧ e = (A.1.erase v, A.2) := by
  by_cases hv : v ∈ F <;> simp [linkAfter, hv, and_assoc, eq_comm]

private lemma exists_of_mem_runTo_link (k : ℕ) {e : Finset γ × Finset κ}
    (he : e ∈ (runTo b τ F G k).link) : ∃ A ∈ G, ∃ v ∈ A.1, v ∈ F ∧ e = (A.1.erase v, A.2) := by
  induction k with
  | zero => simp at he
  | succ k ih =>
    rw [runTo_succ] at he
    obtain h | ⟨u, -, -, h⟩ := step_eq_or b τ F (runTo b τ F G k)
    · exact ih (h ▸ he)
    · rw [h, mem_linkAfter] at he
      obtain he | ⟨hu, A, hA, huA, rfl⟩ := he
      · exact ih he
      · exact ⟨A, Multiset.mem_of_le (runTo_avail_le k) hA, u, huA, hu, rfl⟩

/-- Every edge of the link is an edge of `G` with a vertex of `F` removed from its active
part. -/
lemma exists_of_mem_run_link {e : Finset γ × Finset κ} (he : e ∈ (run b τ F G).link) :
    ∃ A ∈ G, ∃ v ∈ A.1, v ∈ F ∧ e = (A.1.erase v, A.2) :=
  exists_of_mem_runTo_link _ he

private lemma card_availAfter_lt {st : RoundState γ κ} {v : γ} (hv : 0 < vdeg st.avail v)
    (L : Multiset (Finset γ × Finset κ)) : (availAfter τ st v L).card < st.avail.card := by
  obtain ⟨e, he, hve⟩ := Multiset.countP_pos.1 hv
  refine Multiset.card_lt_card (lt_of_le_of_ne (availAfter_le ..) fun h ↦ ?_)
  rw [← h, mem_availAfter] at he
  exact he.2.1 hve

private lemma card_step_avail_lt {st : RoundState γ κ}
    (h : #st.sel < b ∧ ∃ v, 0 < vdeg st.avail v) :
    (step b τ F st).avail.card < st.avail.card := by
  rw [step_of_pos h]
  exact card_availAfter_lt (vdeg_maxVertex_pos h.2) _

/-- Along the round, each step removes an available edge until no step changes the state. -/
private lemma card_runTo_avail_add_le_or (b : ℕ) (τ : ℕ → ℕ → ℝ) (F : Finset γ)
    (G : Multiset (Finset γ × Finset κ)) (k : ℕ) :
    (runTo b τ F G k).avail.card + k ≤ G.card ∨
      ¬(#(runTo b τ F G k).sel < b ∧ ∃ v, 0 < vdeg (runTo b τ F G k).avail v) := by
  induction k with
  | zero => exact .inl le_rfl
  | succ k ih =>
    rw [runTo_succ]
    by_cases h : #(runTo b τ F G k).sel < b ∧ ∃ v, 0 < vdeg (runTo b τ F G k).avail v
    · grind [card_step_avail_lt (τ := τ) (F := F) h]
    · rw [step_of_not h]
      exact .inr h

/-- The round stops only after `b` selections or when no available edge has a vertex in its
active part. -/
lemma card_run_sel_eq_or (u : γ) : #(run b τ F G).sel = b ∨ vdeg (run b τ F G).avail u = 0 := by
  have hb := card_run_sel_le (b := b) (τ := τ) (F := F) (G := G)
  have hu : vdeg (run b τ F G).avail u ≤ (run b τ F G).avail.card := Multiset.countP_le_card _ _
  rw [run] at hb hu ⊢
  grind [card_runTo_avail_add_le_or b τ F G G.card]

private lemma sel_subset_step_sel (st : RoundState γ κ) : st.sel ⊆ (step b τ F st).sel := by
  obtain h | ⟨v, -, -, h⟩ := step_eq_or b τ F st <;> rw [h]
  grind

private lemma runTo_sel_subset {k m : ℕ} (h : k ≤ m) :
    (runTo b τ F G k).sel ⊆ (runTo b τ F G m).sel :=
  monotone_nat_of_le_succ (f := fun k ↦ (runTo b τ F G k).sel)
    (fun k ↦ runTo_succ b τ F G k ▸ sel_subset_step_sel _) h

private lemma step_eq_of_subset {st : RoundState γ κ} (hF : F' ⊆ F)
    (h : (step b τ F st).sel ⊆ F') : step b τ F' st = step b τ F st := by
  by_cases hst : #st.sel < b ∧ ∃ v, 0 < vdeg st.avail v
  · rw [step_of_pos hst] at h ⊢
    rw [step_of_pos hst]
    have hv : maxVertex st.avail hst.2 ∈ F' ↔ maxVertex st.avail hst.2 ∈ F :=
      ⟨fun hv ↦ hF hv, fun hv ↦ h (by simp [hv])⟩
    simp [linkAfter, hv]
  · rw [step_of_not hst, step_of_not hst]

private lemma runTo_eq_of_subset (hF : F' ⊆ F) (h : (run b τ F G).sel ⊆ F') {k : ℕ}
    (hk : k ≤ G.card) : runTo b τ F' G k = runTo b τ F G k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [runTo_succ, runTo_succ, ih (by grind)]
    refine step_eq_of_subset hF (subset_trans ?_ h)
    rw [← runTo_succ]
    exact runTo_sel_subset hk

/-- The round with selection set `F` only depends on the selected vertices: a subset of `F`
containing them gives the same round. -/
theorem run_eq_of_subset (hF : F' ⊆ F) (h : (run b τ F G).sel ⊆ F') :
    run b τ F' G = run b τ F G :=
  runTo_eq_of_subset hF h le_rfl

end AsymmetricContainers
