/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.Hypergraph.Round
import ContainersForSumsets.Hypergraph.RoundInvariant
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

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
  refine runTo_induction (P := fun st ↦ st.sel ⊆ F) (empty_subset _) ?_ _
  intro st hst
  obtain h | ⟨v, -, -, h⟩ := step_eq_or b τ F st <;> grind

lemma disjoint_run_rej : Disjoint (run b τ F G).rej F := by
  refine runTo_induction (P := fun st ↦ Disjoint st.rej F) (disjoint_empty_left _) ?_ _
  intro st hst
  obtain h | ⟨v, -, -, h⟩ := step_eq_or b τ F st <;> grind

lemma card_run_sel_le : #(run b τ F G).sel ≤ b := by
  refine runTo_induction (P := fun st ↦ #st.sel ≤ b) (Nat.zero_le _) ?_ _
  intro st hst
  obtain h | ⟨v, -, hb, h⟩ := step_eq_or b τ F st <;> grind [card_insert_le]

private lemma exists_mem_of_mem_runTo (k : ℕ) {v : γ}
    (hv : v ∈ (runTo b τ F G k).sel ∪ (runTo b τ F G k).rej) :
    ∃ e₀ e₁, (e₀, e₁) ∈ G ∧ v ∈ e₀ := by
  induction k with
  | zero => simp at hv
  | succ k ih =>
    rw [runTo_succ] at hv
    obtain h | ⟨u, hu, -, h⟩ := step_eq_or b τ F (runTo b τ F G k)
    · exact ih (h ▸ hv)
    · obtain ⟨⟨e₀, e₁⟩, he, hue⟩ := Multiset.countP_pos.1 hu
      grind [Multiset.mem_of_le (runTo_avail_le k) he]

private lemma exists_mem_of_mem_run_sel {v : γ} (hv : v ∈ (run b τ F G).sel) :
    ∃ e₀ e₁, (e₀, e₁) ∈ G ∧ v ∈ e₀ :=
  exists_mem_of_mem_runTo _ (mem_union_left _ hv)

lemma exists_mem_of_mem_run_rej {v : γ} (hv : v ∈ (run b τ F G).rej) :
    ∃ e₀ e₁, (e₀, e₁) ∈ G ∧ v ∈ e₀ :=
  exists_mem_of_mem_runTo _ (mem_union_right _ hv)

omit [DecidableEq κ] in
private lemma mem_linkAfter {st : RoundState γ κ} {v : γ} {e₀ : Finset γ} {e₁ : Finset κ} :
    (e₀, e₁) ∈ linkAfter F st v ↔
      (e₀, e₁) ∈ st.link ∨ v ∈ F ∧ ∃ A₀, (A₀, e₁) ∈ st.avail ∧ v ∈ A₀ ∧ e₀ = A₀.erase v := by
  by_cases hv : v ∈ F <;> simp [linkAfter, hv, and_assoc, eq_comm]

private lemma exists_of_mem_runTo_link (k : ℕ) {e₀ : Finset γ} {e₁ : Finset κ}
    (he : (e₀, e₁) ∈ (runTo b τ F G k).link) :
    ∃ A₀, (A₀, e₁) ∈ G ∧ ∃ v ∈ A₀, v ∈ F ∧ e₀ = A₀.erase v := by
  induction k with
  | zero => simp at he
  | succ k ih =>
    rw [runTo_succ] at he
    obtain h | ⟨u, -, -, h⟩ := step_eq_or b τ F (runTo b τ F G k)
    · exact ih (h ▸ he)
    · rw [h, mem_linkAfter] at he
      obtain he | ⟨hu, A₀, hA, huA, rfl⟩ := he
      · exact ih he
      · exact ⟨A₀, Multiset.mem_of_le (runTo_avail_le k) hA, u, huA, hu, rfl⟩

/-- Every edge of the link is an edge of `G` with a vertex of `F` removed from its active part. -/
lemma exists_of_mem_run_link {e₀ : Finset γ} {e₁ : Finset κ} (he : (e₀, e₁) ∈ (run b τ F G).link) :
    ∃ A₀, (A₀, e₁) ∈ G ∧ ∃ v ∈ A₀, v ∈ F ∧ e₀ = A₀.erase v :=
  exists_of_mem_runTo_link _ he

private lemma card_availAfter_lt {st : RoundState γ κ} {v : γ} (hv : 0 < vdeg st.avail v)
    (L : Multiset (Finset γ × Finset κ)) : (availAfter τ st v L).card < st.avail.card := by
  obtain ⟨⟨e₀, e₁⟩, he, hve⟩ := Multiset.countP_pos.1 hv
  refine Multiset.card_lt_card ((availAfter_le ..).lt_of_ne ?_)
  rintro h
  exact notMem_of_mem_availAfter (h ▸ he) hve

private lemma card_step_avail_lt {st : RoundState γ κ} (hb : #st.sel < b)
    (hv : ∃ v, 0 < vdeg st.avail v) : (step b τ F st).avail.card < st.avail.card := by
  rw [step_of_pos hb hv]
  exact card_availAfter_lt (vdeg_maxVertex_pos _) _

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
    · obtain ⟨hb, hv⟩ := h
      grind [card_step_avail_lt (τ := τ) (F := F) hb hv]
    · rw [step_of_not h]
      exact .inr h

/-- The round stops only after `b` selections or when no available edge has a vertex in its active
part. -/
lemma card_run_sel_eq_or (u : γ) : #(run b τ F G).sel = b ∨ vdeg (run b τ F G).avail u = 0 := by
  have hu : vdeg (run b τ F G).avail u ≤ (run b τ F G).avail.card := Multiset.countP_le_card _ _
  grind [run, card_run_sel_le, card_runTo_avail_add_le_or b τ F G G.card]

private lemma sel_subset_step_sel (st : RoundState γ κ) : st.sel ⊆ (step b τ F st).sel := by
  obtain h | ⟨v, -, -, h⟩ := step_eq_or b τ F st <;> grind

private lemma runTo_sel_subset {k m : ℕ} (h : k ≤ m) :
    (runTo b τ F G k).sel ⊆ (runTo b τ F G m).sel :=
  monotone_nat_of_le_succ (f := fun k ↦ (runTo b τ F G k).sel)
    (fun k ↦ runTo_succ b τ F G k ▸ sel_subset_step_sel _) h

private lemma step_eq_of_subset {st : RoundState γ κ} (hF : F' ⊆ F)
    (h : (step b τ F st).sel ⊆ F') : step b τ F' st = step b τ F st := by
  by_cases hst : #st.sel < b ∧ ∃ v, 0 < vdeg st.avail v
  · obtain ⟨hb, hv⟩ := hst
    rw [step_of_pos hb hv] at h ⊢
    rw [step_of_pos hb hv]
    grind [linkAfter]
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
lemma run_eq_of_subset (hF : F' ⊆ F) (h : (run b τ F G).sel ⊆ F') :
    run b τ F' G = run b τ F G :=
  runTo_eq_of_subset hF h le_rfl

end AsymmetricContainers
