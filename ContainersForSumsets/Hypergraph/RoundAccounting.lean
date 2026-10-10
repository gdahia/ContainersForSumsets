/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.Hypergraph.Round
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The accounting invariants of a round

Two invariants hold throughout a round on a hypergraph `G`. The link has at least as many edges
as the number of selected vertices times any vertex degree of the available hypergraph. Every
edge of `G` is still available, or went through a selected vertex and is counted by the link, or
went through a rejected vertex, or contains a pair that is heavy in the link.

## Main definitions

* `subpairs G`: the pairs other than `(∅, ∅)` contained in an edge of `G`.
* `heavyPairs τ G L`: the pairs of `subpairs G` that are heavy in `L`.

## Main results

* `card_sel_mul_vdeg_run_le`: at the end of the round, the number of selected vertices times a
  vertex degree of the available hypergraph is at most the number of edges of the link.
* `card_le_card_run_avail_add`: the number of edges of `G` is at most the number of available
  edges and of edges of the link at the end of the round, plus the maximum degree for each
  rejected vertex, plus the degrees in `G` of the pairs that are heavy in the link.
-/

public section

open Finset

namespace AsymmetricContainers

section Multiset

variable {α β : Type*} (s : Finset α) (M : Multiset β) (p : α → β → Prop)
  [∀ a e, Decidable (p a e)]

/-- Double counting of the incidences between a finite set and a multiset. -/
lemma sum_countP_eq_sum_map_card :
    ∑ a ∈ s, M.countP (p a) = (M.map fun e ↦ #{a ∈ s | p a e}).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons e M ih => simp [Multiset.countP_cons, sum_add_distrib, ih, add_comm]

variable {s M p} in
/-- The union bound: if every element of a multiset is incident to an element of `s`, then the
size of the multiset is at most the number of incidences. -/
lemma card_le_sum_countP (h : ∀ e ∈ M, ∃ a ∈ s, p a e) : M.card ≤ ∑ a ∈ s, M.countP (p a) := by
  rw [sum_countP_eq_sum_map_card]
  refine (Multiset.card_nsmul_le_sum (a := 1) ?_).trans' (by simp)
  simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact fun e he ↦ card_pos.2 ((h e he).imp fun a ha ↦ mem_filter.2 ha)

/-- A multiset splits into the elements satisfying `p`, those satisfying `q` but not `p`, and
those satisfying neither. -/
private lemma card_eq_countP_add_card_filter_add (M : Multiset β) (p q : β → Prop)
    [DecidablePred p] [DecidablePred q] :
    M.card = M.countP p + (M.filter fun e ↦ ¬p e ∧ q e).card +
      (M.filter fun e ↦ ¬p e ∧ ¬q e).card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons e M ih => by_cases hp : p e <;> by_cases hq : q e <;> simp [hp, hq, ih] <;> grind

end Multiset

variable {γ κ : Type*} [DecidableEq γ] {b : ℕ} {τ : ℕ → ℕ → ℝ} {F : Finset γ}
  {G L L' : Multiset (Finset γ × Finset κ)} {T : Finset γ × Finset κ} {st : RoundState γ κ}
  {Δ : ℝ}

private lemma le_linkAfter (F : Finset γ) (st : RoundState γ κ) (v : γ) :
    st.link ≤ linkAfter F st v := by
  unfold linkAfter
  split_ifs
  exacts [Multiset.le_add_right _ _, le_rfl]

private lemma card_linkAfter_of_mem {v : γ} (hv : v ∈ F) :
    (linkAfter F st v).card = st.link.card + vdeg st.avail v := by
  simp [linkAfter, hv, vdeg, Multiset.countP_eq_card_filter]

private lemma vdeg_le_vdeg (h : L ≤ L') (v : γ) : vdeg L v ≤ vdeg L' v :=
  Multiset.countP_le_of_le _ h

variable [DecidableEq κ]

/-- The pairs other than `(∅, ∅)` contained in an edge of `G`. -/
def subpairs (G : Multiset (Finset γ × Finset κ)) : Finset (Finset γ × Finset κ) :=
  (G.toFinset.biUnion fun e ↦ e.1.powerset ×ˢ e.2.powerset).erase (∅, ∅)

lemma mem_subpairs : T ∈ subpairs G ↔ T ≠ (∅, ∅) ∧ ∃ e ∈ G, T.1 ⊆ e.1 ∧ T.2 ⊆ e.2 := by
  simp [subpairs]

open Classical in
/-- The pairs of `subpairs G` that are heavy in `L` for the thresholds `τ`. -/
noncomputable def heavyPairs (τ : ℕ → ℕ → ℝ) (G L : Multiset (Finset γ × Finset κ)) :
    Finset (Finset γ × Finset κ) :=
  {T ∈ subpairs G | IsHeavy τ L T}

lemma mem_heavyPairs : T ∈ heavyPairs τ G L ↔ T ∈ subpairs G ∧ IsHeavy τ L T := by
  simp [heavyPairs]

private lemma deg_le_deg (h : L ≤ L') (T : Finset γ × Finset κ) : deg L T ≤ deg L' T :=
  Multiset.countP_le_of_le _ h

private lemma IsHeavy.mono (h : L ≤ L') (hT : IsHeavy τ L T) : IsHeavy τ L' T :=
  ⟨hT.1.trans_le (deg_le_deg h T), hT.2.trans (Nat.cast_le.2 (deg_le_deg h T))⟩

private lemma heavyPairs_subset (h : L ≤ L') : heavyPairs τ G L ⊆ heavyPairs τ G L' :=
  fun _ hT ↦ mem_heavyPairs.2 ⟨(mem_heavyPairs.1 hT).1, (mem_heavyPairs.1 hT).2.mono h⟩

private lemma mem_availAfter {v : γ} {e : Finset γ × Finset κ} :
    e ∈ availAfter τ st v L ↔ e ∈ st.avail ∧ v ∉ e.1 ∧
      ∀ T : Finset γ × Finset κ, T.1 ⊆ e.1 → T.2 ⊆ e.2 → T ≠ (∅, ∅) → ¬IsHeavy τ L T := by
  classical exact Multiset.mem_filter

private lemma availAfter_le (τ : ℕ → ℕ → ℝ) (st : RoundState γ κ) (v : γ)
    (L : Multiset (Finset γ × Finset κ)) : availAfter τ st v L ≤ st.avail := by
  classical exact Multiset.filter_le _ _

private lemma vdeg_availAfter_self (τ : ℕ → ℕ → ℝ) (st : RoundState γ κ) (v : γ)
    (L : Multiset (Finset γ × Finset κ)) : vdeg (availAfter τ st v L) v = 0 :=
  Multiset.countP_eq_zero.2 fun _ he ↦ (mem_availAfter.1 he).2.1

private lemma card_sel_mul_vdeg_availAfter_le
    (h : ∀ u, #st.sel * vdeg st.avail u ≤ st.link.card) {v : γ}
    (hv : ∀ u, vdeg st.avail u ≤ vdeg st.avail v) (u : γ) :
    #(if v ∈ F then insert v st.sel else st.sel) *
      vdeg (availAfter τ st v (linkAfter F st v)) u ≤ (linkAfter F st v).card := by
  have hu := vdeg_le_vdeg (availAfter_le τ st v (linkAfter F st v)) u
  split_ifs with hF
  · rw [card_linkAfter_of_mem hF]
    nlinarith [h u, card_insert_le v st.sel, hv u]
  · rw [linkAfter, ite_eq_right hF] at hu ⊢
    exact (Nat.mul_le_mul_left _ hu).trans (h u)

private lemma card_sel_mul_vdeg_step_le (h : ∀ u, #st.sel * vdeg st.avail u ≤ st.link.card)
    (u : γ) :
    #(step b τ F st).sel * vdeg (step b τ F st).avail u ≤ (step b τ F st).link.card := by
  by_cases hst : #st.sel < b ∧ ∃ v, 0 < vdeg st.avail v
  · rw [step_of_pos hst]
    exact card_sel_mul_vdeg_availAfter_le h (vdeg_le_vdeg_maxVertex hst.2) u
  · rw [step_of_not hst]
    exact h u

private lemma card_sel_mul_vdeg_runTo_le (k : ℕ) (u : γ) :
    #(runTo b τ F G k).sel * vdeg (runTo b τ F G k).avail u ≤ (runTo b τ F G k).link.card := by
  induction k generalizing u with
  | zero => simp
  | succ k ih => exact runTo_succ b τ F G k ▸ card_sel_mul_vdeg_step_le ih u

/-- Each selected vertex had maximum degree when it was selected, so the link has at least as
many edges as the number of selected vertices times any remaining vertex degree. -/
lemma card_sel_mul_vdeg_run_le (u : γ) :
    #(run b τ F G).sel * vdeg (run b τ F G).avail u ≤ (run b τ F G).link.card :=
  card_sel_mul_vdeg_runTo_le G.card u

/-- The invariant of a round on `G` with maximum degree `Δ`. The available edges are edges of
`G` and contain no nonempty pair that is heavy in the link, no available edge goes through a
rejected vertex, and every edge of `G` is accounted for. -/
private structure IsAccounted (τ : ℕ → ℕ → ℝ) (G : Multiset (Finset γ × Finset κ)) (Δ : ℝ)
    (st : RoundState γ κ) : Prop where
  avail_le : st.avail ≤ G
  not_isHeavy : ∀ e ∈ st.avail, ∀ T : Finset γ × Finset κ, T.1 ⊆ e.1 → T.2 ⊆ e.2 → T ≠ (∅, ∅) →
    ¬IsHeavy τ st.link T
  vdeg_eq_zero : ∀ w ∈ st.rej, vdeg st.avail w = 0
  card_le : (G.card : ℝ) ≤ st.avail.card + st.link.card + #st.rej * Δ +
    ∑ T ∈ heavyPairs τ G st.link, (deg G T : ℝ)

private lemma isAccounted_init (τ : ℕ → ℕ → ℝ) (G : Multiset (Finset γ × Finset κ)) (Δ : ℝ) :
    IsAccounted τ G Δ ⟨G, 0, ∅, ∅⟩ where
  avail_le := le_rfl
  not_isHeavy _ _ T _ _ _ hT := by simp [IsHeavy, deg] at hT
  vdeg_eq_zero := by simp
  card_le := by simpa using sum_nonneg fun T _ ↦ (deg G T).cast_nonneg

open Classical in
/-- The available edges not through `v` that contain a nonempty pair heavy in `L` contain a pair
that is heavy in `L` and not in the link. -/
private lemma card_filter_avail_le (h : IsAccounted τ G Δ st) (v : γ)
    (L : Multiset (Finset γ × Finset κ)) :
    (st.avail.filter fun e ↦ v ∉ e.1 ∧
      ¬∀ T : Finset γ × Finset κ, T.1 ⊆ e.1 → T.2 ⊆ e.2 → T ≠ (∅, ∅) → ¬IsHeavy τ L T).card ≤
      ∑ T ∈ heavyPairs τ G L \ heavyPairs τ G st.link, deg G T := by
  refine (card_le_sum_countP (p := fun (T : Finset γ × Finset κ) e ↦ T.1 ⊆ e.1 ∧ T.2 ⊆ e.2)
    fun e he ↦ ?_).trans (sum_le_sum fun T _ ↦
      Multiset.countP_le_of_le _ ((Multiset.filter_le _ _).trans h.avail_le))
  obtain ⟨he, -, hT⟩ := Multiset.mem_filter.1 he
  push Not at hT
  obtain ⟨T, hT₁, hT₂, hne, hT⟩ := hT
  exact ⟨T, mem_sdiff.2 ⟨mem_heavyPairs.2 ⟨mem_subpairs.2
    ⟨hne, e, Multiset.mem_of_le h.avail_le he, hT₁, hT₂⟩, hT⟩,
    fun hmem ↦ h.not_isHeavy e he T hT₁ hT₂ hne (mem_heavyPairs.1 hmem).2⟩, hT₁, hT₂⟩

/-- The available edges are the edges through `v`, the edges still available after processing
`v`, and edges containing a pair that became heavy. -/
private lemma card_avail_le (h : IsAccounted τ G Δ st) (v : γ)
    (L : Multiset (Finset γ × Finset κ)) :
    st.avail.card ≤ vdeg st.avail v + (availAfter τ st v L).card +
      ∑ T ∈ heavyPairs τ G L \ heavyPairs τ G st.link, deg G T := by
  classical
  rw [card_eq_countP_add_card_filter_add st.avail (fun e ↦ v ∈ e.1) fun e ↦
    ∀ T : Finset γ × Finset κ, T.1 ⊆ e.1 → T.2 ⊆ e.2 → T ≠ (∅, ∅) → ¬IsHeavy τ L T]
  exact add_le_add (le_of_eq (by congr)) (card_filter_avail_le h v L)

/-- The edges through the processed vertex `v` are counted by the link if `v` is selected and by
the maximum degree if `v` is rejected. -/
private lemma card_link_add_vdeg_le (hΔ : ∀ v, (vdeg G v : ℝ) ≤ Δ) (h : IsAccounted τ G Δ st)
    {v : γ} (hv : 0 < vdeg st.avail v) :
    (st.link.card : ℝ) + vdeg st.avail v + #st.rej * Δ ≤
      (linkAfter F st v).card + #(if v ∈ F then st.rej else insert v st.rej) * Δ := by
  split_ifs with hF
  · simp [card_linkAfter_of_mem hF]
  · rw [linkAfter, ite_eq_right hF, card_insert_of_notMem fun hmem ↦ hv.ne' (h.vdeg_eq_zero v hmem)]
    push_cast
    linarith [hΔ v, (Nat.cast_le (α := ℝ)).2 (vdeg_le_vdeg h.avail_le v)]

/-- Processing a vertex of positive degree preserves the invariant. -/
private lemma IsAccounted.after (hΔ : ∀ v, (vdeg G v : ℝ) ≤ Δ) (h : IsAccounted τ G Δ st)
    {v : γ} (hv : 0 < vdeg st.avail v) (S : Finset γ) :
    IsAccounted τ G Δ ⟨availAfter τ st v (linkAfter F st v), linkAfter F st v, S,
      if v ∈ F then st.rej else insert v st.rej⟩ where
  avail_le := (availAfter_le ..).trans h.avail_le
  not_isHeavy e he := (mem_availAfter.1 he).2.2
  vdeg_eq_zero w hw := by
    obtain rfl | hw : w = v ∨ w ∈ st.rej := by grind
    · exact vdeg_availAfter_self ..
    · exact Nat.le_zero.1 ((vdeg_le_vdeg (availAfter_le ..) w).trans_eq (h.vdeg_eq_zero w hw))
  card_le := by
    have hle := (Nat.cast_le (α := ℝ)).2 (card_avail_le h v (linkAfter F st v))
    push_cast at hle
    dsimp only
    linarith [h.card_le, card_link_add_vdeg_le (F := F) hΔ h hv, sum_sdiff (f := fun T ↦
      (deg G T : ℝ)) (heavyPairs_subset (τ := τ) (G := G) (le_linkAfter F st v))]

private lemma IsAccounted.step (hΔ : ∀ v, (vdeg G v : ℝ) ≤ Δ) (h : IsAccounted τ G Δ st) :
    IsAccounted τ G Δ (step b τ F st) := by
  by_cases hst : #st.sel < b ∧ ∃ v, 0 < vdeg st.avail v
  · rw [step_of_pos hst]
    exact h.after hΔ (hst.2.choose_spec.trans_le (vdeg_le_vdeg_maxVertex ..)) _
  · rwa [step_of_not hst]

private lemma isAccounted_runTo (hΔ : ∀ v, (vdeg G v : ℝ) ≤ Δ) (k : ℕ) :
    IsAccounted τ G Δ (runTo b τ F G k) := by
  induction k with
  | zero => exact isAccounted_init τ G Δ
  | succ k ih => exact runTo_succ b τ F G k ▸ ih.step hΔ

/-- The edge accounting of a round. Every edge of `G` is available at the end of the round, or
is counted by the link, or went through a rejected vertex, or contains a pair that is heavy in
the link. -/
lemma card_le_card_run_avail_add (hΔ : ∀ v, (vdeg G v : ℝ) ≤ Δ) :
    (G.card : ℝ) ≤ (run b τ F G).avail.card + (run b τ F G).link.card +
      #(run b τ F G).rej * Δ + ∑ T ∈ heavyPairs τ G (run b τ F G).link, (deg G T : ℝ) :=
  (isAccounted_runTo hΔ G.card).card_le

end AsymmetricContainers
