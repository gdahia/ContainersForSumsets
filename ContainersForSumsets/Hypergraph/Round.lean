/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# One round of the container algorithm

A hypergraph is a multiset of edges `e : Finset γ × Finset κ`. The first component of an edge is
its *active* part and the second its *passive* part. A round of the algorithm of Morris, Samotij
and Saxton repeatedly takes a vertex `v` of maximum degree among the active parts of the available
edges. If `v ∈ F`, the vertex is *selected* and the available edges through `v`, with `v` removed,
are added to the *link*. Otherwise `v` is *rejected*. In both cases the edges through `v` leave the
available hypergraph, together with the edges containing a pair that became heavy in the link. The
round stops after `b` selections or when no available edge has a vertex in its active part.

## Main definitions

* `AsymmetricContainers.deg`: the number of edges containing a pair.
* `AsymmetricContainers.vdeg`: the number of edges whose active part contains a vertex.
* `AsymmetricContainers.IsHeavy`: the pair `(T₀, T₁)` has positive degree at least `τ #T₀ #T₁`.
* `AsymmetricContainers.RoundState`, `AsymmetricContainers.step` and `AsymmetricContainers.run`:
  the state, one step and the result of a round.
-/

@[expose] public section

open Finset

namespace AsymmetricContainers

variable {γ κ : Type*} [DecidableEq γ]

/-- The number of edges of `G`, with multiplicity, whose active part contains `v`. -/
def vdeg (G : Multiset (Finset γ × Finset κ)) (v : γ) : ℕ :=
  G.countP fun (e₀, _) ↦ v ∈ e₀

lemma exists_forall_vdeg_le {G : Multiset (Finset γ × Finset κ)} (h : ∃ v, 0 < vdeg G v) :
    ∃ v, ∀ u, vdeg G u ≤ vdeg G v := by
  classical
  obtain ⟨v₀, hv₀⟩ := h
  obtain ⟨e, he, hve⟩ := Multiset.countP_pos.1 hv₀
  obtain ⟨v, -, hv⟩ := (G.toFinset.biUnion fun (e₀, _) ↦ e₀).exists_max_image (vdeg G)
    ⟨v₀, mem_biUnion.2 ⟨e, Multiset.mem_toFinset.2 he, hve⟩⟩
  use v
  intro u
  by_cases hu : u ∈ G.toFinset.biUnion fun (e₀, _) ↦ e₀
  · exact hv u hu
  · simp only [mem_biUnion, Multiset.mem_toFinset, not_exists, not_and] at hu
    simp [vdeg, Multiset.countP_eq_zero.2 hu]

/-- A vertex of maximum degree in the active parts of the edges of `G`. -/
noncomputable def maxVertex (G : Multiset (Finset γ × Finset κ)) (h : ∃ v, 0 < vdeg G v) : γ :=
  (exists_forall_vdeg_le h).choose

lemma vdeg_le_vdeg_maxVertex {G : Multiset (Finset γ × Finset κ)} (h : ∃ v, 0 < vdeg G v)
    (u : γ) : vdeg G u ≤ vdeg G (maxVertex G h) :=
  (exists_forall_vdeg_le h).choose_spec u

variable [DecidableEq κ]

/-- The number of edges `(e₀, e₁)` of `G`, with multiplicity, containing the pair `(T₀, T₁)`, that
is, with `T₀ ⊆ e₀` and `T₁ ⊆ e₁`. -/
def deg (G : Multiset (Finset γ × Finset κ)) : Finset γ × Finset κ → ℕ
  | (T₀, T₁) => G.countP fun (e₀, e₁) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ e₁

/-- The pair `(T₀, T₁)` is heavy in `L` for the thresholds `τ`: its degree in `L` is positive and at
least `τ #T₀ #T₁`. -/
def IsHeavy (τ : ℕ → ℕ → ℝ) (L : Multiset (Finset γ × Finset κ)) :
    Finset γ × Finset κ → Prop
  | (T₀, T₁) => 0 < deg L (T₀, T₁) ∧ τ #T₀ #T₁ ≤ deg L (T₀, T₁)

/-- The state of a round: the available edges, the link, and the selected and rejected
vertices. -/
structure RoundState (γ κ : Type*) where
  /-- The edges still available. -/
  avail : Multiset (Finset γ × Finset κ)
  /-- The link: available edges through a selected vertex, with that vertex removed. -/
  link : Multiset (Finset γ × Finset κ)
  /-- The selected vertices. -/
  sel : Finset γ
  /-- The rejected vertices. -/
  rej : Finset γ

/-- The link after processing the vertex `v`. If `v ∈ F`, the available edges through `v` are added
with `v` removed. -/
def linkAfter (F : Finset γ) (st : RoundState γ κ) (v : γ) : Multiset (Finset γ × Finset κ) :=
  if v ∈ F then
    st.link + (st.avail.filter fun (e₀, _) ↦ v ∈ e₀).map fun (e₀, e₁) ↦ (e₀.erase v, e₁)
  else st.link

open Classical in
/-- The available edges after processing the vertex `v`: those that do not contain `v` in their
active part and contain no nonempty pair that is heavy in the new link `L`. -/
noncomputable def availAfter (τ : ℕ → ℕ → ℝ) (st : RoundState γ κ) (v : γ)
    (L : Multiset (Finset γ × Finset κ)) : Multiset (Finset γ × Finset κ) :=
  st.avail.filter fun (e₀, e₁) ↦ v ∉ e₀ ∧
    ∀ T₀ T₁, T₀ ⊆ e₀ → T₁ ⊆ e₁ → (T₀, T₁) ≠ (∅, ∅) → ¬IsHeavy τ L (T₀, T₁)

/-- One step of a round with at most `b` selections, thresholds `τ` and selection set `F`. -/
noncomputable def step (b : ℕ) (τ : ℕ → ℕ → ℝ) (F : Finset γ) (st : RoundState γ κ) :
    RoundState γ κ :=
  open Classical in
  if #st.sel < b then
    if h : ∃ v, 0 < vdeg st.avail v then
      { avail := availAfter τ st (maxVertex st.avail h) (linkAfter F st (maxVertex st.avail h))
        link := linkAfter F st (maxVertex st.avail h)
        sel := if maxVertex st.avail h ∈ F then insert (maxVertex st.avail h) st.sel
          else st.sel
        rej := if maxVertex st.avail h ∈ F then st.rej
          else insert (maxVertex st.avail h) st.rej }
    else st
  else st

lemma step_of_not {b : ℕ} {τ : ℕ → ℕ → ℝ} {F : Finset γ} {st : RoundState γ κ}
    (h : ¬(#st.sel < b ∧ ∃ v, 0 < vdeg st.avail v)) : step b τ F st = st := by
  grind [step]

lemma step_of_pos {b : ℕ} {τ : ℕ → ℕ → ℝ} {F : Finset γ} {st : RoundState γ κ}
    (hb : #st.sel < b) (h : ∃ v, 0 < vdeg st.avail v) :
    step b τ F st =
      { avail := availAfter τ st (maxVertex st.avail h) (linkAfter F st (maxVertex st.avail h))
        link := linkAfter F st (maxVertex st.avail h)
        sel := if maxVertex st.avail h ∈ F then insert (maxVertex st.avail h) st.sel
          else st.sel
        rej := if maxVertex st.avail h ∈ F then st.rej
          else insert (maxVertex st.avail h) st.rej } :=
  (ite_eq_left hb).trans (dite_eq_left h)

/-- The state after `k` steps of the round on `G`. -/
noncomputable def runTo (b : ℕ) (τ : ℕ → ℕ → ℝ) (F : Finset γ)
    (G : Multiset (Finset γ × Finset κ)) (k : ℕ) : RoundState γ κ :=
  (step b τ F)^[k] ⟨G, 0, ∅, ∅⟩

/-- The final state of the round on `G`. The number of steps is the number of edges of `G`,
after which no step changes the state. -/
noncomputable def run (b : ℕ) (τ : ℕ → ℕ → ℝ) (F : Finset γ)
    (G : Multiset (Finset γ × Finset κ)) : RoundState γ κ :=
  runTo b τ F G G.card

@[simp]
lemma runTo_zero (b : ℕ) (τ : ℕ → ℕ → ℝ) (F : Finset γ) (G : Multiset (Finset γ × Finset κ)) :
    runTo b τ F G 0 = ⟨G, 0, ∅, ∅⟩ :=
  rfl

lemma runTo_succ (b : ℕ) (τ : ℕ → ℕ → ℝ) (F : Finset γ) (G : Multiset (Finset γ × Finset κ))
    (k : ℕ) : runTo b τ F G (k + 1) = step b τ F (runTo b τ F G k) :=
  Function.iterate_succ_apply' _ _ _

end AsymmetricContainers
