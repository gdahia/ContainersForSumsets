/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.Hypergraph.Levels
public import ContainersForSumsets.Hypergraph.Round
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The container algorithm

The algorithm takes a hypergraph `H` on `V₀ ∪ V₁`, whose edges are pairs
`e : Finset α × Finset β`, and a pair `F = (F₀, F₁)` of selection sets. It runs rounds `s = 0, 1,
…`. Round `s` is a round on the hypergraph `level s`, starting with `level 0 = H`, and
`level (s + 1)` is its link. For `s < r₁` the active parts are the parts in `V₁` and the
selection set is `F₁`; afterwards they are the parts in `V₀` and the selection set is `F₀`. The
algorithm stops at the first round whose link has fewer than `edgeBound (s + 1)` edges. The
fingerprint collects the vertices selected up to that round, and the container is built from the
vertices rejected in it.

For an independent pair `(I, J)` the selection sets are `F₀ = V₀ \ I` and `F₁ = J`.
-/

@[expose] public section

open Finset

namespace AsymmetricContainers

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The pair `(I, J)` is independent in `H`: no edge `e` has `e.1` disjoint from `I` and
`e.2 ⊆ J`. -/
def IsIndep (H : Multiset (Finset α × Finset β)) (I : Finset α) (J : Finset β) : Prop :=
  ∀ e ∈ H, ¬(Disjoint e.1 I ∧ e.2 ⊆ J)

/-- The hypotheses of the asymmetric container lemma on a hypergraph `H` with vertex sets `V₀`
and `V₁` and parameters `P`. -/
structure Params.Valid (P : Params) (H : Multiset (Finset α × Finset β)) (V₀ : Finset α)
    (V₁ : Finset β) : Prop where
  card_eq : H.card = P.e
  e_pos : 0 < P.e
  card_V₁ : #V₁ = P.v₁
  subset : ∀ e ∈ H, e.1 ⊆ V₀ ∧ e.2 ⊆ V₁
  card_edge : ∀ e ∈ H, #e.1 ≤ P.r₀ ∧ #e.2 = P.r₁
  R_pos : 0 < P.R
  q_pos : 0 < P.q
  b_pos : 0 < P.b
  b_le_m : P.b ≤ P.m
  b_le_v₁ : P.b ≤ P.v₁
  deg_le : ∀ T : Finset α × Finset β, T ≠ (∅, ∅) → (deg H T : ℝ) ≤ P.weight #T.1 #T.2

/-- The hypergraph before round `s`. -/
noncomputable def level (P : Params) (H : Multiset (Finset α × Finset β))
    (F : Finset α × Finset β) : ℕ → Multiset (Finset α × Finset β)
  | 0 => H
  | s + 1 =>
    if s < P.r₁ then
      ((run P.b (fun i j ↦ P.bound (s + 1) j i / 2) F.2
        ((level P H F s).map Prod.swap)).link).map Prod.swap
    else (run P.b (fun i j ↦ P.bound (s + 1) i j / 2) F.1 (level P H F s)).link

/-- Round `s` when it removes vertices of `V₁`, that is, for `s < r₁`. -/
noncomputable def round₁ (P : Params) (H : Multiset (Finset α × Finset β))
    (F : Finset α × Finset β) (s : ℕ) : RoundState β α :=
  run P.b (fun i j ↦ P.bound (s + 1) j i / 2) F.2 ((level P H F s).map Prod.swap)

/-- Round `s` when it removes vertices of `V₀`, that is, for `r₁ ≤ s`. -/
noncomputable def round₀ (P : Params) (H : Multiset (Finset α × Finset β))
    (F : Finset α × Finset β) (s : ℕ) : RoundState α β :=
  run P.b (fun i j ↦ P.bound (s + 1) i j / 2) F.1 (level P H F s)

lemma level_succ_of_lt {P : Params} {H : Multiset (Finset α × Finset β)}
    {F : Finset α × Finset β} {s : ℕ} (hs : s < P.r₁) :
    level P H F (s + 1) = (round₁ P H F s).link.map Prod.swap := by
  rw [level, ite_eq_left hs, round₁]

lemma level_succ_of_le {P : Params} {H : Multiset (Finset α × Finset β)}
    {F : Finset α × Finset β} {s : ℕ} (hs : P.r₁ ≤ s) :
    level P H F (s + 1) = (round₀ P H F s).link := by
  rw [level, ite_eq_right hs.not_gt, round₀]

/-- The link of round `s` has fewer than `edgeBound (s + 1)` edges. -/
def Stops (P : Params) (H : Multiset (Finset α × Finset β)) (F : Finset α × Finset β) (s : ℕ) :
    Prop :=
  ((level P H F (s + 1)).card : ℝ) < P.edgeBound (s + 1)

open Classical in
/-- The first round whose link has too few edges, or `0` if there is none. -/
noncomputable def stopIdx (P : Params) (H : Multiset (Finset α × Finset β))
    (F : Finset α × Finset β) : ℕ :=
  if h : ∃ s, Stops P H F s then Nat.find h else 0

/-- The vertices selected up to the round at which the algorithm stops. -/
noncomputable def fingerprint (P : Params) (H : Multiset (Finset α × Finset β))
    (F : Finset α × Finset β) : Finset α × Finset β :=
  ((Ico P.r₁ (stopIdx P H F + 1)).biUnion fun s ↦ (round₀ P H F s).sel,
    (range (min (stopIdx P H F + 1) P.r₁)).biUnion fun s ↦ (round₁ P H F s).sel)

/-- The container: if the algorithm stops at a round removing vertices of `V₁`, the pair of `∅`
and `V₁` without the rejected vertices; otherwise the pair of the rejected vertices and `V₁`. -/
noncomputable def container (P : Params) (H : Multiset (Finset α × Finset β)) (V₁ : Finset β)
    (F : Finset α × Finset β) : Finset α × Finset β :=
  if stopIdx P H F < P.r₁ then (∅, V₁ \ (round₁ P H F (stopIdx P H F)).rej)
  else ((round₀ P H F (stopIdx P H F)).rej, V₁)

end AsymmetricContainers
