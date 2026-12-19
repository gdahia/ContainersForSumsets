/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.Hypergraph.Levels
public import ContainersForSumsets.Hypergraph.Round
public import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The container algorithm

The algorithm takes a hypergraph `H` on `V₀ ∪ V₁`, whose edges are pairs
`(e₀, e₁) : Finset α × Finset β`, and selection sets `F₀` and `F₁`. It runs rounds numbered by the
natural numbers `s`. Round `s` is a round on the hypergraph `level s`, starting with `level 0 = H`,
and `level (s + 1)` is its link. For `s < r₁` the active parts are the parts in `V₁` and the
selection set is `F₁`; afterwards they are the parts in `V₀` and the selection set is `F₀`. The
algorithm stops at the first round whose link has fewer than `edgeBound (s + 1)` edges. The
fingerprint `(S₀, S₁)` collects the vertices selected up to that round, and the container `(A, B)`
is built from the vertices rejected in it.

For an independent pair `(I, J)` the selection sets are `V₀ \ I` and `J`.

## Main definitions

* `AsymmetricContainers.IsIndep`: independence of a pair in a hypergraph.
* `AsymmetricContainers.Params.Valid`: the hypotheses of the asymmetric container lemma.
* `AsymmetricContainers.level`: the hypergraph before a round.
* `AsymmetricContainers.stopRound`: the round at which the algorithm stops.
* `AsymmetricContainers.fingerprint₀` and `AsymmetricContainers.fingerprint₁`: the fingerprint.
* `AsymmetricContainers.container₀` and `AsymmetricContainers.container₁`: the container.
-/

@[expose] public section

open Finset

namespace AsymmetricContainers

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The pair `(I, J)` is independent in `H`: no edge `(e₀, e₁)` of `H` has `e₀` disjoint from `I`
and `e₁ ⊆ J`. -/
def IsIndep (H : Multiset (Finset α × Finset β)) (I : Finset α) (J : Finset β) : Prop :=
  ∀ e₀ e₁, (e₀, e₁) ∈ H → ¬(Disjoint e₀ I ∧ e₁ ⊆ J)

/-- The hypotheses of the asymmetric container lemma on a hypergraph `H` with vertex sets `V₀` and
`V₁` and parameters `P`. -/
structure Params.Valid (P : Params) (H : Multiset (Finset α × Finset β)) (V₀ : Finset α)
    (V₁ : Finset β) : Prop where
  card_eq : H.card = P.e
  e_pos : 0 < P.e
  card_V₁ : #V₁ = P.v₁
  subset : ∀ e₀ e₁, (e₀, e₁) ∈ H → e₀ ⊆ V₀ ∧ e₁ ⊆ V₁
  card_edge : ∀ e₀ e₁, (e₀, e₁) ∈ H → #e₀ ≤ P.r₀ ∧ #e₁ = P.r₁
  R_pos : 0 < P.R
  q_pos : 0 < P.q
  b_pos : 0 < P.b
  b_le_m : P.b ≤ P.m
  b_le_v₁ : P.b ≤ P.v₁
  deg_le : ∀ T₀ T₁, (T₀, T₁) ≠ (∅, ∅) → deg H (T₀, T₁) ≤ P.initDegBound #T₀ #T₁

/-- The hypergraph before round `s`. -/
noncomputable def level (P : Params) (H : Multiset (Finset α × Finset β)) (F₀ : Finset α)
    (F₁ : Finset β) : ℕ → Multiset (Finset α × Finset β)
  | 0 => H
  | s + 1 =>
    if s < P.r₁ then
      ((run P.b (fun i j ↦ P.degBound (s + 1) j i / 2) F₁
        ((level P H F₀ F₁ s).map Prod.swap)).link).map Prod.swap
    else (run P.b (fun i j ↦ P.degBound (s + 1) i j / 2) F₀ (level P H F₀ F₁ s)).link

/-- Round `s` when it removes vertices of `V₁`, that is, for `s < r₁`. -/
noncomputable def round₁ (P : Params) (H : Multiset (Finset α × Finset β)) (F₀ : Finset α)
    (F₁ : Finset β) (s : ℕ) : RoundState β α :=
  run P.b (fun i j ↦ P.degBound (s + 1) j i / 2) F₁ ((level P H F₀ F₁ s).map Prod.swap)

/-- Round `s` when it removes vertices of `V₀`, that is, for `r₁ ≤ s`. -/
noncomputable def round₀ (P : Params) (H : Multiset (Finset α × Finset β)) (F₀ : Finset α)
    (F₁ : Finset β) (s : ℕ) : RoundState α β :=
  run P.b (fun i j ↦ P.degBound (s + 1) i j / 2) F₀ (level P H F₀ F₁ s)

/-- The link of round `s` has fewer than `edgeBound (s + 1)` edges. -/
def Stops (P : Params) (H : Multiset (Finset α × Finset β)) (F₀ : Finset α) (F₁ : Finset β)
    (s : ℕ) : Prop :=
  (level P H F₀ F₁ (s + 1)).card < P.edgeBound (s + 1)

/-- The first round whose link has too few edges, or `0` if there is none. -/
noncomputable def stopRound (P : Params) (H : Multiset (Finset α × Finset β)) (F₀ : Finset α)
    (F₁ : Finset β) : ℕ :=
  sInf {s | Stops P H F₀ F₁ s}

/-- The first set of the fingerprint: the vertices of `V₀` selected up to the round at which the
algorithm stops. -/
noncomputable def fingerprint₀ (P : Params) (H : Multiset (Finset α × Finset β)) (F₀ : Finset α)
    (F₁ : Finset β) : Finset α :=
  (Ico P.r₁ (stopRound P H F₀ F₁ + 1)).biUnion fun s ↦ (round₀ P H F₀ F₁ s).sel

/-- The second set of the fingerprint: the vertices of `V₁` selected up to the round at which the
algorithm stops. -/
noncomputable def fingerprint₁ (P : Params) (H : Multiset (Finset α × Finset β)) (F₀ : Finset α)
    (F₁ : Finset β) : Finset β :=
  (range (min (stopRound P H F₀ F₁ + 1) P.r₁)).biUnion fun s ↦ (round₁ P H F₀ F₁ s).sel

/-- The first set of the container: `∅` if the algorithm stops at a round removing vertices of `V₁`,
and the rejected vertices otherwise. -/
noncomputable def container₀ (P : Params) (H : Multiset (Finset α × Finset β)) (F₀ : Finset α)
    (F₁ : Finset β) : Finset α :=
  if stopRound P H F₀ F₁ < P.r₁ then ∅ else (round₀ P H F₀ F₁ (stopRound P H F₀ F₁)).rej

/-- The second set of the container: `V₁` without the rejected vertices if the algorithm stops at a
round removing vertices of `V₁`, and `V₁` otherwise. -/
noncomputable def container₁ (P : Params) (H : Multiset (Finset α × Finset β)) (V₁ : Finset β)
    (F₀ : Finset α) (F₁ : Finset β) : Finset β :=
  if stopRound P H F₀ F₁ < P.r₁ then V₁ \ (round₁ P H F₀ F₁ (stopRound P H F₀ F₁)).rej else V₁

variable {P : Params} {H : Multiset (Finset α × Finset β)} {F₀ : Finset α} {F₁ : Finset β}
  {s : ℕ}

lemma level_succ_of_lt (hs : s < P.r₁) :
    level P H F₀ F₁ (s + 1) = (round₁ P H F₀ F₁ s).link.map Prod.swap := by
  rw [level, ite_eq_left hs, round₁]

lemma level_succ_of_le (hs : P.r₁ ≤ s) : level P H F₀ F₁ (s + 1) = (round₀ P H F₀ F₁ s).link := by
  rw [level, ite_eq_right hs.not_gt, round₀]

lemma stops_stopRound (h : ∃ s, Stops P H F₀ F₁ s) : Stops P H F₀ F₁ (stopRound P H F₀ F₁) :=
  Nat.sInf_mem (s := {s | Stops P H F₀ F₁ s}) h

lemma stopRound_le (h : Stops P H F₀ F₁ s) : stopRound P H F₀ F₁ ≤ s :=
  Nat.sInf_le h

lemma not_stops_of_lt_stopRound (h : s < stopRound P H F₀ F₁) : ¬Stops P H F₀ F₁ s :=
  Nat.notMem_of_lt_sInf h

lemma container₀_of_lt (hs : stopRound P H F₀ F₁ < P.r₁) : container₀ P H F₀ F₁ = ∅ :=
  ite_eq_left hs

lemma container₁_of_lt {V₁ : Finset β} (hs : stopRound P H F₀ F₁ < P.r₁) :
    container₁ P H V₁ F₀ F₁ = V₁ \ (round₁ P H F₀ F₁ (stopRound P H F₀ F₁)).rej :=
  ite_eq_left hs

lemma container₀_of_le (hs : P.r₁ ≤ stopRound P H F₀ F₁) :
    container₀ P H F₀ F₁ = (round₀ P H F₀ F₁ (stopRound P H F₀ F₁)).rej :=
  ite_eq_right hs.not_gt

lemma container₁_of_le {V₁ : Finset β} (hs : P.r₁ ≤ stopRound P H F₀ F₁) :
    container₁ P H V₁ F₀ F₁ = V₁ :=
  ite_eq_right hs.not_gt

end AsymmetricContainers
