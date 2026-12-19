/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.Hypergraph.Construction
import ContainersForSumsets.Hypergraph.LevelBounds
import ContainersForSumsets.Hypergraph.LevelInvariant
import ContainersForSumsets.Hypergraph.RoundBasic
import ContainersForSumsets.Hypergraph.RoundCount
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Analysis of the container algorithm

Let `(I, J)` be an independent pair with `#I ≤ m`, and run the algorithm with the selection sets
`V₀ \ I` and `J`. The hypergraph before each round has bounded edges and degrees and `(I, J)` is
independent in it. Hence the algorithm stops at some round `s < r₀ + r₁`. At that round it rejects
at least `delta₁ r₀ r₁ R * #V₁` vertices of `V₁` if `s < r₁`, and at least `delta₀ r₀ r₁ R * q`
vertices of `V₀` otherwise.

## Main statements

* `AsymmetricContainers.exists_stops`: the algorithm stops.
* `AsymmetricContainers.delta₁_mul_le_card_rej` and `AsymmetricContainers.delta₀_mul_le_card_rej`:
  the number of vertices rejected in the last round.
-/

public section

open Finset

namespace AsymmetricContainers

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {P : Params}
  {H : Multiset (Finset α × Finset β)} {V₀ : Finset α} {V₁ : Finset β} {I : Finset α}
  {J : Finset β}

lemma round₁_rej_subset (hP : P.Valid H V₀ V₁) (F₀ : Finset α) (F₁ : Finset β) (s : ℕ) :
    (round₁ P H F₀ F₁ s).rej ⊆ V₁ := by
  intro v hv
  obtain ⟨e₁, e₀, he, hve⟩ := exists_mem_of_mem_run_rej hv
  obtain ⟨-, he₁, -⟩ := subset_and_card_of_mem_level hP (mk_mem_map_swap.1 he)
  exact he₁ hve

lemma round₀_rej_subset (hP : P.Valid H V₀ V₁) (F₀ : Finset α) (F₁ : Finset β) (s : ℕ) :
    (round₀ P H F₀ F₁ s).rej ⊆ V₀ := by
  intro v hv
  obtain ⟨e₀, e₁, he, hve⟩ := exists_mem_of_mem_run_rej hv
  obtain ⟨he₀, -⟩ := subset_and_card_of_mem_level hP he
  exact he₀ hve

/-- The edge count of a round `s < r₁`, which removes vertices of `V₁`. -/
private lemma card_level_le_of_lt (hP : P.Valid H V₀ V₁) (F₀ : Finset α) (F₁ : Finset β) {s : ℕ}
    (hs : s < P.r₁) :
    (level P H F₀ F₁ s).card ≤ (level P H F₀ F₁ (s + 1)).card * (P.side s / P.b) *
      2 ^ (P.r₀ + P.r₁ - s) + #(round₁ P H F₀ F₁ s).rej * P.degBound s 0 1 := by
  rw [level_succ_of_lt hs, Multiset.card_map,
    ← Multiset.card_map Prod.swap (level P H F₀ F₁ s),
    (by grind : P.r₀ + P.r₁ - s = P.r₁ - s - 1 + P.r₀ + 1)]
  refine card_le_card_run_link_add (U := V₁) hP.b_pos (hP.b_le_side s) ?_ ?_ ?_ ?_ ?_
  · intro e₁ e₀ he
    grind [subset_and_card_of_mem_level hP (mk_mem_map_swap.1 he)]
  · intro T₁ T₀ hT
    grw [deg_map_swap, deg_level_le hP s (by grind), hP.degBound_le_side_div_mul]
  · rw [P.side_of_lt hs, hP.card_V₁]
  · intro e₁ e₀ he
    obtain ⟨-, he₁, -, hcard⟩ := subset_and_card_of_mem_level hP (mk_mem_map_swap.1 he)
    obtain ⟨u, hu⟩ := card_pos.1 (by grind : 0 < #e₁)
    exact ⟨u, he₁ hu, hu⟩
  · intro v
    rw [vdeg_map_swap]
    simpa using deg_level_le hP s (F₀ := F₀) (F₁ := F₁) (T₀ := ∅) (T₁ := {v}) (by simp)

/-- The edge count of a round `s` with `r₁ ≤ s`, which removes vertices of `V₀`. -/
private lemma card_level_le_of_le (hP : P.Valid H V₀ V₁) (hI : #I ≤ P.m) (hind : IsIndep H I J)
    {s : ℕ} (hs : P.r₁ ≤ s) (hs' : s < P.r₀ + P.r₁) :
    (level P H (V₀ \ I) J s).card ≤
      (level P H (V₀ \ I) J (s + 1)).card * (P.side s / P.b) * 2 ^ (P.r₀ + P.r₁ - s) +
        #(round₀ P H (V₀ \ I) J s).rej * P.degBound s 1 0 := by
  rw [level_succ_of_le hs, (by grind : P.r₀ + P.r₁ - s = P.r₀ + P.r₁ - s - 1 + 0 + 1)]
  refine card_le_card_run_link_add (ia := P.r₀ + P.r₁ - s - 1) (ip := 0) (U := I) hP.b_pos
    (hP.b_le_side s) ?_ (fun _ _ hT ↦ (deg_level_le hP s hT).trans
      (hP.degBound_le_side_div_mul s _ _)) ?_ ?_ ?_
  · intro e₀ e₁ he
    grind [subset_and_card_of_mem_level hP he]
  · grw [P.side_of_le hs, hI]
  · intro e₀ e₁ he
    obtain ⟨u, hu, huI⟩ := not_disjoint_iff.1 fun h ↦
      isIndep_level hind s e₀ e₁ he ⟨h, by simp [snd_eq_empty_of_mem_level hP hs he]⟩
    exact ⟨u, huI, hu⟩
  · intro v
    rw [vdeg_eq_deg]
    simpa using deg_level_le hP s (F₀ := V₀ \ I) (F₁ := J) (T₀ := {v}) (T₁ := ∅) (by simp)

private lemma edgeBound_le_card_level (hP : P.Valid H V₀ V₁) {F₀ : Finset α} {F₁ : Finset β}
    {s : ℕ} (h : ∀ t < s, ¬Stops P H F₀ F₁ t) : P.edgeBound s ≤ (level P H F₀ F₁ s).card := by
  cases s with
  | zero => simp [hP.card_eq]
  | succ s => exact not_lt.1 (h s (Nat.lt_succ_self s))

/-- The algorithm stops before round `r₀ + r₁`. -/
lemma exists_stops (hP : P.Valid H V₀ V₁) (hind : IsIndep H I J) :
    ∃ s < P.r₀ + P.r₁, Stops P H (V₀ \ I) J s := by
  by_contra! h
  obtain ⟨⟨e₀, e₁⟩, he⟩ := Multiset.card_pos_iff_exists_mem.1
    (Nat.cast_pos.1 ((hP.edgeBound_pos _).trans_le (edgeBound_le_card_level hP h)))
  exact isIndep_level hind _ e₀ e₁ he
    ⟨by grind [card_eq_zero, disjoint_left, subset_and_card_of_mem_level hP he],
      by simp [snd_eq_empty_of_mem_level hP (Nat.le_add_left _ _) he]⟩

lemma stopRound_lt (hP : P.Valid H V₀ V₁) (hind : IsIndep H I J) :
    stopRound P H (V₀ \ I) J < P.r₀ + P.r₁ := by
  obtain ⟨s, hs, hstop⟩ := exists_stops hP hind
  exact (stopRound_le hstop).trans_lt hs

private lemma edgeBound_le_card_level_stopRound (hP : P.Valid H V₀ V₁) (F₀ : Finset α)
    (F₁ : Finset β) :
    P.edgeBound (stopRound P H F₀ F₁) ≤ (level P H F₀ F₁ (stopRound P H F₀ F₁)).card :=
  edgeBound_le_card_level hP fun _ ↦ not_stops_of_lt_stopRound

private lemma stops_stopRound_of_isIndep (hP : P.Valid H V₀ V₁) (hind : IsIndep H I J) :
    Stops P H (V₀ \ I) J (stopRound P H (V₀ \ I) J) :=
  stops_stopRound ((exists_stops hP hind).imp fun _ ⟨_, h⟩ ↦ h)

/-- If the algorithm stops at a round removing vertices of `V₁`, that round rejects at least
`delta₁ r₀ r₁ R * v₁` vertices. -/
lemma delta₁_mul_le_card_rej (hP : P.Valid H V₀ V₁) (hind : IsIndep H I J)
    (hs : stopRound P H (V₀ \ I) J < P.r₁) :
    delta₁ P.r₀ P.r₁ P.R * P.v₁ ≤ #(round₁ P H (V₀ \ I) J (stopRound P H (V₀ \ I) J)).rej :=
  P.delta₁_mul_le hP.b_pos hP.m_pos hP.v₁_pos hP.e_pos hP.R_pos hs
    (P.half_edgeBound_le hP.b_pos hP.m_pos hP.v₁_pos hP.e_pos (stopRound_lt hP hind)
      (edgeBound_le_card_level_stopRound hP _ _) (stops_stopRound_of_isIndep hP hind)
      (card_level_le_of_lt hP _ _ hs))

/-- If the algorithm stops at a round removing vertices of `V₀`, that round rejects at least
`delta₀ r₀ r₁ R * q` vertices. -/
lemma delta₀_mul_le_card_rej (hP : P.Valid H V₀ V₁) (hI : #I ≤ P.m)
    (hind : IsIndep H I J) (hs : P.r₁ ≤ stopRound P H (V₀ \ I) J) :
    delta₀ P.r₀ P.r₁ P.R * P.q ≤ #(round₀ P H (V₀ \ I) J (stopRound P H (V₀ \ I) J)).rej := by
  have hlt := stopRound_lt hP hind
  exact P.delta₀_mul_le hP.b_pos hP.m_pos hP.v₁_pos hP.e_pos hP.R_pos hP.q_pos hlt
    (P.half_edgeBound_le hP.b_pos hP.m_pos hP.v₁_pos hP.e_pos hlt
      (edgeBound_le_card_level_stopRound hP _ _) (stops_stopRound_of_isIndep hP hind)
      (card_level_le_of_le hP hI hind hs hlt))

end AsymmetricContainers
