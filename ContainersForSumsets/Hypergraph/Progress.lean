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

/-!
# Analysis of the container algorithm

Let `(I, J)` be an independent pair with `#I ≤ m`, and run the algorithm with the selection sets
`V₀ \ I` and `J`. The hypergraph before each round has bounded edges and degrees
and `(I, J)` is independent in it. Hence the algorithm stops at some round `s < r₀ + r₁`, and
at that round it rejects at least `shrinkConst * |V₁|` vertices of `V₁` if `s < r₁`, and at least
`growConst * q` vertices of `V₀` otherwise.
-/

public section

open Finset

namespace AsymmetricContainers

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {P : Params}
  {H : Multiset (Finset α × Finset β)} {V₀ : Finset α} {V₁ : Finset β} {I : Finset α}
  {J : Finset β}

lemma round₁_rej_subset (hP : P.Valid H V₀ V₁) (F : Finset α × Finset β) (s : ℕ) :
    (round₁ P H F s).rej ⊆ V₁ := by
  intro v hv
  obtain ⟨e, he, hve⟩ := exists_mem_of_mem_run_rej hv
  obtain ⟨A, hA, rfl⟩ := Multiset.mem_map.1 he
  exact (subset_and_card_of_mem_level hP hA).2.1 hve

lemma round₀_rej_subset (hP : P.Valid H V₀ V₁) (F : Finset α × Finset β) (s : ℕ) :
    (round₀ P H F s).rej ⊆ V₀ := by
  intro v hv
  obtain ⟨e, he, hve⟩ := exists_mem_of_mem_run_rej hv
  exact (subset_and_card_of_mem_level hP he).1 hve

/-- The edge count of a round `s < r₁`, which removes vertices of `V₁`. -/
private lemma card_level_le_of_lt (hP : P.Valid H V₀ V₁) (F : Finset α × Finset β) {s : ℕ}
    (hs : s < P.r₁) :
    ((level P H F s).card : ℝ) ≤ (level P H F (s + 1)).card * (P.side s / P.b) *
      2 ^ (P.r₀ + P.r₁ - s) + #(round₁ P H F s).rej * P.bound s 0 1 := by
  rw [level_succ_of_lt hs, Multiset.card_map, ← Multiset.card_map Prod.swap (level P H F s),
    (by grind : P.r₀ + P.r₁ - s = P.r₁ - s - 1 + P.r₀ + 1)]
  refine card_le_card_run_link_add (U := V₁) hP.b_pos (hP.b_le_side s)
    (fun e he ↦ ?_) (fun T hT ↦ ?_) ?_ (fun e he ↦ ?_) fun v ↦ ?_
  · obtain ⟨A, hA, rfl⟩ := Multiset.mem_map.1 he
    grind [subset_and_card_of_mem_level hP hA]
  · rw [deg_map_swap]
    exact (deg_level_le hP s (by grind)).trans (hP.bound_le_side_div_mul s _ _)
  · rw [P.side_of_lt hs, hP.card_V₁]
  · obtain ⟨A, hA, rfl⟩ := Multiset.mem_map.1 he
    have := subset_and_card_of_mem_level hP hA
    obtain ⟨u, hu⟩ := card_pos.1 (by grind : 0 < #A.2)
    exact ⟨u, this.2.1 hu, hu⟩
  · rw [vdeg_map_swap]
    simpa using deg_level_le hP s (F := F) (T := (∅, {v})) (by simp)

/-- The edge count of a round `s ≥ r₁`, which removes vertices of `V₀`. -/
private lemma card_level_le_of_le (hP : P.Valid H V₀ V₁) (hI : #I ≤ P.m) (hind : IsIndep H I J)
    {s : ℕ} (hs : P.r₁ ≤ s) (hs' : s < P.r₀ + P.r₁) :
    ((level P H (V₀ \ I, J) s).card : ℝ) ≤
      (level P H (V₀ \ I, J) (s + 1)).card * (P.side s / P.b) * 2 ^ (P.r₀ + P.r₁ - s) +
        #(round₀ P H (V₀ \ I, J) s).rej * P.bound s 1 0 := by
  rw [level_succ_of_le hs, (by grind : P.r₀ + P.r₁ - s = P.r₀ + P.r₁ - s - 1 + 0 + 1)]
  refine card_le_card_run_link_add (ia := P.r₀ + P.r₁ - s - 1) (ip := 0) (U := I) hP.b_pos
    (hP.b_le_side s) (fun e he ↦ ?_)
    (fun T hT ↦ (deg_level_le hP s hT).trans (hP.bound_le_side_div_mul s _ _)) ?_ (fun e he ↦ ?_)
    fun v ↦ ?_
  · grind [subset_and_card_of_mem_level hP he]
  · rw [P.side_of_le hs]
    exact_mod_cast hI
  · obtain ⟨u, hu, huI⟩ := not_disjoint_iff.1 fun h ↦
      isIndep_level hind s e he ⟨h, by simp [snd_eq_empty_of_mem_level hP hs he]⟩
    exact ⟨u, huI, hu⟩
  · rw [vdeg_eq_deg]
    simpa using deg_level_le hP s (F := (V₀ \ I, J)) (T := ({v}, ∅)) (by simp)

private lemma edgeBound_le_card_level (hP : P.Valid H V₀ V₁) {F : Finset α × Finset β} {s : ℕ}
    (h : ∀ t < s, ¬Stops P H F t) : P.edgeBound s ≤ (level P H F s).card := by
  cases s with
  | zero => simp [hP.card_eq]
  | succ s => exact not_lt.1 (h s (Nat.lt_succ_self s))

private lemma not_stops_of_lt_stopIdx {F : Finset α × Finset β} {t : ℕ}
    (ht : t < stopIdx P H F) : ¬Stops P H F t := by
  classical
  unfold stopIdx at ht
  split_ifs at ht with h
  · exact Nat.find_min h ht
  · grind

/-- The algorithm stops before round `r₀ + r₁`. -/
theorem exists_stops (hP : P.Valid H V₀ V₁) (hind : IsIndep H I J) :
    ∃ s < P.r₀ + P.r₁, Stops P H (V₀ \ I, J) s := by
  by_contra! h
  obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.1
    (Nat.cast_pos.1 ((hP.edgeBound_pos _).trans_le (edgeBound_le_card_level hP h)))
  have := subset_and_card_of_mem_level hP he
  exact isIndep_level hind _ e he ⟨by grind [card_eq_zero, disjoint_left],
    by simp [snd_eq_empty_of_mem_level hP (Nat.le_add_left _ _) he]⟩

lemma stops_stopIdx (hP : P.Valid H V₀ V₁) (hind : IsIndep H I J) :
    Stops P H (V₀ \ I, J) (stopIdx P H (V₀ \ I, J)) := by
  classical
  obtain ⟨s, -, hs⟩ := exists_stops hP hind
  rw [stopIdx, dite_eq_left ⟨s, hs⟩]
  exact Nat.find_spec _

lemma stopIdx_lt (hP : P.Valid H V₀ V₁) (hind : IsIndep H I J) :
    stopIdx P H (V₀ \ I, J) < P.r₀ + P.r₁ := by
  classical
  obtain ⟨s, hs, hstop⟩ := exists_stops hP hind
  rw [stopIdx, dite_eq_left ⟨s, hstop⟩]
  exact (Nat.find_min' _ hstop).trans_lt hs

/-- If the algorithm stops at a round removing vertices of `V₁`, that round rejects at least
`shrinkConst * |V₁|` vertices. -/
theorem shrinkConst_mul_le_card_rej (hP : P.Valid H V₀ V₁) (hind : IsIndep H I J)
    (hs : stopIdx P H (V₀ \ I, J) < P.r₁) :
    shrinkConst P.r₀ P.r₁ P.R * P.v₁ ≤
      #(round₁ P H (V₀ \ I, J) (stopIdx P H (V₀ \ I, J))).rej :=
  P.shrinkConst_mul_le hP.b_pos hP.m_pos hP.v₁_pos hP.e_pos hP.R_pos hs
    (P.half_edgeBound_le hP.b_pos hP.m_pos hP.v₁_pos hP.e_pos (stopIdx_lt hP hind)
      (edgeBound_le_card_level hP fun _ ht ↦ not_stops_of_lt_stopIdx ht)
      (stops_stopIdx hP hind) (card_level_le_of_lt hP _ hs))

/-- If the algorithm stops at a round removing vertices of `V₀`, that round rejects at least
`growConst * q` vertices. -/
theorem growConst_mul_le_card_rej (hP : P.Valid H V₀ V₁) (hI : #I ≤ P.m)
    (hind : IsIndep H I J) (hs : P.r₁ ≤ stopIdx P H (V₀ \ I, J)) :
    growConst P.r₀ P.r₁ P.R * P.q ≤
      #(round₀ P H (V₀ \ I, J) (stopIdx P H (V₀ \ I, J))).rej := by
  have hlt := stopIdx_lt hP hind
  exact P.growConst_mul_le hP.b_pos hP.m_pos hP.v₁_pos hP.e_pos hP.R_pos hP.q_pos hlt
    (P.half_edgeBound_le hP.b_pos hP.m_pos hP.v₁_pos hP.e_pos hlt
      (edgeBound_le_card_level hP fun _ ht ↦ not_stops_of_lt_stopIdx ht)
      (stops_stopIdx hP hind) (card_level_le_of_le hP hI hind hs hlt))

end AsymmetricContainers
