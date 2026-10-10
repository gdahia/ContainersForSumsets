/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.Hypergraph.Construction
import ContainersForSumsets.Hypergraph.LevelBounds
import ContainersForSumsets.Hypergraph.RoundBasic
import ContainersForSumsets.Hypergraph.RoundDegree

/-!
# Invariants of the container algorithm

Let `level s` be the hypergraph before round `s`. This file proves that every edge of `level s`
lies in `V₀ × V₁`, has at most `r₀ - (s - r₁)` vertices in `V₀` and exactly `r₁ - s` vertices in
`V₁`, that an independent pair `(I, J)` stays independent in `level s` when the selection sets
are `V₀ \ I` and `J`, and that the degree of a nonempty pair `T` in `level s` is at most
`bound s #T.1 #T.2`.
-/

public section

open Finset

namespace AsymmetricContainers

section Swap

variable {γ κ : Type*}

lemma one_le_card_add_card {T : Finset γ × Finset κ} (hT : T ≠ (∅, ∅)) : 1 ≤ #T.1 + #T.2 := by
  grind [card_eq_zero]

variable [DecidableEq γ] [DecidableEq κ]

lemma deg_map_swap (G : Multiset (Finset κ × Finset γ)) (T : Finset γ × Finset κ) :
    deg (G.map Prod.swap) T = deg G T.swap := by
  rw [deg, Multiset.countP_map, deg, Multiset.countP_eq_card_filter]
  simp [and_comm]

lemma vdeg_map_swap (G : Multiset (Finset κ × Finset γ)) (v : γ) :
    vdeg (G.map Prod.swap) v = deg G (∅, {v}) := by
  rw [vdeg, Multiset.countP_map, deg, Multiset.countP_eq_card_filter]
  simp

lemma vdeg_eq_deg (G : Multiset (Finset γ × Finset κ)) (v : γ) : vdeg G v = deg G ({v}, ∅) := by
  simp [vdeg, deg]

end Swap

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {P : Params}
  {H : Multiset (Finset α × Finset β)} {V₀ : Finset α} {V₁ : Finset β} {I : Finset α}
  {J : Finset β} {F : Finset α × Finset β} {s : ℕ}

lemma Params.Valid.m_pos (hP : P.Valid H V₀ V₁) : 0 < P.m :=
  hP.b_pos.trans_le hP.b_le_m

lemma Params.Valid.v₁_pos (hP : P.Valid H V₀ V₁) : 0 < P.v₁ :=
  hP.b_pos.trans_le hP.b_le_v₁

lemma Params.Valid.b_le_side (hP : P.Valid H V₀ V₁) (s : ℕ) : (P.b : ℝ) ≤ P.side s := by
  unfold Params.side
  split_ifs
  · exact_mod_cast hP.b_le_v₁
  · exact_mod_cast hP.b_le_m

lemma Params.Valid.bound_nonneg (hP : P.Valid H V₀ V₁) (s ℓ₀ ℓ₁ : ℕ) : 0 ≤ P.bound s ℓ₀ ℓ₁ :=
  P.bound_nonneg hP.R_pos.le hP.q_pos.le s ℓ₀ ℓ₁

lemma Params.Valid.bound_le_side_div_mul (hP : P.Valid H V₀ V₁) (s ℓ₀ ℓ₁ : ℕ) :
    P.bound s ℓ₀ ℓ₁ ≤ P.side s / P.b * (2 * (P.bound (s + 1) ℓ₀ ℓ₁ / 2)) :=
  P.bound_le_side_div_mul hP.b_pos hP.m_pos hP.v₁_pos hP.R_pos.le hP.q_pos.le s ℓ₀ ℓ₁

lemma Params.Valid.edgeBound_pos (hP : P.Valid H V₀ V₁) (s : ℕ) : 0 < P.edgeBound s :=
  P.edgeBound_pos hP.b_pos hP.m_pos hP.v₁_pos hP.e_pos s

@[simp]
lemma level_zero : level P H F 0 = H :=
  rfl

/-- For `s < r₁`, an edge of `level (s + 1)` is an edge of `level s` with a vertex of the
selection set `F.2` removed from its second part. -/
lemma exists_of_mem_level_succ_of_lt (hs : s < P.r₁) {e : Finset α × Finset β}
    (he : e ∈ level P H F (s + 1)) :
    ∃ A ∈ level P H F s, ∃ v ∈ A.2, v ∈ F.2 ∧ e = (A.1, A.2.erase v) := by
  rw [level_succ_of_lt hs, Multiset.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  obtain ⟨A, hA, v, hv, hvF, rfl⟩ := exists_of_mem_run_link he'
  obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.1 hA
  exact ⟨B, hB, v, hv, hvF, rfl⟩

/-- For `r₁ ≤ s`, an edge of `level (s + 1)` is an edge of `level s` with a vertex of the
selection set `F.1` removed from its first part. -/
lemma exists_of_mem_level_succ_of_le (hs : P.r₁ ≤ s) {e : Finset α × Finset β}
    (he : e ∈ level P H F (s + 1)) :
    ∃ A ∈ level P H F s, ∃ v ∈ A.1, v ∈ F.1 ∧ e = (A.1.erase v, A.2) := by
  rw [level_succ_of_le hs] at he
  exact exists_of_mem_run_link he

/-- Every edge of `level s` lies in `V₀ × V₁`, has at most `r₀ - (s - r₁)` vertices in `V₀` and
exactly `r₁ - s` vertices in `V₁`. -/
lemma subset_and_card_of_mem_level (hP : P.Valid H V₀ V₁) {e : Finset α × Finset β}
    (he : e ∈ level P H F s) :
    e.1 ⊆ V₀ ∧ e.2 ⊆ V₁ ∧ #e.1 ≤ P.r₀ - (s - P.r₁) ∧ #e.2 = P.r₁ - s := by
  induction s generalizing e with
  | zero => simpa [and_assoc] using And.intro (hP.subset e he) (hP.card_edge e he)
  | succ s ih =>
    obtain hs | hs := lt_or_ge s P.r₁
    · obtain ⟨A, hA, v, hv, -, rfl⟩ := exists_of_mem_level_succ_of_lt hs he
      have := ih hA
      refine ⟨this.1, (erase_subset _ _).trans this.2.1, ?_, ?_⟩ <;>
        grind [card_erase_of_mem]
    · obtain ⟨A, hA, v, hv, -, rfl⟩ := exists_of_mem_level_succ_of_le hs he
      have := ih hA
      refine ⟨(erase_subset _ _).trans this.1, this.2.1, ?_, ?_⟩ <;>
        grind [card_erase_of_mem]

lemma snd_eq_empty_of_mem_level (hP : P.Valid H V₀ V₁) (hs : P.r₁ ≤ s)
    {e : Finset α × Finset β} (he : e ∈ level P H F s) : e.2 = ∅ :=
  card_eq_zero.1 (by grind [subset_and_card_of_mem_level hP he])

/-- An independent pair `(I, J)` is independent in every `level s` of the algorithm with
selection sets `V₀ \ I` and `J`. -/
lemma isIndep_level (hind : IsIndep H I J) (s : ℕ) : IsIndep (level P H (V₀ \ I, J) s) I J := by
  induction s with
  | zero => exact hind
  | succ s ih =>
    rintro e he ⟨h₁, h₂⟩
    obtain hs | hs := lt_or_ge s P.r₁
    · obtain ⟨A, hA, v, hv, hvJ, rfl⟩ := exists_of_mem_level_succ_of_lt hs he
      exact ih A hA ⟨h₁, by grind⟩
    · obtain ⟨A, hA, v, hv, hvI, rfl⟩ := exists_of_mem_level_succ_of_le hs he
      exact ih A hA ⟨by grind [disjoint_left], h₂⟩

private lemma deg_level_succ_le_of_lt (hP : P.Valid H V₀ V₁) (hs : s < P.r₁)
    (ih : ∀ T : Finset α × Finset β, T ≠ (∅, ∅) →
      (deg (level P H F s) T : ℝ) ≤ P.bound s #T.1 #T.2)
    {T : Finset α × Finset β} (hT : T ≠ (∅, ∅)) :
    (deg (level P H F (s + 1)) T : ℝ) ≤ P.bound (s + 1) #T.1 #T.2 := by
  rw [level_succ_of_lt hs, deg_map_swap]
  refine (deg_run_link_le (D := P.bound s #T.1 (#T.2 + 1))
    (fun i j ↦ div_nonneg (hP.bound_nonneg _ _ _) zero_le_two) (by grind)
    (hP.bound_nonneg _ _ _) fun v hv ↦ ?_).trans_eq ?_
  · rw [deg_map_swap]
    exact (ih (T.1, insert v T.2) (by simp)).trans_eq
      (by rw [card_insert_of_notMem (s := T.2) hv])
  · rw [P.bound_succ_right hs (one_le_card_add_card hT)]
    exact add_halves _

private lemma deg_level_succ_le_of_le (hP : P.Valid H V₀ V₁) (hs : P.r₁ ≤ s)
    (ih : ∀ T : Finset α × Finset β, T ≠ (∅, ∅) →
      (deg (level P H F s) T : ℝ) ≤ P.bound s #T.1 #T.2)
    {T : Finset α × Finset β} (hT : T ≠ (∅, ∅)) :
    (deg (level P H F (s + 1)) T : ℝ) ≤ P.bound (s + 1) #T.1 #T.2 := by
  obtain ⟨T₀, T₁⟩ := T
  obtain rfl | hT₁ := eq_or_ne T₁ ∅
  · rw [level_succ_of_le hs]
    refine (deg_run_link_le (D := P.bound s (#T₀ + 1) 0)
      (fun i j ↦ div_nonneg (hP.bound_nonneg _ _ _) zero_le_two) hT
      (hP.bound_nonneg _ _ _) fun v hv ↦ ?_).trans_eq ?_
    · exact (ih (insert v T₀, ∅) (by simp)).trans_eq
        (by simp [card_insert_of_notMem (s := T₀) hv])
    · rw [card_empty, P.bound_succ_left hs (by grind [card_eq_zero])]
      exact add_halves _
  · rw [deg, Multiset.countP_eq_zero.2 fun e he ↦ by
      grind [snd_eq_empty_of_mem_level hP (Nat.le_succ_of_le hs) he]]
    exact_mod_cast hP.bound_nonneg _ _ _

/-- The degree of a nonempty pair `T` in `level s` is at most `bound s #T.1 #T.2`. -/
lemma deg_level_le (hP : P.Valid H V₀ V₁) (s : ℕ) {T : Finset α × Finset β} (hT : T ≠ (∅, ∅)) :
    (deg (level P H F s) T : ℝ) ≤ P.bound s #T.1 #T.2 := by
  induction s generalizing T with
  | zero => simpa using hP.deg_le T hT
  | succ s ih =>
    obtain hs | hs := lt_or_ge s P.r₁
    · exact deg_level_succ_le_of_lt hP hs (fun T hT ↦ ih hT) hT
    · exact deg_level_succ_le_of_le hP hs (fun T hT ↦ ih hT) hT

end AsymmetricContainers
