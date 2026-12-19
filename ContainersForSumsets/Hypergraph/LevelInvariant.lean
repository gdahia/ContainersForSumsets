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
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Invariants of the container algorithm

Let `level s` be the hypergraph before round `s`. This file proves that the two parts of every edge
of `level s` lie in `V₀` and in `V₁`, and that they have at most `r₀ - (s - r₁)` and exactly
`r₁ - s` vertices. An independent pair `(I, J)` stays independent in `level s` when the selection
sets are `V₀ \ I` and `J`, and the degree of a nonempty pair `(T₀, T₁)` in `level s` is at most
`degBound s #T₀ #T₁`.

## Main statements

* `AsymmetricContainers.subset_and_card_of_mem_level`: the edges of `level s`.
* `AsymmetricContainers.isIndep_level`: independent pairs stay independent.
* `AsymmetricContainers.deg_level_le`: the degrees of `level s`.
-/

public section

open Finset

namespace AsymmetricContainers

section Swap

variable {γ κ : Type*}

private lemma one_le_card_add_card {T₀ : Finset γ} {T₁ : Finset κ} (hT : (T₀, T₁) ≠ (∅, ∅)) :
    1 ≤ #T₀ + #T₁ := by
  grind [card_eq_zero]

variable [DecidableEq γ] [DecidableEq κ]

lemma deg_map_swap (G : Multiset (Finset κ × Finset γ)) (T₀ : Finset γ) (T₁ : Finset κ) :
    deg (G.map Prod.swap) (T₀, T₁) = deg G (T₁, T₀) := by
  rw [deg, Multiset.countP_map, deg, Multiset.countP_eq_card_filter]
  simp [and_comm]

lemma vdeg_map_swap (G : Multiset (Finset κ × Finset γ)) (v : γ) :
    vdeg (G.map Prod.swap) v = deg G (∅, {v}) := by
  rw [vdeg, Multiset.countP_map, deg, Multiset.countP_eq_card_filter]
  simp

lemma vdeg_eq_deg (G : Multiset (Finset γ × Finset κ)) (v : γ) : vdeg G v = deg G ({v}, ∅) := by
  simp [vdeg, deg]

omit [DecidableEq γ] [DecidableEq κ] in
lemma mk_mem_map_swap {M : Multiset (κ × γ)} {a : γ} {b : κ} :
    (a, b) ∈ M.map Prod.swap ↔ (b, a) ∈ M :=
  Multiset.mem_map_of_injective (a := (b, a)) Prod.swap_injective

end Swap

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {P : Params}
  {H : Multiset (Finset α × Finset β)} {V₀ : Finset α} {V₁ : Finset β} {I : Finset α}
  {J : Finset β} {F₀ : Finset α} {F₁ : Finset β} {s : ℕ}

lemma Params.Valid.m_pos (hP : P.Valid H V₀ V₁) : 0 < P.m :=
  hP.b_pos.trans_le hP.b_le_m

lemma Params.Valid.v₁_pos (hP : P.Valid H V₀ V₁) : 0 < P.v₁ :=
  hP.b_pos.trans_le hP.b_le_v₁

lemma Params.Valid.b_le_side (hP : P.Valid H V₀ V₁) (s : ℕ) : P.b ≤ P.side s := by
  obtain hs | hs := lt_or_ge s P.r₁
  · grw [P.side_of_lt hs, hP.b_le_v₁]
  · grw [P.side_of_le hs, hP.b_le_m]

private lemma Params.Valid.degBound_nonneg (hP : P.Valid H V₀ V₁) (s ℓ₀ ℓ₁ : ℕ) :
    0 ≤ P.degBound s ℓ₀ ℓ₁ :=
  P.degBound_nonneg hP.R_pos.le hP.q_pos.le s ℓ₀ ℓ₁

lemma Params.Valid.degBound_le_side_div_mul (hP : P.Valid H V₀ V₁) (s ℓ₀ ℓ₁ : ℕ) :
    P.degBound s ℓ₀ ℓ₁ ≤ P.side s / P.b * (2 * (P.degBound (s + 1) ℓ₀ ℓ₁ / 2)) :=
  P.degBound_le_side_div_mul hP.b_pos hP.m_pos hP.v₁_pos hP.R_pos.le hP.q_pos.le s ℓ₀ ℓ₁

lemma Params.Valid.edgeBound_pos (hP : P.Valid H V₀ V₁) (s : ℕ) : 0 < P.edgeBound s :=
  P.edgeBound_pos hP.b_pos hP.m_pos hP.v₁_pos hP.e_pos s

@[simp]
lemma level_zero : level P H F₀ F₁ 0 = H :=
  rfl

/-- For `s < r₁`, an edge of `level (s + 1)` is an edge of `level s` with a vertex of the selection
set `F₁` removed from its second part. -/
private lemma exists_of_mem_level_succ_of_lt (hs : s < P.r₁) {e₀ : Finset α} {e₁ : Finset β}
    (he : (e₀, e₁) ∈ level P H F₀ F₁ (s + 1)) :
    ∃ A₁, (e₀, A₁) ∈ level P H F₀ F₁ s ∧ ∃ v ∈ A₁, v ∈ F₁ ∧ e₁ = A₁.erase v := by
  rw [level_succ_of_lt hs, mk_mem_map_swap] at he
  obtain ⟨A₁, hA, v, hv, hvF, rfl⟩ := exists_of_mem_run_link he
  exact ⟨A₁, mk_mem_map_swap.1 hA, v, hv, hvF, rfl⟩

/-- For `r₁ ≤ s`, an edge of `level (s + 1)` is an edge of `level s` with a vertex of the selection
set `F₀` removed from its first part. -/
private lemma exists_of_mem_level_succ_of_le (hs : P.r₁ ≤ s) {e₀ : Finset α} {e₁ : Finset β}
    (he : (e₀, e₁) ∈ level P H F₀ F₁ (s + 1)) :
    ∃ A₀, (A₀, e₁) ∈ level P H F₀ F₁ s ∧ ∃ v ∈ A₀, v ∈ F₀ ∧ e₀ = A₀.erase v := by
  rw [level_succ_of_le hs] at he
  exact exists_of_mem_run_link he

/-- The two parts of an edge of `level s` lie in `V₀` and in `V₁`, and they have at most
`r₀ - (s - r₁)` and exactly `r₁ - s` vertices. -/
lemma subset_and_card_of_mem_level (hP : P.Valid H V₀ V₁) {e₀ : Finset α} {e₁ : Finset β}
    (he : (e₀, e₁) ∈ level P H F₀ F₁ s) :
    e₀ ⊆ V₀ ∧ e₁ ⊆ V₁ ∧ #e₀ ≤ P.r₀ - (s - P.r₁) ∧ #e₁ = P.r₁ - s := by
  induction s generalizing e₀ e₁ with
  | zero => simpa [and_assoc] using And.intro (hP.subset e₀ e₁ he) (hP.card_edge e₀ e₁ he)
  | succ s ih =>
    obtain hs | hs := lt_or_ge s P.r₁
    · obtain ⟨A₁, hA, v, hv, -, rfl⟩ := exists_of_mem_level_succ_of_lt hs he
      obtain ⟨h₀, h₁, h₂, h₃⟩ := ih hA
      exact ⟨h₀, (erase_subset _ _).trans h₁, by grind, by grind [card_erase_of_mem]⟩
    · obtain ⟨A₀, hA, v, hv, -, rfl⟩ := exists_of_mem_level_succ_of_le hs he
      obtain ⟨h₀, h₁, h₂, h₃⟩ := ih hA
      exact ⟨(erase_subset _ _).trans h₀, h₁, by grind [card_erase_of_mem], by grind⟩

lemma snd_eq_empty_of_mem_level (hP : P.Valid H V₀ V₁) (hs : P.r₁ ≤ s) {e₀ : Finset α}
    {e₁ : Finset β} (he : (e₀, e₁) ∈ level P H F₀ F₁ s) : e₁ = ∅ :=
  card_eq_zero.1 (by grind [subset_and_card_of_mem_level hP he])

/-- An independent pair `(I, J)` is independent in every `level s` of the algorithm with selection
sets `V₀ \ I` and `J`. -/
lemma isIndep_level (hind : IsIndep H I J) (s : ℕ) : IsIndep (level P H (V₀ \ I) J s) I J := by
  induction s with
  | zero => exact hind
  | succ s ih =>
    rintro e₀ e₁ he ⟨h₀, h₁⟩
    obtain hs | hs := lt_or_ge s P.r₁
    · obtain ⟨A₁, hA, v, hv, hvJ, rfl⟩ := exists_of_mem_level_succ_of_lt hs he
      exact ih e₀ A₁ hA ⟨h₀, by grind⟩
    · obtain ⟨A₀, hA, v, hv, hvI, rfl⟩ := exists_of_mem_level_succ_of_le hs he
      exact ih A₀ e₁ hA ⟨by grind [disjoint_left], h₁⟩

/-- The degree bound is preserved by a round `s < r₁`, which removes vertices of `V₁`. -/
private lemma deg_level_succ_le_of_lt (hP : P.Valid H V₀ V₁) (hs : s < P.r₁)
    (ih : ∀ {T₀ T₁}, (T₀, T₁) ≠ (∅, ∅) →
      deg (level P H F₀ F₁ s) (T₀, T₁) ≤ P.degBound s #T₀ #T₁)
    {T₀ : Finset α} {T₁ : Finset β} (hT : (T₀, T₁) ≠ (∅, ∅)) :
    deg (level P H F₀ F₁ (s + 1)) (T₀, T₁) ≤ P.degBound (s + 1) #T₀ #T₁ := by
  rw [level_succ_of_lt hs, deg_map_swap]
  refine (deg_run_link_le (D := P.degBound s #T₀ (#T₁ + 1))
    (fun i j ↦ div_nonneg (hP.degBound_nonneg _ _ _) zero_le_two) (by grind)
    (hP.degBound_nonneg _ _ _) ?_).trans_eq ?_
  · intro v hv
    rw [deg_map_swap]
    exact (ih (by simp)).trans_eq (by simp [hv])
  · rw [P.degBound_succ_right hs (one_le_card_add_card hT)]
    exact add_halves _

/-- The degree bound is preserved by a round `s` with `r₁ ≤ s`, which removes vertices of `V₀`. -/
private lemma deg_level_succ_le_of_le (hP : P.Valid H V₀ V₁) (hs : P.r₁ ≤ s)
    (ih : ∀ {T₀ T₁}, (T₀, T₁) ≠ (∅, ∅) →
      deg (level P H F₀ F₁ s) (T₀, T₁) ≤ P.degBound s #T₀ #T₁)
    {T₀ : Finset α} {T₁ : Finset β} (hT : (T₀, T₁) ≠ (∅, ∅)) :
    deg (level P H F₀ F₁ (s + 1)) (T₀, T₁) ≤ P.degBound (s + 1) #T₀ #T₁ := by
  obtain rfl | hT₁ := eq_or_ne T₁ ∅
  · rw [level_succ_of_le hs]
    refine (deg_run_link_le (D := P.degBound s (#T₀ + 1) 0)
      (fun i j ↦ div_nonneg (hP.degBound_nonneg _ _ _) zero_le_two) hT
      (hP.degBound_nonneg _ _ _) ?_).trans_eq ?_
    · intro v hv
      exact (ih (by simp)).trans_eq (by simp [hv])
    · rw [card_empty, P.degBound_succ_left hs (by grind [card_eq_zero])]
      exact add_halves _
  · rw [deg, Multiset.countP_eq_zero.2 fun ⟨e₀, e₁⟩ he ↦ by
      grind [snd_eq_empty_of_mem_level hP (Nat.le_succ_of_le hs) he]]
    exact_mod_cast hP.degBound_nonneg _ _ _

/-- The degree of a nonempty pair `(T₀, T₁)` in `level s` is at most `degBound s #T₀ #T₁`. -/
lemma deg_level_le (hP : P.Valid H V₀ V₁) (s : ℕ) {T₀ : Finset α} {T₁ : Finset β}
    (hT : (T₀, T₁) ≠ (∅, ∅)) :
    deg (level P H F₀ F₁ s) (T₀, T₁) ≤ P.degBound s #T₀ #T₁ := by
  induction s generalizing T₀ T₁ with
  | zero => simpa using hP.deg_le T₀ T₁ hT
  | succ s ih =>
    obtain hs | hs := lt_or_ge s P.r₁
    · exact deg_level_succ_le_of_lt hP hs ih hT
    · exact deg_level_succ_le_of_le hP hs ih hT

end AsymmetricContainers
