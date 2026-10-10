/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.Hypergraph.Round
import ContainersForSumsets.Hypergraph.RoundInvariant

/-!
# Degrees in the link

The degree of a pair `T` in the link of a round exceeds its threshold by at most the largest
degree in the original hypergraph of a pair obtained from `T` by adding a vertex to its active
part. This is Lemma A.3 of Campos, *On the number of sets with a given doubling constant*.
-/

public section

open Finset

namespace AsymmetricContainers

variable {γ κ : Type*} [DecidableEq γ] [DecidableEq κ] {b : ℕ} {τ : ℕ → ℕ → ℝ} {F : Finset γ}
  {G : Multiset (Finset γ × Finset κ)}

/-- Selecting `v` raises the degree of `T` in the link by the number of available edges through
`v` that contain `T` after `v` is removed. -/
private lemma deg_linkAfter (st : RoundState γ κ) {v : γ} (hv : v ∈ F)
    (T : Finset γ × Finset κ) :
    deg (linkAfter F st v) T = deg st.link T +
      st.avail.countP fun e ↦ (T.1 ⊆ e.1.erase v ∧ T.2 ⊆ e.2) ∧ v ∈ e.1 := by
  rw [linkAfter, ite_eq_left hv, deg, Multiset.countP_add, Multiset.countP_map,
    Multiset.filter_filter, ← Multiset.countP_eq_card_filter, deg]

private lemma countP_erase_eq_zero {A : Multiset (Finset γ × Finset κ)}
    {T : Finset γ × Finset κ} (h : ∀ e ∈ A, ¬(T.1 ⊆ e.1 ∧ T.2 ⊆ e.2)) (v : γ) :
    A.countP (fun e ↦ (T.1 ⊆ e.1.erase v ∧ T.2 ⊆ e.2) ∧ v ∈ e.1) = 0 :=
  Multiset.countP_eq_zero.2 fun e he h' ↦ h e he ⟨h'.1.1.trans (erase_subset _ _), h'.1.2⟩

private lemma countP_erase_le_deg (A : Multiset (Finset γ × Finset κ))
    (T : Finset γ × Finset κ) (v : γ) :
    A.countP (fun e ↦ (T.1 ⊆ e.1.erase v ∧ T.2 ⊆ e.2) ∧ v ∈ e.1) ≤ deg A (insert v T.1, T.2) := by
  rw [deg, Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
  refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun e he ↦ ?_)
  exact ⟨insert_subset he.2 (he.1.1.trans (erase_subset _ _)), he.1.2⟩

private lemma countP_erase_le {A : Multiset (Finset γ × Finset κ)} {T : Finset γ × Finset κ}
    {D : ℝ} (hA : A ≤ G) (hD₀ : 0 ≤ D) (hD : ∀ v ∉ T.1, (deg G (insert v T.1, T.2) : ℝ) ≤ D)
    (v : γ) : (A.countP (fun e ↦ (T.1 ⊆ e.1.erase v ∧ T.2 ⊆ e.2) ∧ v ∈ e.1) : ℝ) ≤ D := by
  by_cases hv : v ∈ T.1
  · rw [Multiset.countP_eq_zero.2 fun e _ h ↦ notMem_erase v e.1 (h.1.1 hv)]
    simpa
  · refine le_trans (Nat.cast_le.2 ?_) (hD v hv)
    exact (countP_erase_le_deg A T v).trans (Multiset.countP_le_of_le _ hA)

/-- Processing a vertex preserves the degree bound, provided that no available edge contains
`T` once `T` is heavy in the link. -/
private lemma deg_linkAfter_le (hτ : ∀ i j, 0 ≤ τ i j) {T : Finset γ × Finset κ} {D : ℝ}
    (hD₀ : 0 ≤ D) (hD : ∀ v ∉ T.1, (deg G (insert v T.1, T.2) : ℝ) ≤ D) {st : RoundState γ κ}
    (hG : st.avail ≤ G) (hdeg : (deg st.link T : ℝ) ≤ τ #T.1 #T.2 + D)
    (hheavy : IsHeavy τ st.link T → ∀ e ∈ st.avail, ¬(T.1 ⊆ e.1 ∧ T.2 ⊆ e.2)) (v : γ) :
    (deg (linkAfter F st v) T : ℝ) ≤ τ #T.1 #T.2 + D := by
  by_cases hv : v ∈ F
  · rw [deg_linkAfter st hv, Nat.cast_add]
    by_cases hT : IsHeavy τ st.link T
    · rwa [countP_erase_eq_zero (hheavy hT), Nat.cast_zero, add_zero]
    · have := countP_erase_le hG hD₀ hD v
      rw [IsHeavy, not_and_or, not_lt, not_le, Nat.le_zero] at hT
      obtain h | h := hT
      · rw [h, Nat.cast_zero, zero_add]
        exact this.trans (le_add_of_nonneg_left (hτ _ _))
      · exact add_le_add h.le this
  · rwa [linkAfter, ite_eq_right hv]

private lemma deg_runTo_link_le (hτ : ∀ i j, 0 ≤ τ i j) {T : Finset γ × Finset κ}
    (hT : T ≠ (∅, ∅)) {D : ℝ} (hD₀ : 0 ≤ D)
    (hD : ∀ v ∉ T.1, (deg G (insert v T.1, T.2) : ℝ) ≤ D) (k : ℕ) :
    (deg (runTo b τ F G k).link T : ℝ) ≤ τ #T.1 #T.2 + D ∧
      (IsHeavy τ (runTo b τ F G k).link T →
        ∀ e ∈ (runTo b τ F G k).avail, ¬(T.1 ⊆ e.1 ∧ T.2 ⊆ e.2)) := by
  induction k with
  | zero => simpa [deg, IsHeavy] using add_nonneg (hτ _ _) hD₀
  | succ k ih =>
    rw [runTo_succ]
    obtain h | ⟨v, -, -, h⟩ := step_eq_or b τ F (runTo b τ F G k) <;> rw [h]
    · exact ih
    · exact ⟨deg_linkAfter_le hτ hD₀ hD (runTo_avail_le k) ih.1 ih.2 v,
        fun hh e he he' ↦ (mem_availAfter.1 he).2.2 T he'.1 he'.2 hT hh⟩

/-- If the thresholds are nonnegative and every pair obtained from `T` by adding a vertex to
its active part has degree at most `D` in `G`, then `T` has degree at most `τ #T.1 #T.2 + D` in
the link. -/
theorem deg_run_link_le (hτ : ∀ i j, 0 ≤ τ i j) {T : Finset γ × Finset κ} (hT : T ≠ (∅, ∅))
    {D : ℝ} (hD₀ : 0 ≤ D) (hD : ∀ v ∉ T.1, (deg G (insert v T.1, T.2) : ℝ) ≤ D) :
    (deg (run b τ F G).link T : ℝ) ≤ τ #T.1 #T.2 + D :=
  (deg_runTo_link_le hτ hT hD₀ hD _).1

end AsymmetricContainers
