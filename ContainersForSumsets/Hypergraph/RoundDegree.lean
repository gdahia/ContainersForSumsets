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

The degree of a pair $T$ in the link of a round exceeds its threshold by at most the largest
degree in the original hypergraph of a pair obtained from $T$ by adding a vertex to its active
part. This is Lemma A.3 of Campos, *On the number of sets with a given doubling constant*.
-/

public section

open Finset

namespace AsymmetricContainers

variable {γ κ : Type*} [DecidableEq γ] [DecidableEq κ] {b : ℕ} {τ : ℕ → ℕ → ℝ} {F : Finset γ}
  {G A : Multiset (Finset γ × Finset κ)} {T₀ : Finset γ} {T₁ : Finset κ} {D : ℝ}

/-- Selecting $v$ raises the degree of $(T_0, T_1)$ in the link by the number of available edges
through $v$ that contain $(T_0, T_1)$ after $v$ is removed. -/
private lemma deg_linkAfter (st : RoundState γ κ) {v : γ} (hv : v ∈ F) (T₀ : Finset γ)
    (T₁ : Finset κ) :
    deg (linkAfter F st v) (T₀, T₁) = deg st.link (T₀, T₁) +
      st.avail.countP fun (e₀, e₁) ↦ (T₀ ⊆ e₀.erase v ∧ T₁ ⊆ e₁) ∧ v ∈ e₀ := by
  rw [linkAfter, ite_eq_left hv, deg, Multiset.countP_add, Multiset.countP_map,
    Multiset.filter_filter, ← Multiset.countP_eq_card_filter, deg]

private lemma countP_erase_eq_zero (h : ∀ e₀ e₁, (e₀, e₁) ∈ A → ¬(T₀ ⊆ e₀ ∧ T₁ ⊆ e₁)) (v : γ) :
    A.countP (fun (e₀, e₁) ↦ (T₀ ⊆ e₀.erase v ∧ T₁ ⊆ e₁) ∧ v ∈ e₀) = 0 := by
  rw [Multiset.countP_eq_zero]
  rintro ⟨e₀, e₁⟩ he ⟨⟨h₀, h₁⟩, -⟩
  exact h e₀ e₁ he ⟨h₀.trans (erase_subset _ _), h₁⟩

private lemma countP_erase_le_deg (A : Multiset (Finset γ × Finset κ)) (T₀ : Finset γ)
    (T₁ : Finset κ) (v : γ) :
    A.countP (fun (e₀, e₁) ↦ (T₀ ⊆ e₀.erase v ∧ T₁ ⊆ e₁) ∧ v ∈ e₀) ≤ deg A (insert v T₀, T₁) := by
  rw [deg, Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
  refine Multiset.card_le_card (Multiset.monotone_filter_right _ ?_)
  rintro ⟨e₀, e₁⟩ ⟨⟨h₀, h₁⟩, hv⟩
  exact ⟨insert_subset hv (h₀.trans (erase_subset _ _)), h₁⟩

/-- At most $D$ edges of `A` pass through $v$ and contain $(T_0, T_1)$ once $v$ is removed, where
$D$ bounds the degree in `G` of every pair obtained from $(T_0, T_1)$ by adding a vertex to its
active part. -/
private lemma countP_erase_le (hA : A ≤ G) (hD₀ : 0 ≤ D)
    (hD : ∀ v ∉ T₀, (deg G (insert v T₀, T₁) : ℝ) ≤ D) (v : γ) :
    (A.countP (fun (e₀, e₁) ↦ (T₀ ⊆ e₀.erase v ∧ T₁ ⊆ e₁) ∧ v ∈ e₀) : ℝ) ≤ D := by
  by_cases hv : v ∈ T₀
  · simpa [subset_erase, hv]
  · refine le_trans (Nat.cast_le.2 ?_) (hD v hv)
    exact (countP_erase_le_deg A T₀ T₁ v).trans (Multiset.countP_le_of_le _ hA)

/-- Processing a vertex preserves the degree bound, provided that no available edge contains
$(T_0, T_1)$ once it is heavy in the link. -/
private lemma deg_linkAfter_le (hτ : ∀ i j, 0 ≤ τ i j) (hD₀ : 0 ≤ D)
    (hD : ∀ v ∉ T₀, (deg G (insert v T₀, T₁) : ℝ) ≤ D) {st : RoundState γ κ}
    (hG : st.avail ≤ G) (hdeg : (deg st.link (T₀, T₁) : ℝ) ≤ τ #T₀ #T₁ + D)
    (hheavy : IsHeavy τ st.link (T₀, T₁) →
      ∀ e₀ e₁, (e₀, e₁) ∈ st.avail → ¬(T₀ ⊆ e₀ ∧ T₁ ⊆ e₁)) (v : γ) :
    (deg (linkAfter F st v) (T₀, T₁) : ℝ) ≤ τ #T₀ #T₁ + D := by
  by_cases hv : v ∈ F
  · rw [deg_linkAfter st hv, Nat.cast_add]
    by_cases hT : IsHeavy τ st.link (T₀, T₁)
    · rwa [countP_erase_eq_zero (hheavy hT), Nat.cast_zero, add_zero]
    · rw [IsHeavy, not_and_or, not_lt, not_le, Nat.le_zero] at hT
      obtain h | h := hT
      · rw [h, Nat.cast_zero, zero_add]
        exact (countP_erase_le hG hD₀ hD v).trans (le_add_of_nonneg_left (hτ _ _))
      · exact add_le_add h.le (countP_erase_le hG hD₀ hD v)
  · rwa [linkAfter, ite_eq_right hv]

private lemma deg_runTo_link_le (hτ : ∀ i j, 0 ≤ τ i j) (hT : (T₀, T₁) ≠ (∅, ∅)) (hD₀ : 0 ≤ D)
    (hD : ∀ v ∉ T₀, (deg G (insert v T₀, T₁) : ℝ) ≤ D) (k : ℕ) :
    (deg (runTo b τ F G k).link (T₀, T₁) : ℝ) ≤ τ #T₀ #T₁ + D ∧
      (IsHeavy τ (runTo b τ F G k).link (T₀, T₁) →
        ∀ e₀ e₁, (e₀, e₁) ∈ (runTo b τ F G k).avail → ¬(T₀ ⊆ e₀ ∧ T₁ ⊆ e₁)) := by
  induction k with
  | zero => simpa [deg, IsHeavy] using add_nonneg (hτ _ _) hD₀
  | succ k ih =>
    obtain ⟨hdeg, hheavy⟩ := ih
    rw [runTo_succ]
    obtain h | ⟨v, -, -, h⟩ := step_eq_or b τ F (runTo b τ F G k) <;> rw [h]
    · exact ⟨hdeg, hheavy⟩
    · refine ⟨deg_linkAfter_le hτ hD₀ hD (runTo_avail_le k) hdeg hheavy v, ?_⟩
      rintro hh e₀ e₁ he ⟨h₀, h₁⟩
      exact not_isHeavy_of_mem_availAfter he h₀ h₁ hT hh

/-- If the thresholds are nonnegative and every pair obtained from $(T_0, T_1)$ by adding a
vertex to its active part has degree at most $D$ in `G`, then $(T_0, T_1)$ has degree at most
$\tau(|T_0|, |T_1|) + D$ in the link. -/
lemma deg_run_link_le (hτ : ∀ i j, 0 ≤ τ i j) {T₀ : Finset γ} {T₁ : Finset κ}
    (hT : (T₀, T₁) ≠ (∅, ∅)) {D : ℝ} (hD₀ : 0 ≤ D)
    (hD : ∀ v ∉ T₀, (deg G (insert v T₀, T₁) : ℝ) ≤ D) :
    (deg (run b τ F G).link (T₀, T₁) : ℝ) ≤ τ #T₀ #T₁ + D := by
  obtain ⟨h, -⟩ := deg_runTo_link_le (b := b) (F := F) hτ hT hD₀ hD G.card
  exact h

end AsymmetricContainers
