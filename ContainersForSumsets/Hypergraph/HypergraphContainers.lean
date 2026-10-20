/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.Hypergraph.Basic
public import ContainersForSumsets.Constants
import ContainersForSumsets.Hypergraph.Containers
import ContainersForSumsets.Hypergraph.EdgeParts
import ContainersForSumsets.Hypergraph.TwoParts
import Mathlib.Tactic.Positivity.Finset

/-!
# Container lemmas for hypergraphs

The asymmetric container lemma, Theorem 2.2 of Campos, *On the number of sets with a given
doubling constant*, and the case of three parts of Theorem 2.1 of Campos, Coulson, Serra and
Wötzel, *The typical approximate structure of sets with bounded sumset*, for a hypergraph
`H : Hypergraph α` with a finite vertex set.

The proofs record the edges of `H` as pairs `H.edgePairs V₀ V₁` or as triples
`H.edgeTriples V₀ V₁ V₂` of their parts, and apply `exists_container_of_fingerprint`,
`exists_container_of_fingerprint'` and `exists_containers_of_two_parts`.
-/

@[expose] public section

open Finset Hypergraph
open scoped Hypergraph

namespace AsymmetricContainers

variable {α : Type*} {H : Hypergraph α}

section Pair

variable {V₀ V₁ : Finset α}

private lemma card_le_of_mem_edgePairs {r₀ r₁ : ℕ} {e₀ e₁ : Finset α}
    (hV₀₁ : Disjoint V₀ V₁) (hr : ∀ e ∈ E(H), (e ∩ ↑V₀).ncard ≤ r₀ ∧ (e ∩ ↑V₁).ncard = r₁)
    (hp : (e₀, e₁) ∈ H.edgePairs V₀ V₁) : #e₀ ≤ r₀ ∧ #e₁ = r₁ := by
  have := hr _ (unionPair_mem_of_mem_edgePairs hp)
  rwa [unionPair_inter_left hV₀₁ (mem_of_mem_edgePairs hp),
    unionPair_inter_right hV₀₁ (mem_of_mem_edgePairs hp), Set.ncard_coe_finset,
    Set.ncard_coe_finset] at this

open scoped Classical in
/-- The degree condition of `exists_container_of_fingerprint` for `H.edgePairs V₀ V₁`. -/
private lemma card_filter_edgePairs_le [DecidableEq α] {b m : ℕ} {R q : ℝ} (hV : V(H) = ↑V₀ ∪ ↑V₁)
    (hV₀₁ : Disjoint V₀ V₁) (hR : 0 < R) (hq : 0 < q)
    (hdeg : ∀ T ⊆ V(H), T.Nonempty →
      ({e ∈ E(H) | T ⊆ e}.ncard : ℝ) ≤
        R * b ^ (T.ncard - 1) / (m ^ (T ∩ ↑V₀).ncard * #V₁ ^ (T ∩ ↑V₁).ncard) *
          E(H).ncard * if (T ∩ ↑V₀).Nonempty then m / q else 1)
    (T₀ T₁ : Finset α) (hT : T₀.Nonempty ∨ T₁.Nonempty) :
    (#((H.edgePairs V₀ V₁).filter fun (e₀, e₁) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ e₁) : ℝ) ≤
      R * b ^ (#T₀ + #T₁ - 1) / (m ^ #T₀ * #V₁ ^ #T₁) * #(H.edgePairs V₀ V₁) *
        if T₀.Nonempty then m / q else 1 := by
  by_cases hT' : (T₀, T₁) ∈ V₀.powerset ×ˢ V₁.powerset
  · have := hdeg (unionPair (T₀, T₁)) (hV ▸ unionPair_subset hT') (by simpa [unionPair] using hT)
    simp only [unionPair_inter_left hV₀₁ hT', unionPair_inter_right hV₀₁ hT',
      ncard_unionPair hV₀₁ hT', Set.ncard_coe_finset, coe_nonempty] at this
    rwa [← card_filter_edgePairs hV hV₀₁ hT', ← card_edgePairs hV hV₀₁] at this
  · rw [filter_eq_empty_iff.2, card_empty, Nat.cast_zero]
    · positivity
    · rintro ⟨e₀, e₁⟩ hp ⟨h₀, h₁⟩
      have hp' := mem_of_mem_edgePairs hp
      simp only [mem_product, mem_powerset] at hp' hT'
      obtain ⟨hp₀, hp₁⟩ := hp'
      exact hT' ⟨h₀.trans hp₀, h₁.trans hp₁⟩

/-- Fingerprints and containers for the independent pairs of `H.edgePairs V₀ V₁` give
fingerprints and containers for the sets $I \cup J$ with $I \subseteq V_0$ and
$J \subseteq V_1$ such that no edge of `H` is disjoint from $I$ and meets $V_1$ inside $J$. -/
private lemma exists_forall_exists_fingerprint_subset_of_edgePairs [DecidableEq α] {r₀ r₁ b m : ℕ}
    {q c₀ c₁ : ℝ} (hV : V(H) = ↑V₀ ∪ ↑V₁) (hV₀₁ : Disjoint V₀ V₁)
    (h : ∃ (f₀ : Finset α → Finset α → Finset α) (f₁ : Finset α → Finset α → Finset α),
      ∀ (I J : Finset α), J ⊆ V₁ → #I ≤ m →
        (∀ e₀ e₁, (e₀, e₁) ∈ H.edgePairs V₀ V₁ → ¬(Disjoint e₀ I ∧ e₁ ⊆ J)) →
        ∃ S₀ S₁, S₀ ⊆ V₀ \ I ∧ S₁ ⊆ J ∧ #S₀ ≤ r₀ * b ∧ #S₁ ≤ r₁ * b ∧
          f₀ S₀ S₁ ⊆ V₀ ∩ I ∧ J ⊆ f₁ S₀ S₁ ∧ f₁ S₀ S₁ ⊆ V₁ ∧
          (c₀ * q ≤ #(f₀ S₀ S₁) ∨ (#(f₁ S₀ S₁) : ℝ) ≤ (1 - c₁) * #V₁) ∧
          (S₀.Nonempty → c₀ * q ≤ #(f₀ S₀ S₁))) :
    ∃ f : Set α → Set α, ∀ I ⊆ (V₀ : Set α), ∀ J ⊆ (V₁ : Set α), I.ncard ≤ m →
      (∀ e ∈ E(H), ¬(Disjoint e I ∧ e ∩ ↑V₁ ⊆ J)) →
      ∃ S ⊆ ↑V₀ \ I ∪ J, (S ∩ ↑V₀).ncard ≤ r₀ * b ∧ (S ∩ ↑V₁).ncard ≤ r₁ * b ∧
        f S ∩ ↑V₀ ⊆ I ∧ J ⊆ f S ∧ f S ⊆ V(H) ∧
        (c₀ * q ≤ (f S ∩ ↑V₀).ncard ∨ ((f S ∩ ↑V₁).ncard : ℝ) ≤ (1 - c₁) * #V₁) ∧
        ((S ∩ ↑V₀).Nonempty → c₀ * q ≤ (f S ∩ ↑V₀).ncard) := by
  obtain ⟨f₀, f₁, hf⟩ := h
  refine ⟨fun S ↦ unionPair ((fun (S₀, S₁) ↦ (f₀ S₀ S₁, f₁ S₀ S₁)) (toPair V₀ V₁ S)), ?_⟩
  intro I hI J hJ hIm hind
  lift I to Finset α using V₀.finite_toSet.subset hI
  lift J to Finset α using V₁.finite_toSet.subset hJ
  rw [coe_subset] at hI hJ
  rw [Set.ncard_coe_finset] at hIm
  obtain ⟨S₀, S₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ :=
    hf I J hJ hIm ((forall_edgePairs_not_iff hV hV₀₁ hI).2 hind)
  have hS : (S₀, S₁) ∈ V₀.powerset ×ˢ V₁.powerset :=
    mem_product.2 ⟨mem_powerset.2 (h₁.trans sdiff_subset), mem_powerset.2 (h₂.trans hJ)⟩
  have hfS : (f₀ S₀ S₁, f₁ S₀ S₁) ∈ V₀.powerset ×ˢ V₁.powerset :=
    mem_product.2 ⟨mem_powerset.2 (h₅.trans inter_subset_left), mem_powerset.2 h₇⟩
  refine ⟨unionPair (S₀, S₁), ?_, ?_⟩
  · rw [← coe_sdiff]
    exact Set.union_subset_union (coe_subset.2 h₁) (coe_subset.2 h₂)
  · simp only [toPair_unionPair hV₀₁ hS, unionPair_inter_left hV₀₁ hS,
      unionPair_inter_right hV₀₁ hS, unionPair_inter_left hV₀₁ hfS,
      unionPair_inter_right hV₀₁ hfS, Set.ncard_coe_finset, coe_nonempty, coe_subset, hV]
    exact ⟨h₃, h₄, h₅.trans inter_subset_right, (coe_subset.2 h₆).trans Set.subset_union_right,
      unionPair_subset hfS, h₈, h₉⟩

end Pair

open scoped Classical in
/-- **The asymmetric container lemma** for a hypergraph `H` on $V_0 \cup V_1$ whose edges have
at most $r_0$ vertices in $V_0$ and exactly $r_1$ vertices in $V_1$, with separate constants
$\delta_0 = 2^{-((r_0 + r_1 - 1)(r_0 + r_1 + 2) + 1)} / R$ and
$\delta_1 = 2^{-((r_1 - 1)(r_0 + r_1 + 2) + 1)} / R$ for the two alternatives. Under the degree
condition, every $I \subseteq V_0$ with $|I| \le m$ and $J \subseteq V_1$ such that no edge is
disjoint from $I$ and meets $V_1$ inside $J$ has a fingerprint $S \subseteq (V_0 \setminus I)
\cup J$ with $|S \cap V_0| \le r_0 b$ and $|S \cap V_1| \le r_1 b$, whose container $f(S)$
satisfies $f(S) \cap V_0 \subseteq I$, $J \subseteq f(S)$, and
$|f(S) \cap V_0| \ge \delta_0 q$ or $|f(S) \cap V_1| \le (1 - \delta_1) |V_1|$. -/
theorem exists_forall_exists_fingerprint_subset_of_two_consts {H : Hypergraph α}
    {V₀ V₁ : Set α} {r₀ r₁ b m : ℕ} {R q : ℝ} (hV : V(H) = V₀ ∪ V₁) (hV₀₁ : Disjoint V₀ V₁)
    (hfin : V(H).Finite) (hH : E(H).Nonempty)
    (hr : ∀ e ∈ E(H), (e ∩ V₀).ncard ≤ r₀ ∧ (e ∩ V₁).ncard = r₁) (hR : 0 < R) (hq : 0 < q)
    (hb : 0 < b) (hbm : b ≤ m) (hbV : b ≤ V₁.ncard)
    (hdeg : ∀ T ⊆ V(H), T.Nonempty →
      ({e ∈ E(H) | T ⊆ e}.ncard : ℝ) ≤
        R * b ^ (T.ncard - 1) / (m ^ (T ∩ V₀).ncard * V₁.ncard ^ (T ∩ V₁).ncard) *
          E(H).ncard * if (T ∩ V₀).Nonempty then m / q else 1) :
    ∃ f : Set α → Set α, ∀ I ⊆ V₀, ∀ J ⊆ V₁, I.ncard ≤ m →
      (∀ e ∈ E(H), ¬(Disjoint e I ∧ e ∩ V₁ ⊆ J)) →
      ∃ S ⊆ V₀ \ I ∪ J, (S ∩ V₀).ncard ≤ r₀ * b ∧ (S ∩ V₁).ncard ≤ r₁ * b ∧
        f S ∩ V₀ ⊆ I ∧ J ⊆ f S ∧ f S ⊆ V(H) ∧
        (2⁻¹ ^ ((r₀ + r₁ - 1) * (r₀ + r₁ + 2) + 1) / R * q ≤ (f S ∩ V₀).ncard ∨
          ((f S ∩ V₁).ncard : ℝ) ≤ (1 - 2⁻¹ ^ ((r₁ - 1) * (r₀ + r₁ + 2) + 1) / R) * V₁.ncard) ∧
        ((S ∩ V₀).Nonempty →
          2⁻¹ ^ ((r₀ + r₁ - 1) * (r₀ + r₁ + 2) + 1) / R * q ≤ (f S ∩ V₀).ncard) := by
  classical
  obtain ⟨V₀, rfl⟩ := (hfin.subset (t := V₀) (by simp [hV])).exists_finset_coe
  obtain ⟨V₁, rfl⟩ := (hfin.subset (t := V₁) (by simp [hV])).exists_finset_coe
  simp only [disjoint_coe, Set.ncard_coe_finset] at hV₀₁ hbV hdeg ⊢
  exact exists_forall_exists_fingerprint_subset_of_edgePairs hV hV₀₁
    (exists_container_of_fingerprint (nonempty_edgePairs hV hH)
      (fun _ _ hp ↦ by simpa using mem_of_mem_edgePairs hp)
      (fun _ _ ↦ card_le_of_mem_edgePairs hV₀₁ hr) hR hq hb hbm hbV
      (card_filter_edgePairs_le hV hV₀₁ hR hq hdeg))

open scoped Classical in
/-- **Theorem 2.2** of Campos, *On the number of sets with a given doubling constant*, the
asymmetric container lemma for a hypergraph `H` on $V_0 \cup V_1$ whose edges have at most
$r_0$ vertices in $V_0$ and exactly $r_1$ vertices in $V_1$, with
$\delta = 2^{-(r_0 + r_1 + 1)(r_0 + r_1)} / R$. Under the degree condition, every
$I \subseteq V_0$ with $|I| \le m$ and $J \subseteq V_1$ such that no edge is disjoint from $I$
and meets $V_1$ inside $J$ has a fingerprint $S \subseteq (V_0 \setminus I) \cup J$ with
$|S \cap V_0| \le r_0 b$ and $|S \cap V_1| \le r_1 b$, whose container $f(S)$ satisfies
$f(S) \cap V_0 \subseteq I$, $J \subseteq f(S)$, and $|f(S) \cap V_0| \ge \delta q$ or
$|f(S) \cap V_1| \le (1 - \delta) |V_1|$. -/
theorem exists_forall_exists_fingerprint_subset {H : Hypergraph α} {V₀ V₁ : Set α}
    {r₀ r₁ b m : ℕ} {R q : ℝ} (hV : V(H) = V₀ ∪ V₁) (hV₀₁ : Disjoint V₀ V₁)
    (hfin : V(H).Finite) (hH : E(H).Nonempty)
    (hr : ∀ e ∈ E(H), (e ∩ V₀).ncard ≤ r₀ ∧ (e ∩ V₁).ncard = r₁) (hR : 0 < R) (hq : 0 < q)
    (hb : 0 < b) (hbm : b ≤ m) (hbV : b ≤ V₁.ncard)
    (hdeg : ∀ T ⊆ V(H), T.Nonempty →
      ({e ∈ E(H) | T ⊆ e}.ncard : ℝ) ≤
        R * b ^ (T.ncard - 1) / (m ^ (T ∩ V₀).ncard * V₁.ncard ^ (T ∩ V₁).ncard) *
          E(H).ncard * if (T ∩ V₀).Nonempty then m / q else 1) :
    ∃ f : Set α → Set α, ∀ I ⊆ V₀, ∀ J ⊆ V₁, I.ncard ≤ m →
      (∀ e ∈ E(H), ¬(Disjoint e I ∧ e ∩ V₁ ⊆ J)) →
      ∃ S ⊆ V₀ \ I ∪ J, (S ∩ V₀).ncard ≤ r₀ * b ∧ (S ∩ V₁).ncard ≤ r₁ * b ∧
        f S ∩ V₀ ⊆ I ∧ J ⊆ f S ∧ f S ⊆ V(H) ∧
        (delta r₀ r₁ R * q ≤ (f S ∩ V₀).ncard ∨
          ((f S ∩ V₁).ncard : ℝ) ≤ (1 - delta r₀ r₁ R) * V₁.ncard) ∧
        ((S ∩ V₀).Nonempty → delta r₀ r₁ R * q ≤ (f S ∩ V₀).ncard) := by
  classical
  obtain ⟨V₀, rfl⟩ := (hfin.subset (t := V₀) (by simp [hV])).exists_finset_coe
  obtain ⟨V₁, rfl⟩ := (hfin.subset (t := V₁) (by simp [hV])).exists_finset_coe
  simp only [disjoint_coe, Set.ncard_coe_finset] at hV₀₁ hbV hdeg ⊢
  exact exists_forall_exists_fingerprint_subset_of_edgePairs hV hV₀₁
    (exists_container_of_fingerprint' (nonempty_edgePairs hV hH)
      (fun _ _ hp ↦ by simpa using mem_of_mem_edgePairs hp)
      (fun _ _ ↦ card_le_of_mem_edgePairs hV₀₁ hr) hR hq hb hbm hbV
      (card_filter_edgePairs_le hV hV₀₁ hR hq hdeg))

section Triple

variable {V₀ V₁ V₂ : Finset α}

private lemma card_le_of_mem_edgeTriples {r₀ : ℕ} {e₀ : Finset α} {a c : α}
    (h₀₁ : Disjoint V₀ V₁) (h₀₂ : Disjoint V₀ V₂)
    (hr : ∀ e ∈ E(H), (e ∩ ↑V₀).ncard ≤ r₀ ∧ (e ∩ ↑V₁).ncard = 1 ∧ (e ∩ ↑V₂).ncard = 1)
    (hp : (e₀, a, c) ∈ H.edgeTriples V₀ V₁ V₂) : #e₀ ≤ r₀ := by
  obtain ⟨h, -⟩ := hr _ (edgeOfTriple_mem_of_mem_edgeTriples hp)
  rwa [edgeOfTriple_mk,
    unionTriple_inter_fst h₀₁ h₀₂ (edgeOfTriple_mem (mem_of_mem_edgeTriples hp)),
    Set.ncard_coe_finset] at h

open scoped Classical in
/-- The degree condition of `exists_containers_of_two_parts` for `H.edgeTriples V₀ V₁ V₂`. -/
private lemma card_filter_edgeTriples_le [DecidableEq α] {b m : ℕ} {R q : ℝ}
    (hV : V(H) = ↑V₀ ∪ ↑V₁ ∪ ↑V₂) (h₀₁ : Disjoint V₀ V₁) (h₀₂ : Disjoint V₀ V₂)
    (h₁₂ : Disjoint V₁ V₂)
    (hr : ∀ e ∈ E(H), (e ∩ ↑V₁).ncard = 1 ∧ (e ∩ ↑V₂).ncard = 1) (hR : 0 < R) (hq : 0 < q)
    (hdeg : ∀ T ⊆ V(H), T.Nonempty →
      ({e ∈ E(H) | T ⊆ e}.ncard : ℝ) ≤
        R * b ^ (T.ncard - 1) /
            (m ^ (T ∩ ↑V₀).ncard * #V₁ ^ (T ∩ ↑V₁).ncard * #V₂ ^ (T ∩ ↑V₂).ncard) *
          E(H).ncard * if (T ∩ ↑V₀).Nonempty then m / q else 1)
    (T₀ T₁ T₂ : Finset α) (hT : T₀.Nonempty ∨ T₁.Nonempty ∨ T₂.Nonempty) :
    (#((H.edgeTriples V₀ V₁ V₂).filter fun (e₀, a, c) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ {a} ∧ T₂ ⊆ {c}) : ℝ) ≤
      R * b ^ (#T₀ + #T₁ + #T₂ - 1) / (m ^ #T₀ * #V₁ ^ #T₁ * #V₂ ^ #T₂) *
        #(H.edgeTriples V₀ V₁ V₂) * if T₀.Nonempty then m / q else 1 := by
  by_cases hT' : (T₀, T₁, T₂) ∈ V₀.powerset ×ˢ V₁.powerset ×ˢ V₂.powerset
  · have := hdeg (unionTriple (T₀, T₁, T₂)) (hV ▸ unionTriple_subset hT')
      (by simpa [unionTriple, or_assoc] using hT)
    simp only [unionTriple_inter_fst h₀₁ h₀₂ hT', unionTriple_inter_snd h₀₁ h₁₂ hT',
      unionTriple_inter_thd h₀₂ h₁₂ hT', ncard_unionTriple h₀₁ h₀₂ h₁₂ hT', Set.ncard_coe_finset,
      coe_nonempty] at this
    rwa [← card_filter_edgeTriples hV h₀₁ h₀₂ h₁₂ hr hT',
      ← card_edgeTriples hV h₀₁ h₀₂ h₁₂ hr] at this
  · rw [filter_eq_empty_iff.2, card_empty, Nat.cast_zero]
    · positivity
    · rintro ⟨e₀, a, c⟩ hp ⟨h₀, h₁, h₂⟩
      have hp' := edgeOfTriple_mem (mem_of_mem_edgeTriples hp)
      simp only [mem_product, mem_powerset] at hp' hT'
      obtain ⟨hp₀, hp₁, hp₂⟩ := hp'
      exact hT' ⟨h₀.trans hp₀, h₁.trans hp₁, h₂.trans hp₂⟩

/-- A family of containers for the independent triples of `H.edgeTriples V₀ V₁ V₂` gives a
family of containers for the sets $I \cup J_1 \cup J_2$ with $I \subseteq V_0$,
$J_1 \subseteq V_1$ and $J_2 \subseteq V_2$ such that no edge of `H` is disjoint from $I$ and
meets $V_1$ inside $J_1$ and $V_2$ inside $J_2$. -/
private lemma exists_family_forall_exists_subset_of_edgeTriples {k m : ℕ} {q δ : ℝ}
    (hV : V(H) = ↑V₀ ∪ ↑V₁ ∪ ↑V₂) (h₀₁ : Disjoint V₀ V₁) (h₀₂ : Disjoint V₀ V₂)
    (h₁₂ : Disjoint V₁ V₂) (hr : ∀ e ∈ E(H), (e ∩ ↑V₁).ncard = 1 ∧ (e ∩ ↑V₂).ncard = 1)
    (h : ∃ 𝒞 : Finset (Finset α × Finset α × Finset α), #𝒞 ≤ k ∧
      (∀ F W₁ W₂, (F, W₁, W₂) ∈ 𝒞 → F ⊆ V₀ ∧ W₁ ⊆ V₁ ∧ W₂ ⊆ V₂ ∧
        (δ * q ≤ #F ∨ (#W₁ : ℝ) ≤ (1 - δ) * #V₁ ∨ (#W₂ : ℝ) ≤ (1 - δ) * #V₂)) ∧
      ∀ (I J₁ J₂ : Finset α), J₁ ⊆ V₁ → J₂ ⊆ V₂ → #I ≤ m →
        (∀ e₀ a c, (e₀, a, c) ∈ H.edgeTriples V₀ V₁ V₂ → ¬(Disjoint e₀ I ∧ a ∈ J₁ ∧ c ∈ J₂)) →
        ∃ F W₁ W₂, (F, W₁, W₂) ∈ 𝒞 ∧ F ⊆ I ∧ J₁ ⊆ W₁ ∧ J₂ ⊆ W₂) :
    ∃ 𝒞 : Set (Set α), 𝒞.Finite ∧ 𝒞.ncard ≤ k ∧
      (∀ C ∈ 𝒞, C ⊆ V(H) ∧
        (δ * q ≤ (C ∩ ↑V₀).ncard ∨ ((C ∩ ↑V₁).ncard : ℝ) ≤ (1 - δ) * #V₁ ∨
          ((C ∩ ↑V₂).ncard : ℝ) ≤ (1 - δ) * #V₂)) ∧
      ∀ I ⊆ (V₀ : Set α), ∀ J₁ ⊆ (V₁ : Set α), ∀ J₂ ⊆ (V₂ : Set α), I.ncard ≤ m →
        (∀ e ∈ E(H), ¬(Disjoint e I ∧ e ∩ ↑V₁ ⊆ J₁ ∧ e ∩ ↑V₂ ⊆ J₂)) →
        ∃ C ∈ 𝒞, C ∩ ↑V₀ ⊆ I ∧ J₁ ⊆ C ∧ J₂ ⊆ C := by
  obtain ⟨𝒞, h𝒞, hC, hind⟩ := h
  have hC' : ∀ F W₁ W₂, (F, W₁, W₂) ∈ 𝒞 →
      (F, W₁, W₂) ∈ V₀.powerset ×ˢ V₁.powerset ×ˢ V₂.powerset := by
    intro F W₁ W₂ hFW
    obtain ⟨h₀, h₁, h₂, -⟩ := hC F W₁ W₂ hFW
    simpa using ⟨h₀, h₁, h₂⟩
  refine ⟨unionTriple '' 𝒞, 𝒞.finite_toSet.image _,
    (Set.ncard_image_le 𝒞.finite_toSet).trans (by simpa using h𝒞), ?_, ?_⟩
  · rintro _ ⟨⟨F, W₁, W₂⟩, hC𝒞, rfl⟩
    rw [unionTriple_inter_fst h₀₁ h₀₂ (hC' F W₁ W₂ hC𝒞),
      unionTriple_inter_snd h₀₁ h₁₂ (hC' F W₁ W₂ hC𝒞),
      unionTriple_inter_thd h₀₂ h₁₂ (hC' F W₁ W₂ hC𝒞), hV]
    simp only [Set.ncard_coe_finset]
    obtain ⟨-, -, -, hδ⟩ := hC F W₁ W₂ hC𝒞
    exact ⟨unionTriple_subset (hC' F W₁ W₂ hC𝒞), hδ⟩
  · intro I hI J₁ hJ₁ J₂ hJ₂ hIm hind'
    lift I to Finset α using V₀.finite_toSet.subset hI
    lift J₁ to Finset α using V₁.finite_toSet.subset hJ₁
    lift J₂ to Finset α using V₂.finite_toSet.subset hJ₂
    rw [coe_subset] at hI hJ₁ hJ₂
    rw [Set.ncard_coe_finset] at hIm
    obtain ⟨F, W₁, W₂, hC𝒞, h₀, h₁, h₂⟩ :=
      hind I J₁ J₂ hJ₁ hJ₂ hIm ((forall_edgeTriples_not_iff hV h₀₁ h₀₂ h₁₂ hr hI).2 hind')
    refine ⟨unionTriple (F, W₁, W₂), Set.mem_image_of_mem _ hC𝒞, ?_,
      (coe_subset.2 h₁).trans (Set.subset_union_right.trans Set.subset_union_left),
      (coe_subset.2 h₂).trans Set.subset_union_right⟩
    rw [unionTriple_inter_fst h₀₁ h₀₂ (hC' F W₁ W₂ hC𝒞)]
    exact coe_subset.2 h₀

end Triple

open scoped Classical in
/-- **The container lemma for hypergraphs with two uniform parts**, the case of three parts of
Theorem 2.1 of Campos, Coulson, Serra and Wötzel, *The typical approximate structure of sets
with bounded sumset*, with $\delta = 2^{-(r_0 + 3)(r_0 + 2)} / (4R)$. Let `H` be a hypergraph
on $V_0 \cup V_1 \cup V_2$ whose edges have at most $r_0$ vertices in $V_0$ and exactly one
vertex in each of $V_1$ and $V_2$. Under the degree condition, there is a family of at most
$(|V_0| + 1)^{r_0 b} (2 |V_1| |V_2| + 1)^{2b}$ containers $C$ such that every $I \subseteq V_0$
with $|I| \le m$, $J_1 \subseteq V_1$ and $J_2 \subseteq V_2$ such that no edge is disjoint from
$I$ and meets $V_1$ inside $J_1$ and $V_2$ inside $J_2$ has a container with
$C \cap V_0 \subseteq I$, $J_1 \subseteq C$ and $J_2 \subseteq C$, and every container
satisfies $|C \cap V_0| \ge \delta q$, $|C \cap V_1| \le (1 - \delta) |V_1|$ or
$|C \cap V_2| \le (1 - \delta) |V_2|$. -/
theorem exists_family_forall_exists_subset_of_two_parts {H : Hypergraph α} {V₀ V₁ V₂ : Set α}
    {r₀ b m : ℕ} {R q : ℝ} (hV : V(H) = V₀ ∪ V₁ ∪ V₂) (hV₀₁ : Disjoint V₀ V₁)
    (hV₀₂ : Disjoint V₀ V₂) (hV₁₂ : Disjoint V₁ V₂) (hfin : V(H).Finite) (hH : E(H).Nonempty)
    (hr : ∀ e ∈ E(H), (e ∩ V₀).ncard ≤ r₀ ∧ (e ∩ V₁).ncard = 1 ∧ (e ∩ V₂).ncard = 1)
    (hR : 0 < R) (hq : 0 < q) (hb : 0 < b) (hbm : b ≤ m) (hbV : b ≤ V₁.ncard * V₂.ncard)
    (hdeg : ∀ T ⊆ V(H), T.Nonempty →
      ({e ∈ E(H) | T ⊆ e}.ncard : ℝ) ≤
        R * b ^ (T.ncard - 1) /
            (m ^ (T ∩ V₀).ncard * V₁.ncard ^ (T ∩ V₁).ncard * V₂.ncard ^ (T ∩ V₂).ncard) *
          E(H).ncard * if (T ∩ V₀).Nonempty then m / q else 1) :
    ∃ 𝒞 : Set (Set α), 𝒞.Finite ∧
      𝒞.ncard ≤ (V₀.ncard + 1) ^ (r₀ * b) * (2 * (V₁.ncard * V₂.ncard) + 1) ^ (2 * b) ∧
      (∀ C ∈ 𝒞, C ⊆ V(H) ∧
        (2⁻¹ ^ ((r₀ + 3) * (r₀ + 2)) / (4 * R) * q ≤ (C ∩ V₀).ncard ∨
          ((C ∩ V₁).ncard : ℝ) ≤ (1 - 2⁻¹ ^ ((r₀ + 3) * (r₀ + 2)) / (4 * R)) * V₁.ncard ∨
          ((C ∩ V₂).ncard : ℝ) ≤ (1 - 2⁻¹ ^ ((r₀ + 3) * (r₀ + 2)) / (4 * R)) * V₂.ncard)) ∧
      ∀ I ⊆ V₀, ∀ J₁ ⊆ V₁, ∀ J₂ ⊆ V₂, I.ncard ≤ m →
        (∀ e ∈ E(H), ¬(Disjoint e I ∧ e ∩ V₁ ⊆ J₁ ∧ e ∩ V₂ ⊆ J₂)) →
        ∃ C ∈ 𝒞, C ∩ V₀ ⊆ I ∧ J₁ ⊆ C ∧ J₂ ⊆ C := by
  classical
  obtain ⟨V₀, rfl⟩ := (hfin.subset (t := V₀) (by grind)).exists_finset_coe
  obtain ⟨V₁, rfl⟩ := (hfin.subset (t := V₁) (by grind)).exists_finset_coe
  obtain ⟨V₂, rfl⟩ := (hfin.subset (t := V₂) (by grind)).exists_finset_coe
  simp only [disjoint_coe, Set.ncard_coe_finset] at hV₀₁ hV₀₂ hV₁₂ hbV hdeg ⊢
  have hr' : ∀ e ∈ E(H), (e ∩ ↑V₁).ncard = 1 ∧ (e ∩ ↑V₂).ncard = 1 := by
    intro e he
    obtain ⟨-, h⟩ := hr e he
    exact h
  exact exists_family_forall_exists_subset_of_edgeTriples hV hV₀₁ hV₀₂ hV₁₂ hr'
    (exists_containers_of_two_parts (nonempty_edgeTriples hV hr' hH)
      (fun _ _ _ hp ↦ by simpa using mem_of_mem_edgeTriples hp)
      (fun _ _ _ ↦ card_le_of_mem_edgeTriples hV₀₁ hV₀₂ hr) hR hq hb hbm hbV
      (card_filter_edgeTriples_le hV hV₀₁ hV₀₂ hV₁₂ hr' hR hq hdeg))

end AsymmetricContainers
