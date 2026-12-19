/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.Hypergraph.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Edges of a hypergraph as tuples of parts

Let `H` be a hypergraph whose vertex set is the union of disjoint finsets `V₀` and `V₁`. The edge
`e` of `H` is recorded by the pair of finsets `(e ∩ V₀, e ∩ V₁)`; the finset of these pairs is
`H.edgePairs V₀ V₁`. When the vertex set is the union of disjoint finsets `V₀`, `V₁` and `V₂` and
every edge meets `V₁` in a single vertex `a` and `V₂` in a single vertex `b`, the edge `e` is
recorded by the triple `(e ∩ V₀, a, b)`; the finset of these triples is `H.edgeTriples V₀ V₁ V₂`.

Since every edge is contained in the vertex set, an edge is determined by its parts. This file
shows that the numbers of edges, the degrees and the independent sets agree in the two
representations.

## Main definitions

* `Hypergraph.edgePairs`: the edges of a hypergraph as pairs of finsets.
* `Hypergraph.edgeTriples`: the edges of a hypergraph as triples of a finset and two vertices.

## Main statements

* `Hypergraph.card_edgePairs` and `Hypergraph.card_edgeTriples`: the numbers of edges.
* `Hypergraph.card_filter_edgePairs` and `Hypergraph.card_filter_edgeTriples`: the degrees.
* `Hypergraph.forall_edgePairs_not_iff` and `Hypergraph.forall_edgeTriples_not_iff`: the
  independent sets.
-/

public section

open Finset

namespace Hypergraph

variable {α ι : Type*} {H : Hypergraph α} {V₀ V₁ V₂ I J J₁ J₂ T₀ T₁ T₂ : Finset α}
  {A B C A' B' C' : Finset α}

/-- The number of elements of an image `g '' s` satisfying `P` is the number of elements of `s`
whose image satisfies `P`, when `g` is injective on `s`. -/
private lemma ncard_sep_image {s : Finset ι} {g : ι → Set α} (hg : Set.InjOn g s)
    (P : Set α → Prop) [DecidablePred fun i ↦ P (g i)] :
    {e ∈ g '' s | P e}.ncard = #{i ∈ s | P (g i)} := by
  rw [← Set.ncard_coe_finset, ← (hg.mono (coe_subset.2 (filter_subset _ s))).ncard_image]
  congr
  ext
  simp only [Set.mem_ofPred_eq, Set.mem_image, mem_coe, coe_filter]
  grind

section Pair

/-- The union `A ∪ B` of a pair of finsets `(A, B)`. -/
def unionPair : Finset α × Finset α → Set α :=
  fun (A, B) ↦ ↑A ∪ ↑B

@[simp]
lemma unionPair_mk : unionPair (A, B) = ↑A ∪ ↑B := by
  rfl

open Classical in
/-- The parts `(S ∩ V₀, S ∩ V₁)` of a set `S`, as a pair of finsets. -/
noncomputable def toPair (V₀ V₁ : Finset α) (S : Set α) : Finset α × Finset α :=
  ({x ∈ V₀ | x ∈ S}, {x ∈ V₁ | x ∈ S})

private lemma toPair_mem (V₀ V₁ : Finset α) (S : Set α) :
    toPair V₀ V₁ S ∈ V₀.powerset ×ˢ V₁.powerset := by
  simp [toPair]

private lemma unionPair_toPair {S : Set α} (hS : S ⊆ ↑V₀ ∪ ↑V₁) :
    unionPair (toPair V₀ V₁ S) = S := by
  ext
  simp only [toPair, unionPair_mk, coe_filter]
  grind

lemma unionPair_subset (hp : (A, B) ∈ V₀.powerset ×ˢ V₁.powerset) :
    unionPair (A, B) ⊆ ↑V₀ ∪ ↑V₁ := by
  simp only [mem_product, mem_powerset] at hp
  obtain ⟨hA, hB⟩ := hp
  grw [unionPair_mk, hA, hB]

lemma unionPair_inter_left (h : Disjoint V₀ V₁) (hp : (A, B) ∈ V₀.powerset ×ˢ V₁.powerset) :
    unionPair (A, B) ∩ ↑V₀ = ↑A := by
  simp only [mem_product, mem_powerset] at hp
  ext
  simp only [unionPair_mk, Set.mem_inter_iff, Set.mem_union, mem_coe]
  grind [disjoint_left]

lemma unionPair_inter_right (h : Disjoint V₀ V₁) (hp : (A, B) ∈ V₀.powerset ×ˢ V₁.powerset) :
    unionPair (A, B) ∩ ↑V₁ = ↑B := by
  simp only [mem_product, mem_powerset] at hp
  ext
  simp only [unionPair_mk, Set.mem_inter_iff, Set.mem_union, mem_coe]
  grind [disjoint_left]

lemma ncard_unionPair (h : Disjoint V₀ V₁) (hp : (A, B) ∈ V₀.powerset ×ˢ V₁.powerset) :
    (unionPair (A, B)).ncard = #A + #B := by
  obtain ⟨hA, hB⟩ := mem_product.1 hp
  rw [unionPair_mk, Set.ncard_union_eq (disjoint_coe.2 (h.mono (mem_powerset.1 hA)
    (mem_powerset.1 hB))), Set.ncard_coe_finset, Set.ncard_coe_finset]

lemma toPair_unionPair (h : Disjoint V₀ V₁) (hp : (A, B) ∈ V₀.powerset ×ˢ V₁.powerset) :
    toPair V₀ V₁ (unionPair (A, B)) = (A, B) := by
  ext <;> simp only [toPair, ← mem_coe, coe_filter, ← unionPair_inter_left h hp,
    ← unionPair_inter_right h hp] <;> grind

private lemma injOn_unionPair (h : Disjoint V₀ V₁) :
    Set.InjOn unionPair (↑(V₀.powerset ×ˢ V₁.powerset) : Set (Finset α × Finset α)) := by
  refine Set.LeftInvOn.injOn (f₁' := toPair V₀ V₁) ?_
  rintro ⟨A, B⟩ hp
  exact toPair_unionPair h hp

private lemma unionPair_subset_unionPair_iff (h : Disjoint V₀ V₁)
    (hp : (A, B) ∈ V₀.powerset ×ˢ V₁.powerset) (hq : (A', B') ∈ V₀.powerset ×ˢ V₁.powerset) :
    unionPair (A, B) ⊆ unionPair (A', B') ↔ A ⊆ A' ∧ B ⊆ B' := by
  constructor
  · intro hpq
    constructor
    · rw [← coe_subset, ← unionPair_inter_left h hp, ← unionPair_inter_left h hq]
      exact Set.inter_subset_inter_left _ hpq
    · rw [← coe_subset, ← unionPair_inter_right h hp, ← unionPair_inter_right h hq]
      exact Set.inter_subset_inter_left _ hpq
  · rintro ⟨h₁, h₂⟩
    exact Set.union_subset_union (coe_subset.2 h₁) (coe_subset.2 h₂)

private lemma disjoint_unionPair_iff (h : Disjoint V₀ V₁)
    (hp : (A, B) ∈ V₀.powerset ×ˢ V₁.powerset) (hI : I ⊆ V₀) :
    Disjoint (unionPair (A, B)) ↑I ↔ Disjoint A I := by
  obtain ⟨-, hB⟩ := mem_product.1 hp
  rw [unionPair_mk, Set.disjoint_union_left, disjoint_coe, disjoint_coe,
    and_iff_left (h.symm.mono (mem_powerset.1 hB) hI)]

variable {p : Finset α × Finset α}

open Classical in
/-- The edges `e` of `H` as pairs of finsets `(e ∩ V₀, e ∩ V₁)`. -/
noncomputable def edgePairs (H : Hypergraph α) (V₀ V₁ : Finset α) :
    Finset (Finset α × Finset α) :=
  {p ∈ V₀.powerset ×ˢ V₁.powerset | unionPair p ∈ E(H)}

private lemma mem_edgePairs :
    p ∈ H.edgePairs V₀ V₁ ↔ p ∈ V₀.powerset ×ˢ V₁.powerset ∧ unionPair p ∈ E(H) := by
  simp [edgePairs]

lemma mem_of_mem_edgePairs (hp : p ∈ H.edgePairs V₀ V₁) : p ∈ V₀.powerset ×ˢ V₁.powerset := by
  rw [mem_edgePairs] at hp
  tauto

lemma unionPair_mem_of_mem_edgePairs (hp : p ∈ H.edgePairs V₀ V₁) : unionPair p ∈ E(H) := by
  rw [mem_edgePairs] at hp
  tauto

private lemma image_unionPair_edgePairs (hV : V(H) = ↑V₀ ∪ ↑V₁) :
    unionPair '' ↑(H.edgePairs V₀ V₁) = E(H) := by
  ext e
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact unionPair_mem_of_mem_edgePairs hp
  · intro he
    have he' := unionPair_toPair (hV ▸ he.subset_vertexSet)
    exact ⟨_, mem_edgePairs.2 ⟨toPair_mem V₀ V₁ e, he'.symm ▸ he⟩, he'⟩

private lemma forall_mem_edgePairs_iff (hV : V(H) = ↑V₀ ∪ ↑V₁) {P : Set α → Prop} :
    (∀ A B, (A, B) ∈ H.edgePairs V₀ V₁ → P (unionPair (A, B))) ↔ ∀ e ∈ E(H), P e := by
  rw [← image_unionPair_edgePairs hV, Set.forall_mem_image]
  simp

lemma nonempty_edgePairs (hV : V(H) = ↑V₀ ∪ ↑V₁) (hH : E(H).Nonempty) :
    (H.edgePairs V₀ V₁).Nonempty := by
  rwa [← image_unionPair_edgePairs hV, Set.image_nonempty, coe_nonempty] at hH

private lemma injOn_unionPair_edgePairs (h : Disjoint V₀ V₁) :
    Set.InjOn unionPair (H.edgePairs V₀ V₁ : Set (Finset α × Finset α)) :=
  (injOn_unionPair h).mono fun _ ↦ mem_of_mem_edgePairs

/-- The number of edges of `H` is the number of pairs in `H.edgePairs V₀ V₁`. -/
lemma card_edgePairs (hV : V(H) = ↑V₀ ∪ ↑V₁) (h : Disjoint V₀ V₁) :
    #(H.edgePairs V₀ V₁) = E(H).ncard := by
  rw [← image_unionPair_edgePairs hV, (injOn_unionPair_edgePairs h).ncard_image,
    Set.ncard_coe_finset]

/-- The degree of `T₀ ∪ T₁` in `H` is the number of pairs `(A, B)` in `H.edgePairs V₀ V₁` with
`T₀ ⊆ A` and `T₁ ⊆ B`. -/
lemma card_filter_edgePairs [DecidableEq α] (hV : V(H) = ↑V₀ ∪ ↑V₁) (h : Disjoint V₀ V₁)
    (hT : (T₀, T₁) ∈ V₀.powerset ×ˢ V₁.powerset) :
    #((H.edgePairs V₀ V₁).filter fun (A, B) ↦ T₀ ⊆ A ∧ T₁ ⊆ B) =
      {e ∈ E(H) | unionPair (T₀, T₁) ⊆ e}.ncard := by
  classical
  rw [← image_unionPair_edgePairs hV, ncard_sep_image (injOn_unionPair_edgePairs h)]
  congr 1
  apply filter_congr
  rintro ⟨A, B⟩ hp
  rw [unionPair_subset_unionPair_iff h hT (mem_of_mem_edgePairs hp)]

/-- A pair `(I, J)` with `I ⊆ V₀` is independent in `H.edgePairs V₀ V₁` if and only if no edge of
`H` is disjoint from `I` and meets `V₁` inside `J`. -/
lemma forall_edgePairs_not_iff (hV : V(H) = ↑V₀ ∪ ↑V₁) (h : Disjoint V₀ V₁) (hI : I ⊆ V₀) :
    (∀ e₀ e₁, (e₀, e₁) ∈ H.edgePairs V₀ V₁ → ¬(Disjoint e₀ I ∧ e₁ ⊆ J)) ↔
      ∀ e ∈ E(H), ¬(Disjoint e ↑I ∧ e ∩ ↑V₁ ⊆ ↑J) := by
  rw [← forall_mem_edgePairs_iff hV]
  apply forall₂_congr
  intro e₀ e₁
  apply imp_congr_right
  intro hp
  rw [disjoint_unionPair_iff h (mem_of_mem_edgePairs hp) hI,
    unionPair_inter_right h (mem_of_mem_edgePairs hp), coe_subset]

end Pair

section Triple

/-- The union `A ∪ B ∪ C` of a triple of finsets `(A, B, C)`. -/
def unionTriple : Finset α × Finset α × Finset α → Set α :=
  fun (A, B, C) ↦ ↑A ∪ ↑B ∪ ↑C

@[simp]
lemma unionTriple_mk : unionTriple (A, B, C) = ↑A ∪ ↑B ∪ ↑C := by
  rfl

lemma unionTriple_subset (hp : (A, B, C) ∈ V₀.powerset ×ˢ V₁.powerset ×ˢ V₂.powerset) :
    unionTriple (A, B, C) ⊆ ↑V₀ ∪ ↑V₁ ∪ ↑V₂ := by
  simp only [mem_product, mem_powerset] at hp
  obtain ⟨hA, hB, hC⟩ := hp
  grw [unionTriple_mk, hA, hB, hC]

lemma unionTriple_inter_fst (h₀₁ : Disjoint V₀ V₁) (h₀₂ : Disjoint V₀ V₂)
    (hp : (A, B, C) ∈ V₀.powerset ×ˢ V₁.powerset ×ˢ V₂.powerset) :
    unionTriple (A, B, C) ∩ ↑V₀ = ↑A := by
  simp only [mem_product, mem_powerset] at hp
  ext
  simp only [unionTriple_mk, Set.mem_inter_iff, Set.mem_union, mem_coe]
  grind [disjoint_left]

lemma unionTriple_inter_snd (h₀₁ : Disjoint V₀ V₁) (h₁₂ : Disjoint V₁ V₂)
    (hp : (A, B, C) ∈ V₀.powerset ×ˢ V₁.powerset ×ˢ V₂.powerset) :
    unionTriple (A, B, C) ∩ ↑V₁ = ↑B := by
  simp only [mem_product, mem_powerset] at hp
  ext
  simp only [unionTriple_mk, Set.mem_inter_iff, Set.mem_union, mem_coe]
  grind [disjoint_left]

lemma unionTriple_inter_thd (h₀₂ : Disjoint V₀ V₂) (h₁₂ : Disjoint V₁ V₂)
    (hp : (A, B, C) ∈ V₀.powerset ×ˢ V₁.powerset ×ˢ V₂.powerset) :
    unionTriple (A, B, C) ∩ ↑V₂ = ↑C := by
  simp only [mem_product, mem_powerset] at hp
  ext
  simp only [unionTriple_mk, Set.mem_inter_iff, Set.mem_union, mem_coe]
  grind [disjoint_left]

lemma ncard_unionTriple (h₀₁ : Disjoint V₀ V₁) (h₀₂ : Disjoint V₀ V₂) (h₁₂ : Disjoint V₁ V₂)
    (hp : (A, B, C) ∈ V₀.powerset ×ˢ V₁.powerset ×ˢ V₂.powerset) :
    (unionTriple (A, B, C)).ncard = #A + #B + #C := by
  simp only [mem_product, mem_powerset] at hp
  obtain ⟨hA, hB, hC⟩ := hp
  rw [unionTriple_mk, Set.ncard_union_eq (Set.disjoint_union_left.2
    ⟨disjoint_coe.2 (h₀₂.mono hA hC), disjoint_coe.2 (h₁₂.mono hB hC)⟩),
    Set.ncard_union_eq (disjoint_coe.2 (h₀₁.mono hA hB))]
  simp

private lemma unionTriple_subset_unionTriple_iff (h₀₁ : Disjoint V₀ V₁) (h₀₂ : Disjoint V₀ V₂)
    (h₁₂ : Disjoint V₁ V₂) (hp : (A, B, C) ∈ V₀.powerset ×ˢ V₁.powerset ×ˢ V₂.powerset)
    (hq : (A', B', C') ∈ V₀.powerset ×ˢ V₁.powerset ×ˢ V₂.powerset) :
    unionTriple (A, B, C) ⊆ unionTriple (A', B', C') ↔ A ⊆ A' ∧ B ⊆ B' ∧ C ⊆ C' := by
  constructor
  · intro hpq
    refine ⟨?_, ?_, ?_⟩
    · rw [← coe_subset, ← unionTriple_inter_fst h₀₁ h₀₂ hp, ← unionTriple_inter_fst h₀₁ h₀₂ hq]
      exact Set.inter_subset_inter_left _ hpq
    · rw [← coe_subset, ← unionTriple_inter_snd h₀₁ h₁₂ hp, ← unionTriple_inter_snd h₀₁ h₁₂ hq]
      exact Set.inter_subset_inter_left _ hpq
    · rw [← coe_subset, ← unionTriple_inter_thd h₀₂ h₁₂ hp, ← unionTriple_inter_thd h₀₂ h₁₂ hq]
      exact Set.inter_subset_inter_left _ hpq
  · rintro ⟨h₁, h₂, h₃⟩
    exact Set.union_subset_union (Set.union_subset_union (coe_subset.2 h₁) (coe_subset.2 h₂))
      (coe_subset.2 h₃)

private lemma injOn_unionTriple (h₀₁ : Disjoint V₀ V₁) (h₀₂ : Disjoint V₀ V₂)
    (h₁₂ : Disjoint V₁ V₂) : Set.InjOn unionTriple
      (↑(V₀.powerset ×ˢ V₁.powerset ×ˢ V₂.powerset) : Set (Finset α × Finset α × Finset α)) := by
  rintro ⟨A, B, C⟩ hp ⟨A', B', C'⟩ hq hpq
  obtain ⟨h₁, h₂, h₃⟩ := (unionTriple_subset_unionTriple_iff h₀₁ h₀₂ h₁₂ hp hq).1 hpq.le
  obtain ⟨h₁', h₂', h₃'⟩ := (unionTriple_subset_unionTriple_iff h₀₁ h₀₂ h₁₂ hq hp).1 hpq.ge
  rw [Subset.antisymm h₁ h₁', Subset.antisymm h₂ h₂', Subset.antisymm h₃ h₃']

variable {a b a' b' : α} {p : Finset α × α × α}

/-- The set `A ∪ {a, b}` of a triple `(A, a, b)`. -/
def edgeOfTriple : Finset α × α × α → Set α :=
  fun (A, a, b) ↦ unionTriple (A, {a}, {b})

@[simp]
lemma edgeOfTriple_mk : edgeOfTriple (A, a, b) = unionTriple (A, {a}, {b}) := by
  rfl

lemma edgeOfTriple_mem (hp : (A, a, b) ∈ V₀.powerset ×ˢ V₁ ×ˢ V₂) :
    (A, {a}, {b}) ∈ V₀.powerset ×ˢ V₁.powerset ×ˢ V₂.powerset := by
  simp only [mem_product, mem_powerset, singleton_subset_iff] at hp ⊢
  exact hp

private lemma injOn_edgeOfTriple (h₀₁ : Disjoint V₀ V₁) (h₀₂ : Disjoint V₀ V₂)
    (h₁₂ : Disjoint V₁ V₂) :
    Set.InjOn edgeOfTriple (↑(V₀.powerset ×ˢ V₁ ×ˢ V₂) : Set (Finset α × α × α)) := by
  rintro ⟨A, a, b⟩ hp ⟨A', a', b'⟩ hq hpq
  simpa using injOn_unionTriple h₀₁ h₀₂ h₁₂ (edgeOfTriple_mem hp) (edgeOfTriple_mem hq) hpq

open Classical in
/-- The edges `e` of `H` as triples `(e ∩ V₀, a, b)`, where `e ∩ V₁ = {a}` and `e ∩ V₂ = {b}`. -/
noncomputable def edgeTriples (H : Hypergraph α) (V₀ V₁ V₂ : Finset α) :
    Finset (Finset α × α × α) :=
  {p ∈ V₀.powerset ×ˢ V₁ ×ˢ V₂ | edgeOfTriple p ∈ E(H)}

private lemma mem_edgeTriples :
    p ∈ H.edgeTriples V₀ V₁ V₂ ↔ p ∈ V₀.powerset ×ˢ V₁ ×ˢ V₂ ∧ edgeOfTriple p ∈ E(H) := by
  simp [edgeTriples]

lemma mem_of_mem_edgeTriples (hp : p ∈ H.edgeTriples V₀ V₁ V₂) :
    p ∈ V₀.powerset ×ˢ V₁ ×ˢ V₂ := by
  rw [mem_edgeTriples] at hp
  tauto

lemma edgeOfTriple_mem_of_mem_edgeTriples (hp : p ∈ H.edgeTriples V₀ V₁ V₂) :
    edgeOfTriple p ∈ E(H) := by
  rw [mem_edgeTriples] at hp
  tauto

private lemma image_edgeOfTriple_edgeTriples (hV : V(H) = ↑V₀ ∪ ↑V₁ ∪ ↑V₂)
    (hr : ∀ e ∈ E(H), (e ∩ ↑V₁).ncard = 1 ∧ (e ∩ ↑V₂).ncard = 1) :
    edgeOfTriple '' ↑(H.edgeTriples V₀ V₁ V₂) = E(H) := by
  classical
  ext e
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact edgeOfTriple_mem_of_mem_edgeTriples hp
  intro he
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (hr e he).imp Set.ncard_eq_one.1 Set.ncard_eq_one.1
  have he' : edgeOfTriple ({x ∈ V₀ | x ∈ e}, a, b) = e := by
    have := hV ▸ he.subset_vertexSet
    ext
    simp only [edgeOfTriple_mk, unionTriple_mk, coe_filter, coe_singleton]
    grind
  refine ⟨_, mem_edgeTriples.2 ⟨?_, he'.symm ▸ he⟩, he'⟩
  simp only [mem_product, mem_powerset, filter_subset, true_and]
  exact ⟨Set.singleton_subset_iff.1 (ha.ge.trans Set.inter_subset_right),
    Set.singleton_subset_iff.1 (hb.ge.trans Set.inter_subset_right)⟩

private lemma forall_mem_edgeTriples_iff (hV : V(H) = ↑V₀ ∪ ↑V₁ ∪ ↑V₂)
    (hr : ∀ e ∈ E(H), (e ∩ ↑V₁).ncard = 1 ∧ (e ∩ ↑V₂).ncard = 1) {P : Set α → Prop} :
    (∀ A a b, (A, a, b) ∈ H.edgeTriples V₀ V₁ V₂ → P (edgeOfTriple (A, a, b))) ↔
      ∀ e ∈ E(H), P e := by
  rw [← image_edgeOfTriple_edgeTriples hV hr, Set.forall_mem_image]
  simp

lemma nonempty_edgeTriples (hV : V(H) = ↑V₀ ∪ ↑V₁ ∪ ↑V₂)
    (hr : ∀ e ∈ E(H), (e ∩ ↑V₁).ncard = 1 ∧ (e ∩ ↑V₂).ncard = 1) (hH : E(H).Nonempty) :
    (H.edgeTriples V₀ V₁ V₂).Nonempty := by
  rwa [← image_edgeOfTriple_edgeTriples hV hr, Set.image_nonempty, coe_nonempty] at hH

private lemma injOn_edgeOfTriple_edgeTriples (h₀₁ : Disjoint V₀ V₁) (h₀₂ : Disjoint V₀ V₂)
    (h₁₂ : Disjoint V₁ V₂) :
    Set.InjOn edgeOfTriple (H.edgeTriples V₀ V₁ V₂ : Set (Finset α × α × α)) :=
  (injOn_edgeOfTriple h₀₁ h₀₂ h₁₂).mono fun _ ↦ mem_of_mem_edgeTriples

/-- The number of edges of `H` is the number of triples in `H.edgeTriples V₀ V₁ V₂`. -/
lemma card_edgeTriples (hV : V(H) = ↑V₀ ∪ ↑V₁ ∪ ↑V₂) (h₀₁ : Disjoint V₀ V₁)
    (h₀₂ : Disjoint V₀ V₂) (h₁₂ : Disjoint V₁ V₂)
    (hr : ∀ e ∈ E(H), (e ∩ ↑V₁).ncard = 1 ∧ (e ∩ ↑V₂).ncard = 1) :
    #(H.edgeTriples V₀ V₁ V₂) = E(H).ncard := by
  rw [← image_edgeOfTriple_edgeTriples hV hr,
    (injOn_edgeOfTriple_edgeTriples h₀₁ h₀₂ h₁₂).ncard_image, Set.ncard_coe_finset]

/-- The degree of `T₀ ∪ T₁ ∪ T₂` in `H` is the number of triples `(A, a, b)` in
`H.edgeTriples V₀ V₁ V₂` with `T₀ ⊆ A`, `T₁ ⊆ {a}` and `T₂ ⊆ {b}`. -/
lemma card_filter_edgeTriples [DecidableEq α] (hV : V(H) = ↑V₀ ∪ ↑V₁ ∪ ↑V₂)
    (h₀₁ : Disjoint V₀ V₁) (h₀₂ : Disjoint V₀ V₂) (h₁₂ : Disjoint V₁ V₂)
    (hr : ∀ e ∈ E(H), (e ∩ ↑V₁).ncard = 1 ∧ (e ∩ ↑V₂).ncard = 1)
    (hT : (T₀, T₁, T₂) ∈ V₀.powerset ×ˢ V₁.powerset ×ˢ V₂.powerset) :
    #((H.edgeTriples V₀ V₁ V₂).filter fun (A, a, b) ↦ T₀ ⊆ A ∧ T₁ ⊆ {a} ∧ T₂ ⊆ {b}) =
      {e ∈ E(H) | unionTriple (T₀, T₁, T₂) ⊆ e}.ncard := by
  classical
  rw [← image_edgeOfTriple_edgeTriples hV hr,
    ncard_sep_image (injOn_edgeOfTriple_edgeTriples h₀₁ h₀₂ h₁₂)]
  congr 1
  apply filter_congr
  rintro ⟨A, a, b⟩ hp
  rw [edgeOfTriple_mk, unionTriple_subset_unionTriple_iff h₀₁ h₀₂ h₁₂ hT
    (edgeOfTriple_mem (mem_of_mem_edgeTriples hp))]

/-- A triple `(I, J₁, J₂)` with `I ⊆ V₀` is independent in `H.edgeTriples V₀ V₁ V₂` if and only if
no edge of `H` is disjoint from `I` and meets `V₁` inside `J₁` and `V₂` inside `J₂`. -/
lemma forall_edgeTriples_not_iff (hV : V(H) = ↑V₀ ∪ ↑V₁ ∪ ↑V₂) (h₀₁ : Disjoint V₀ V₁)
    (h₀₂ : Disjoint V₀ V₂) (h₁₂ : Disjoint V₁ V₂)
    (hr : ∀ e ∈ E(H), (e ∩ ↑V₁).ncard = 1 ∧ (e ∩ ↑V₂).ncard = 1) (hI : I ⊆ V₀) :
    (∀ e₀ a b, (e₀, a, b) ∈ H.edgeTriples V₀ V₁ V₂ → ¬(Disjoint e₀ I ∧ a ∈ J₁ ∧ b ∈ J₂)) ↔
      ∀ e ∈ E(H), ¬(Disjoint e ↑I ∧ e ∩ ↑V₁ ⊆ ↑J₁ ∧ e ∩ ↑V₂ ⊆ ↑J₂) := by
  rw [← forall_mem_edgeTriples_iff hV hr]
  apply forall₃_congr
  intro e₀ a b
  apply imp_congr_right
  intro hp
  have hp' := edgeOfTriple_mem (mem_of_mem_edgeTriples hp)
  rw [edgeOfTriple_mk, unionTriple_inter_snd h₀₁ h₁₂ hp', unionTriple_inter_thd h₀₂ h₁₂ hp']
  simp only [mem_product, mem_powerset, singleton_subset_iff] at hp'
  simp only [unionTriple_mk, Set.disjoint_union_left, coe_singleton, Set.disjoint_singleton_left,
    disjoint_coe, Set.singleton_subset_iff, mem_coe]
  grind [disjoint_left]

end Triple

end Hypergraph
