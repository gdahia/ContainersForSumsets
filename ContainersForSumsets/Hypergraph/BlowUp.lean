/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sum

/-!
# The blow-up of a hypergraph with two uniform parts

Let $H$ be a hypergraph on $V_0 \cup V_1 \cup V_2$ whose edges are triples $(e_0, a, c)$ with
$e_0 \subseteq V_0$, $a \in V_1$ and $c \in V_2$. Its blow-up replaces every vertex of $V_1$ by
$|V_2|$ copies and every vertex of $V_2$ by $|V_1|$ copies, so that both parts have
$|V_1| |V_2|$ vertices, and puts them in one part. The copies of $a \in V_1$ are the vertices
`inl (a, i)` with $i \in V_2$, and the copies of $c \in V_2$ are the vertices `inr (j, c)` with
$j \in V_1$. An edge $(e_0, a, c)$ of $H$ becomes the edges `(e₀, {inl (a, i), inr (j, c)})`.

## Main definitions

* `AsymmetricContainers.blowUp V₁ V₂ H`: the blow-up of $H$.
* `AsymmetricContainers.blowDown₁ V₁ V₂ W` and `AsymmetricContainers.blowDown₂ V₁ V₂ W`: the
  vertices of $V_1$ and of $V_2$ all of whose copies lie in $W$.

## Main results

* `AsymmetricContainers.card_blowUp`: the blow-up has $|H| |V_1| |V_2|$ edges.
* `AsymmetricContainers.card_filter_blowUp_le`: the degrees of the blow-up in terms of those of
  $H$.
* `AsymmetricContainers.card_blowDown_le`: the sets `blowDown₁ V₁ V₂ W` and `blowDown₂ V₁ V₂ W`
  have at most $|W|$ copies in total.
-/

public section

open Finset

namespace AsymmetricContainers

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  {V₀ T₀ I e₀ : Finset α} {V₁ J₁ : Finset β} {V₂ J₂ : Finset γ} {H : Finset (Finset α × β × γ)}
  {T W e₁ : Finset (β × γ ⊕ β × γ)}

/-- The blow-up of a hypergraph with two uniform parts: its edges are the pairs
`(e₀, {inl (a, i), inr (j, c)})` for $(e_0, a, c) \in H$, $j \in V_1$ and $i \in V_2$. -/
def blowUp (V₁ : Finset β) (V₂ : Finset γ) (H : Finset (Finset α × β × γ)) :
    Finset (Finset α × Finset (β × γ ⊕ β × γ)) :=
  (H ×ˢ V₁ ×ˢ V₂).image fun ((e₀, a, c), j, i) ↦ (e₀, {.inl (a, i), .inr (j, c)})

/-- The vertices of $V_1$ all of whose copies lie in $W$. -/
def blowDown₁ (V₁ : Finset β) (V₂ : Finset γ) (W : Finset (β × γ ⊕ β × γ)) : Finset β :=
  {a ∈ V₁ | ∀ i ∈ V₂, .inl (a, i) ∈ W}

/-- The vertices of $V_2$ all of whose copies lie in $W$. -/
def blowDown₂ (V₁ : Finset β) (V₂ : Finset γ) (W : Finset (β × γ ⊕ β × γ)) : Finset γ :=
  {c ∈ V₂ | ∀ j ∈ V₁, .inr (j, c) ∈ W}

/-- The edges of the blow-up are the pairs `(e₀, {inl (a, i), inr (j, c)})` for
$(e_0, a, c) \in H$, $j \in V_1$ and $i \in V_2$. -/
lemma mem_blowUp :
    (e₀, e₁) ∈ blowUp V₁ V₂ H ↔
      ∃ a c, (e₀, a, c) ∈ H ∧ ∃ j ∈ V₁, ∃ i ∈ V₂, e₁ = {.inl (a, i), .inr (j, c)} := by
  simp only [blowUp, mem_image, mem_product, Prod.exists, Prod.mk.injEq]
  grind

/-- A set of copies lies in `{inl x, inr y}` if and only if its copies of vertices of $V_1$ lie
in `{x}` and its copies of vertices of $V_2$ lie in `{y}`. -/
private lemma subset_pair_inl_inr {x y : β × γ} :
    T ⊆ {.inl x, .inr y} ↔ T.toLeft ⊆ {x} ∧ T.toRight ⊆ {y} := by
  simp [subset_iff]

/-- The blow-up has $|H| |V_1| |V_2|$ edges. -/
lemma card_blowUp (V₁ : Finset β) (V₂ : Finset γ) (H : Finset (Finset α × β × γ)) :
    #(blowUp V₁ V₂ H) = #H * (#V₁ * #V₂) := by
  rw [blowUp, card_image_of_injective, card_product, card_product]
  rintro ⟨⟨e₀, a, c⟩, j, i⟩ ⟨⟨e₀', a', c'⟩, j', i'⟩ h
  simp only [Prod.mk.injEq, ← coe_inj, coe_pair, Set.pair_eq_pair_iff] at h
  grind

/-- The two sides of an edge of the blow-up lie in $V_0$ and in the set of all copies. -/
lemma subset_of_mem_blowUp (hV : ∀ e₀ a c, (e₀, a, c) ∈ H → e₀ ⊆ V₀ ∧ a ∈ V₁ ∧ c ∈ V₂)
    (he : (e₀, e₁) ∈ blowUp V₁ V₂ H) : e₀ ⊆ V₀ ∧ e₁ ⊆ (V₁ ×ˢ V₂).disjSum (V₁ ×ˢ V₂) := by
  obtain ⟨a, c, hH, j, hj, i, hi, rfl⟩ := mem_blowUp.1 he
  simp [insert_subset_iff, hV e₀ a c hH, hj, hi]

/-- The first side of an edge of the blow-up has at most $r_0$ elements if this holds in $H$, and
the second side has two elements. -/
lemma card_of_mem_blowUp {r₀ : ℕ} (hr : ∀ e₀ a c, (e₀, a, c) ∈ H → #e₀ ≤ r₀)
    (he : (e₀, e₁) ∈ blowUp V₁ V₂ H) : #e₀ ≤ r₀ ∧ #e₁ = 2 := by
  obtain ⟨a, c, hH, j, -, i, -, rfl⟩ := mem_blowUp.1 he
  exact ⟨hr e₀ a c hH, card_pair (by simp)⟩

/-- If $(I, J_1, J_2)$ is independent in $H$, then $I$ and the set of copies of the vertices of
$J_1$ and $J_2$ are independent in the blow-up. -/
lemma not_disjoint_and_subset_of_mem_blowUp
    (hind : ∀ e₀ a c, (e₀, a, c) ∈ H → ¬(Disjoint e₀ I ∧ a ∈ J₁ ∧ c ∈ J₂))
    (he : (e₀, e₁) ∈ blowUp V₁ V₂ H) :
    ¬(Disjoint e₀ I ∧ e₁ ⊆ (J₁ ×ˢ V₂).disjSum (V₁ ×ˢ J₂)) := by
  obtain ⟨a, c, hH, j, -, i, -, rfl⟩ := mem_blowUp.1 he
  simp only [insert_subset_iff, singleton_subset_iff, inl_mem_disjSum, inr_mem_disjSum,
    mem_product]
  rintro ⟨h₀, ⟨h₁, -⟩, -, h₂⟩
  exact hind e₀ a c hH ⟨h₀, h₁, h₂⟩

/-- At most $|V|^{1 - |A|}$ elements $i$ of $V$ have $A \subseteq \{i\}$. -/
private lemma card_filter_subset_singleton_le {ι : Type*} [DecidableEq ι] (V A : Finset ι) :
    #{i ∈ V | A ⊆ {i}} ≤ #V ^ (1 - #A) := by
  obtain rfl | ⟨a, ha⟩ := A.eq_empty_or_nonempty
  · simp
  · rw [Nat.sub_eq_zero_of_le (card_pos.2 ⟨a, ha⟩), pow_zero, card_le_one]
    grind

/-- The degree of $(T_0, T)$ in the blow-up is at most the degree in $H$ of $T_0$ and of the
vertices that have a copy in $T$, times the number of ways to choose the copies. -/
lemma card_filter_blowUp_le (T₀ : Finset α) (T : Finset (β × γ ⊕ β × γ)) :
    #((blowUp V₁ V₂ H).filter fun (e₀, e₁) ↦ T₀ ⊆ e₀ ∧ T ⊆ e₁) ≤
      #(H.filter fun (e₀, a, c) ↦ T₀ ⊆ e₀ ∧ (T.toLeft.image fun (a', _) ↦ a') ⊆ {a} ∧
        (T.toRight.image fun (_, c') ↦ c') ⊆ {c}) *
        (#V₁ ^ (1 - #(T.toRight.image fun (j, _) ↦ j)) *
          #V₂ ^ (1 - #(T.toLeft.image fun (_, i) ↦ i))) := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (card_filter_subset_singleton_le V₁ _) (card_filter_subset_singleton_le V₂ _)))
  rw [← card_product, ← card_product, blowUp, filter_image]
  refine card_image_le.trans (card_le_card ?_)
  rintro ⟨⟨e₀, a, c⟩, j, i⟩ hp
  simp only [mem_filter, mem_product, subset_iff, mem_image, mem_singleton, mem_toLeft,
    mem_toRight, Prod.exists] at hp ⊢
  grind

/-- A set with two copies of vertices of $V_1$, or two copies of vertices of $V_2$, has degree
$0$ in the blow-up. -/
lemma filter_blowUp_eq_empty (T₀ : Finset α) (hT : 2 ≤ #T.toLeft ∨ 2 ≤ #T.toRight) :
    ((blowUp V₁ V₂ H).filter fun (e₀, e₁) ↦ T₀ ⊆ e₀ ∧ T ⊆ e₁) = ∅ := by
  rw [filter_eq_empty_iff]
  rintro ⟨e₀, e₁⟩ he ⟨-, h⟩
  obtain ⟨a, c, -, j, -, i, -, rfl⟩ := mem_blowUp.1 he
  obtain ⟨h₁, h₂⟩ := subset_pair_inl_inr.1 h
  grind [card_le_card h₁, card_le_card h₂, card_singleton]

/-- The set `blowDown₁ V₁ V₂ W` lies in $V_1$. -/
lemma blowDown₁_subset : blowDown₁ V₁ V₂ W ⊆ V₁ :=
  filter_subset _ _

/-- The set `blowDown₂ V₁ V₂ W` lies in $V_2$. -/
lemma blowDown₂_subset : blowDown₂ V₁ V₂ W ⊆ V₂ :=
  filter_subset _ _

/-- If all copies of the vertices of $J_1 \subseteq V_1$ and of $J_2 \subseteq V_2$ lie in $W$,
then $J_1$ and $J_2$ lie in `blowDown₁ V₁ V₂ W` and in `blowDown₂ V₁ V₂ W`. -/
lemma subset_blowDown (hJ₁ : J₁ ⊆ V₁) (hJ₂ : J₂ ⊆ V₂)
    (hW : (J₁ ×ˢ V₂).disjSum (V₁ ×ˢ J₂) ⊆ W) :
    J₁ ⊆ blowDown₁ V₁ V₂ W ∧ J₂ ⊆ blowDown₂ V₁ V₂ W := by
  simp only [blowDown₁, blowDown₂, subset_iff, mem_filter, Sum.forall, inl_mem_disjSum,
    inr_mem_disjSum, mem_product, Prod.forall] at hW ⊢
  grind

/-- The sets `blowDown₁ V₁ V₂ W` and `blowDown₂ V₁ V₂ W` have at most $|W|$ copies in total. -/
lemma card_blowDown_le (V₁ : Finset β) (V₂ : Finset γ) (W : Finset (β × γ ⊕ β × γ)) :
    #(blowDown₁ V₁ V₂ W) * #V₂ + #V₁ * #(blowDown₂ V₁ V₂ W) ≤ #W := by
  rw [← card_product, ← card_product, ← card_disjSum]
  refine card_le_card (disjSum_subset.2 ⟨?_, ?_⟩) <;> rintro ⟨a, c⟩ hp <;>
    simp only [blowDown₁, blowDown₂, mem_product, mem_filter, mem_toLeft, mem_toRight] at hp ⊢ <;>
    grind

end AsymmetricContainers
