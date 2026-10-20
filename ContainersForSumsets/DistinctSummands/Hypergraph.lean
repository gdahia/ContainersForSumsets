/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset

/-!
# The hypergraph of sums of two sets

For finite subsets $S$, $X_1$ and $X_2$ of an abelian group, `sumEdges S X₁ X₂` is the hypergraph
with one edge $(\{a + b\}, a, b)$ for every $a \in X_1$ and $b \in X_2$ with $a + b \notin S$. A
triple $(I, A, B)$ with $A + B \subseteq I$ is independent in it. This file bounds its degrees from
above, and deduces the degree condition of the container lemma for hypergraphs with two uniform
parts.

## Main results

* `DistinctSummands.card_sumEdges`: the number of edges is the number of pairs in
  $X_1 \times X_2$ with sum outside $S$.
* `DistinctSummands.card_filter_subset_le_weight`: the degree condition of the container lemma
  for hypergraphs with two uniform parts with $r_0 = 1$, when $|X_1| |X_2| \le R e(H)$, one of
  $X_1$ and $X_2$ has at least $q$ elements, both have at least $b$, and $q \le b^2$.
-/

public section

open Finset
open scoped Pointwise

namespace DistinctSummands

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {S X₁ X₂ Y₁ Y₂ I A B T₀ T₁ T₂ : Finset G}
  {e : Finset G × G × G} {e₀ : Finset G} {a b : G}

/-- The hypergraph of sums of two sets: its edges are the triples $(\{a + b\}, a, b)$ for
$a \in X_1$ and $b \in X_2$ with $a + b \notin S$. -/
def sumEdges (S X₁ X₂ : Finset G) : Finset (Finset G × G × G) :=
  ((X₁ ×ˢ X₂).filter fun (a, b) ↦ a + b ∉ S).image fun (a, b) ↦ ({a + b}, a, b)

/-- The edges are the triples $(\{a + b\}, a, b)$ for $a \in X_1$ and $b \in X_2$ with
$a + b \notin S$. -/
lemma mem_sumEdges :
    e ∈ sumEdges S X₁ X₂ ↔ ∃ a ∈ X₁, ∃ b ∈ X₂, a + b ∉ S ∧ e = ({a + b}, a, b) := by
  simp only [sumEdges, mem_image, mem_filter, mem_product, Prod.exists]
  grind

/-- The number of edges is the number of pairs in $X_1 \times X_2$ with sum outside $S$. -/
lemma card_sumEdges (S X₁ X₂ : Finset G) :
    #(sumEdges S X₁ X₂) = #((X₁ ×ˢ X₂).filter fun (a, b) ↦ a + b ∉ S) :=
  card_image_of_injective _ fun _ _ h ↦ by grind

/-- The first side of an edge lies in $(Y_1 + Y_2) \setminus S$, and the two other vertices lie in
$X_1$ and in $X_2$. -/
lemma subset_of_mem_sumEdges (hX₁ : X₁ ⊆ Y₁) (hX₂ : X₂ ⊆ Y₂) (he : (e₀, a, b) ∈ sumEdges S X₁ X₂) :
    e₀ ⊆ (Y₁ + Y₂) \ S ∧ a ∈ X₁ ∧ b ∈ X₂ := by
  obtain ⟨x, hx, y, hy, hxy, ⟨⟩⟩ := mem_sumEdges.1 he
  simp [hx, hy, hxy, add_mem_add (hX₁ hx) (hX₂ hy)]

/-- The first side of an edge has one element. -/
lemma card_fst_of_mem_sumEdges (he : (e₀, a, b) ∈ sumEdges S X₁ X₂) : #e₀ ≤ 1 := by
  obtain ⟨x, -, y, -, -, ⟨⟩⟩ := mem_sumEdges.1 he
  simp

/-- If $A + B \subseteq I$ then $(I, A, B)$ is independent in the hypergraph of sums. -/
lemma not_disjoint_and_mem_of_mem_sumEdges (hAB : A + B ⊆ I)
    (he : (e₀, a, b) ∈ sumEdges S X₁ X₂) : ¬(Disjoint e₀ I ∧ a ∈ A ∧ b ∈ B) := by
  obtain ⟨x, -, y, -, -, ⟨⟩⟩ := mem_sumEdges.1 he
  rintro ⟨h, ha, hb⟩
  exact disjoint_singleton_left.1 h (hAB (add_mem_add ha hb))

/-- A triple $(T_0, T_1, T_2)$ with $T_1$ nonempty has degree at most $|X_2|$. -/
lemma card_filter_subset_le_card_right (hT : T₁.Nonempty) :
    #((sumEdges S X₁ X₂).filter fun (e₀, a, b) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ {a} ∧ T₂ ⊆ {b}) ≤ #X₂ := by
  obtain ⟨a, ha⟩ := hT
  refine (card_le_card ?_).trans (card_image_le (f := fun b ↦ ({a + b}, a, b)))
  rintro ⟨e₀, x, b⟩ he
  obtain ⟨he, -, h₁, -⟩ := mem_filter.1 he
  obtain ⟨x', -, y, hb, -, ⟨⟩⟩ := mem_sumEdges.1 he
  rw [mem_singleton.1 (h₁ ha)]
  exact mem_image_of_mem _ hb

/-- A triple $(T_0, T_1, T_2)$ with $T_2$ nonempty has degree at most $|X_1|$. -/
lemma card_filter_subset_le_card_left (hT : T₂.Nonempty) :
    #((sumEdges S X₁ X₂).filter fun (e₀, a, b) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ {a} ∧ T₂ ⊆ {b}) ≤ #X₁ := by
  obtain ⟨b, hb⟩ := hT
  refine (card_le_card ?_).trans (card_image_le (f := fun a ↦ ({a + b}, a, b)))
  rintro ⟨e₀, a, y⟩ he
  obtain ⟨he, -, -, h₂⟩ := mem_filter.1 he
  obtain ⟨x, ha, y', -, -, ⟨⟩⟩ := mem_sumEdges.1 he
  rw [mem_singleton.1 (h₂ hb)]
  exact mem_image_of_mem _ ha

/-- A triple $(T_0, T_1, T_2)$ with $T_0$ nonempty has degree at most $|X_1|$ and at most
$|X_2|$. -/
lemma card_filter_subset_le_card_of_nonempty (hT : T₀.Nonempty) :
    #((sumEdges S X₁ X₂).filter fun (e₀, a, b) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ {a} ∧ T₂ ⊆ {b}) ≤ #X₁ ∧
      #((sumEdges S X₁ X₂).filter fun (e₀, a, b) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ {a} ∧ T₂ ⊆ {b}) ≤ #X₂ := by
  obtain ⟨c, hc⟩ := hT
  refine ⟨(card_le_card ?_).trans (card_image_le (f := fun a ↦ ({c}, a, c - a))),
    (card_le_card ?_).trans (card_image_le (f := fun b ↦ ({c}, c - b, b)))⟩
  all_goals
    rintro ⟨e₀, a, b⟩ he
    obtain ⟨he, h₀, -⟩ := mem_filter.1 he
    obtain ⟨x, ha, y, hb, -, ⟨⟩⟩ := mem_sumEdges.1 he
    rw [mem_singleton.1 (h₀ hc)]
  · exact mem_image.2 ⟨a, ha, by simp⟩
  · exact mem_image.2 ⟨b, hb, by simp⟩

/-- A triple $(T_0, T_1, T_2)$ with at least two elements in total, and at most one in each set,
has degree at most $1$. -/
lemma card_filter_subset_le_one (hT : 2 ≤ #T₀ + #T₁ + #T₂) (hT₀ : #T₀ ≤ 1) (hT₁ : #T₁ ≤ 1)
    (hT₂ : #T₂ ≤ 1) :
    #((sumEdges S X₁ X₂).filter fun (e₀, a, b) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ {a} ∧ T₂ ⊆ {b}) ≤ 1 := by
  rw [card_le_one]
  simp only [mem_filter, and_imp, Prod.forall]
  intro e₀ x y he h₀ h₁ h₂ e₀' x' y' he' h₀' h₁' h₂'
  obtain ⟨a, -, b, -, -, ⟨⟩⟩ := mem_sumEdges.1 he
  obtain ⟨a', -, b', -, -, ⟨⟩⟩ := mem_sumEdges.1 he'
  simp only [subset_singleton_iff'] at h₀ h₁ h₂ h₀' h₁' h₂'
  obtain ⟨⟨x, hx⟩, y, hy⟩ | ⟨⟨x, hx⟩, y, hy⟩ | ⟨⟨x, hx⟩, y, hy⟩ :
      T₁.Nonempty ∧ T₂.Nonempty ∨ T₀.Nonempty ∧ T₁.Nonempty ∨ T₀.Nonempty ∧ T₂.Nonempty := by
    simp only [← card_pos]
    grind
  all_goals grind [add_left_cancel_iff, add_right_cancel_iff]

/-- A triple $(T_0, T_1, T_2)$ in which one of the sets has at least two elements has degree
$0$. -/
lemma filter_subset_eq_empty (hT : 2 ≤ #T₀ ∨ 2 ≤ #T₁ ∨ 2 ≤ #T₂) :
    ((sumEdges S X₁ X₂).filter fun (e₀, a, b) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ {a} ∧ T₂ ⊆ {b}) = ∅ := by
  rw [filter_eq_empty_iff]
  rintro ⟨e₀, a, b⟩ he ⟨h₀, h₁, h₂⟩
  grind [card_fst_of_mem_sumEdges he, card_le_card h₀, card_le_card h₁, card_le_card h₂,
    card_singleton]

/-- The degree condition in terms of real numbers for a triple $(T_0, T_1, T_2)$ with one
element: `t₀`, `t₁` and `t₂` are the sizes of the three sets and `p` says that $T_0$ is
nonempty. -/
private lemma le_weight_of_add_eq_one {R q m v₁ v₂ h b d : ℝ} {t₀ t₁ t₂ : ℕ} {p : Prop}
    [Decidable p] (hp : p ↔ 0 < t₀) (hE : v₁ * v₂ ≤ R * h) (hq : 0 < q)
    (hqv : q ≤ v₁ ∨ q ≤ v₂) (hm : 0 < m) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (ht : t₀ + t₁ + t₂ = 1) (h₀ : 0 < t₀ → d ≤ v₁ ∧ d ≤ v₂) (h₁ : 0 < t₁ → d ≤ v₂)
    (h₂ : 0 < t₂ → d ≤ v₁) :
    d ≤ R * b ^ (t₀ + t₁ + t₂ - 1) / (m ^ t₀ * v₁ ^ t₁ * v₂ ^ t₂) * h *
      if p then m / q else 1 := by
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ :
    t₀ = 1 ∧ t₁ = 0 ∧ t₂ = 0 ∨ t₀ = 0 ∧ t₁ = 1 ∧ t₂ = 0 ∨ t₀ = 0 ∧ t₁ = 0 ∧ t₂ = 1 := by grind
  · obtain ⟨hd₁, hd₂⟩ := h₀ one_pos
    simp only [ite_eq_left (hp.2 one_pos), Nat.reduceAdd, Nat.reduceSub, pow_zero]
    field_simp
    obtain h | h := hqv
    · nlinarith
    · nlinarith
  · simp only [ite_eq_right (hp.not.2 (lt_irrefl 0)), Nat.reduceAdd, Nat.reduceSub, pow_zero]
    field_simp
    nlinarith [h₁ one_pos]
  · simp only [ite_eq_right (hp.not.2 (lt_irrefl 0)), Nat.reduceAdd, Nat.reduceSub, pow_zero]
    field_simp
    nlinarith [h₂ one_pos]

/-- The degree condition in terms of real numbers for a triple $(T_0, T_1, T_2)$ with at least
two elements and degree at most $1$. -/
private lemma one_le_weight {R q m v₁ v₂ h b : ℝ} {t₀ t₁ t₂ : ℕ} {p : Prop} [Decidable p]
    (hp : p ↔ 0 < t₀) (hE : v₁ * v₂ ≤ R * h) (hq : 0 < q) (hm : 0 < m) (hb : 1 ≤ b)
    (hb₁ : b ≤ v₁) (hb₂ : b ≤ v₂) (hqb : q ≤ b ^ 2) (ht : 2 ≤ t₀ + t₁ + t₂) (ht₀ : t₀ ≤ 1)
    (ht₁ : t₁ ≤ 1) (ht₂ : t₂ ≤ 1) :
    1 ≤ R * b ^ (t₀ + t₁ + t₂ - 1) / (m ^ t₀ * v₁ ^ t₁ * v₂ ^ t₂) * h *
      if p then m / q else 1 := by
  have hb₀ : 0 < b := by linarith
  have hv₁ : 0 < v₁ := by linarith
  have hv₂ : 0 < v₂ := by linarith
  have hE' : 0 ≤ R * h - v₁ * v₂ := sub_nonneg.2 hE
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ :
    t₀ = 0 ∧ t₁ = 1 ∧ t₂ = 1 ∨ t₀ = 1 ∧ t₁ = 1 ∧ t₂ = 0 ∨ t₀ = 1 ∧ t₁ = 0 ∧ t₂ = 1 ∨
      t₀ = 1 ∧ t₁ = 1 ∧ t₂ = 1 := by grind
  · simp only [ite_eq_right (hp.not.2 (lt_irrefl 0)), Nat.reduceAdd, Nat.reduceSub]
    field_simp
    nlinarith [mul_nonneg ((mul_pos hv₁ hv₂).le.trans hE) (sub_nonneg.2 hb)]
  · simp only [ite_eq_left (hp.2 one_pos), Nat.reduceAdd, Nat.reduceSub]
    field_simp
    nlinarith [mul_nonneg hE' hb₀.le, mul_nonneg (mul_pos hv₁ hb₀).le (sub_nonneg.2 hb₂)]
  · simp only [ite_eq_left (hp.2 one_pos), Nat.reduceAdd, Nat.reduceSub]
    field_simp
    nlinarith [mul_nonneg hE' hb₀.le, mul_nonneg (mul_pos hv₂ hb₀).le (sub_nonneg.2 hb₁)]
  · simp only [ite_eq_left (hp.2 one_pos), Nat.reduceAdd, Nat.reduceSub]
    field_simp
    nlinarith [mul_nonneg hE' (sq_nonneg b), mul_nonneg (mul_pos hv₁ hv₂).le (sub_nonneg.2 hqb)]

/-- The degree condition of the container lemma for hypergraphs with two uniform parts, for the
hypergraph of sums. -/
lemma card_filter_subset_le_weight {b m : ℕ} {R q : ℝ} (hR : 0 < R) (hq : 0 < q)
    (hE : (#X₁ : ℝ) * #X₂ ≤ R * #(sumEdges S X₁ X₂)) (hqX : q ≤ #X₁ ∨ q ≤ #X₂) (hm : 0 < m)
    (hb : 0 < b) (hb₁ : b ≤ #X₁) (hb₂ : b ≤ #X₂) (hqb : q ≤ (b : ℝ) ^ 2) (T₀ T₁ T₂ : Finset G)
    (hT : T₀.Nonempty ∨ T₁.Nonempty ∨ T₂.Nonempty) :
    (#((sumEdges S X₁ X₂).filter fun (e₀, a, b) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ {a} ∧ T₂ ⊆ {b}) : ℝ) ≤
      R * b ^ (#T₀ + #T₁ + #T₂ - 1) / (m ^ #T₀ * #X₁ ^ #T₁ * #X₂ ^ #T₂) *
        #(sumEdges S X₁ X₂) * if T₀.Nonempty then m / q else 1 := by
  by_cases h : 2 ≤ #T₀ ∨ 2 ≤ #T₁ ∨ 2 ≤ #T₂
  · rw [filter_subset_eq_empty h, card_empty, Nat.cast_zero]
    positivity
  simp only [← card_pos] at hT
  by_cases h₁ : #T₀ + #T₁ + #T₂ = 1
  · exact le_weight_of_add_eq_one card_pos.symm hE hq hqX (Nat.cast_pos.2 hm)
      (Nat.cast_pos.2 (hb.trans_le hb₁)) (Nat.cast_pos.2 (hb.trans_le hb₂)) h₁
      (fun h ↦ mod_cast card_filter_subset_le_card_of_nonempty (card_pos.1 h))
      (fun h ↦ mod_cast card_filter_subset_le_card_right (card_pos.1 h))
      (fun h ↦ mod_cast card_filter_subset_le_card_left (card_pos.1 h))
  · refine (Nat.cast_le.2 (card_filter_subset_le_one (by grind) (by grind) (by grind)
      (by grind))).trans ?_
    rw [Nat.cast_one]
    exact one_le_weight card_pos.symm hE hq (Nat.cast_pos.2 hm) (Nat.one_le_cast.2 hb)
      (Nat.cast_le.2 hb₁) (Nat.cast_le.2 hb₂) hqb (by grind) (by grind) (by grind) (by grind)

end DistinctSummands
