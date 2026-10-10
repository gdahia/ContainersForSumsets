/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The hypergraph of sums

For finite subsets `A` and `B` of an abelian group, `sumEdges A B` is the hypergraph with one
edge `({a + b}, {a, b})` for every two distinct elements `a, b` of `B` with `a + b ∉ A`. A pair
`(I, J)` with `J + J ⊆ I` is independent in it. This file bounds its number of edges from below
and its degrees from above, and deduces the degree condition of the asymmetric container lemma.

## Main results

* `card_filter_product_le`: the number of ordered pairs of elements of `B` with sum outside `A`
  is at most `2 * #(sumEdges A B) + #B`.
* `card_filter_subset_le_weight`: the degree condition of the asymmetric container lemma with
  `r₀ = 1` and `r₁ = 2`, when `#B ^ 2 ≤ R * #(sumEdges A B)`, `q ≤ #B` and `q ≤ b ^ 2`.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace SumsetContainers

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A B Y I J T₀ T₁ : Finset G}
  {e : Finset G × Finset G} {a a' c : G}

/-- The hypergraph of sums: its edges are the pairs `({a + b}, {a, b})` for distinct elements
`a, b` of `B` with `a + b ∉ A`. -/
def sumEdges (A B : Finset G) : Finset (Finset G × Finset G) :=
  {p ∈ B.offDiag | p.1 + p.2 ∉ A}.image fun p ↦ ({p.1 + p.2}, {p.1, p.2})

lemma mem_sumEdges :
    e ∈ sumEdges A B ↔ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ a + b ∉ A ∧ e = ({a + b}, {a, b}) := by
  simp only [sumEdges, mem_image, mem_filter, mem_offDiag, Prod.exists]
  grind

/-- An edge containing `a` on the second side is `({a + b}, {a, b})` for some `b ∈ B`. -/
lemma exists_eq_of_mem_snd (he : e ∈ sumEdges A B) (ha : a ∈ e.2) :
    ∃ b ∈ B, a ≠ b ∧ e = ({a + b}, {a, b}) := by
  obtain ⟨x, hx, y, hy, hxy, -, rfl⟩ := mem_sumEdges.1 he
  obtain rfl | rfl : a = x ∨ a = y := by simpa using ha
  · exact ⟨y, hy, hxy, rfl⟩
  · exact ⟨x, hx, hxy.symm, by rw [add_comm, pair_comm]⟩

/-- An edge containing `c` on the first side and `a` on the second is `({c}, {a, c - a})`. -/
lemma eq_of_mem_fst_of_mem_snd (he : e ∈ sumEdges A B) (hc : c ∈ e.1) (ha : a ∈ e.2) :
    e = ({c}, {a, c - a}) := by
  obtain ⟨b, -, -, rfl⟩ := exists_eq_of_mem_snd he ha
  simp [mem_singleton.1 hc]

/-- An edge containing distinct `a` and `a'` on the second side is `({a + a'}, {a, a'})`. -/
lemma eq_of_mem_snd_of_mem_snd (he : e ∈ sumEdges A B) (ha : a ∈ e.2) (ha' : a' ∈ e.2)
    (h : a ≠ a') : e = ({a + a'}, {a, a'}) := by
  obtain ⟨b, -, -, rfl⟩ := exists_eq_of_mem_snd he ha
  rw [mem_singleton.1 ((mem_insert.1 ha').resolve_left h.symm)]

/-- The two sides of an edge lie in `(Y + Y) \ A` and in `B`. -/
lemma subset_of_mem_sumEdges (hB : B ⊆ Y) (he : e ∈ sumEdges A B) :
    e.1 ⊆ (Y + Y) \ A ∧ e.2 ⊆ B := by
  obtain ⟨a, ha, b, hb, -, hab, rfl⟩ := mem_sumEdges.1 he
  simp [insert_subset_iff, ha, hb, hab, add_mem_add (hB ha) (hB hb)]

/-- The two sides of an edge have `1` and `2` elements. -/
lemma card_of_mem_sumEdges (he : e ∈ sumEdges A B) : #e.1 ≤ 1 ∧ #e.2 = 2 := by
  obtain ⟨a, -, b, -, hab, -, rfl⟩ := mem_sumEdges.1 he
  simp [card_pair hab]

/-- If `J + J ⊆ I` then `(I \ A, J)` is independent in the hypergraph of sums. -/
lemma not_disjoint_and_subset_of_mem_sumEdges (hJ : J + J ⊆ I) (he : e ∈ sumEdges A B) :
    ¬(Disjoint e.1 (I \ A) ∧ e.2 ⊆ J) := by
  obtain ⟨a, -, b, -, -, hab, rfl⟩ := mem_sumEdges.1 he
  simp only [disjoint_singleton_left, mem_sdiff, insert_subset_iff, singleton_subset_iff]
  exact fun h ↦ h.1 ⟨hJ (add_mem_add h.2.1 h.2.2), hab⟩

/-- The number of ordered pairs of elements of `B` with sum outside `A` is at most
`2 * #(sumEdges A B) + #B`. -/
lemma card_filter_product_le (A B : Finset G) :
    #{p ∈ B ×ˢ B | p.1 + p.2 ∉ A} ≤ 2 * #(sumEdges A B) + #B := by
  rw [← diag_union_offDiag, filter_union, add_comm]
  refine (card_union_le _ _).trans (add_le_add ((card_filter_le _ _).trans_eq (diag_card B)) ?_)
  refine card_le_mul_card_image _ 2 fun e he ↦ ?_
  obtain ⟨⟨a, b⟩, -, rfl⟩ := mem_image.1 he
  refine (card_le_card ?_).trans (card_le_two (a := (a, b)) (b := (b, a)))
  rintro ⟨x, y⟩ hp
  simp only [mem_filter, Prod.mk.injEq, singleton_inj] at hp
  obtain rfl | rfl : x = a ∨ x = b := by simpa using Finset.ext_iff.1 hp.2.2 x
  · simp [add_left_cancel hp.2.1]
  · simp [add_left_cancel (hp.2.1.trans (add_comm a x))]

/-- A nonempty pair `(T₀, T₁)` has degree at most `#B`. -/
lemma card_filter_subset_le_card (hT : T₀.Nonempty ∨ T₁.Nonempty) :
    #{e ∈ sumEdges A B | T₀ ⊆ e.1 ∧ T₁ ⊆ e.2} ≤ #B := by
  obtain ⟨c, hc⟩ | ⟨a, ha⟩ := hT
  · refine (card_le_card fun e he ↦ ?_).trans (card_image_le (f := fun a ↦ ({c}, {a, c - a})))
    obtain ⟨he, h₀, -⟩ := mem_filter.1 he
    obtain ⟨a, ha, b, -, -, -, rfl⟩ := mem_sumEdges.1 he
    exact mem_image.2 ⟨a, ha, by simp [mem_singleton.1 (h₀ hc)]⟩
  · refine (card_le_card fun e he ↦ ?_).trans (card_image_le (f := fun b ↦ ({a + b}, {a, b})))
    obtain ⟨he, -, h₁⟩ := mem_filter.1 he
    obtain ⟨b, hb, -, rfl⟩ := exists_eq_of_mem_snd he (h₁ ha)
    exact mem_image_of_mem _ hb

/-- A pair `(T₀, T₁)` with at least two elements in total has degree at most `1`. -/
lemma card_filter_subset_le_one (hT : 2 ≤ #T₀ + #T₁) (hT₀ : #T₀ ≤ 1) :
    #{e ∈ sumEdges A B | T₀ ⊆ e.1 ∧ T₁ ⊆ e.2} ≤ 1 := by
  simp only [card_le_one, mem_filter]
  obtain h | h : 1 < #T₁ ∨ 0 < #T₀ ∧ 0 < #T₁ := by grind
  · obtain ⟨a, ha, a', ha', h⟩ := one_lt_card.1 h
    exact fun e he e' he' ↦ (eq_of_mem_snd_of_mem_snd he.1 (he.2.2 ha) (he.2.2 ha') h).trans
      (eq_of_mem_snd_of_mem_snd he'.1 (he'.2.2 ha) (he'.2.2 ha') h).symm
  · obtain ⟨c, hc⟩ := card_pos.1 h.1
    obtain ⟨a, ha⟩ := card_pos.1 h.2
    exact fun e he e' he' ↦ (eq_of_mem_fst_of_mem_snd he.1 (he.2.1 hc) (he.2.2 ha)).trans
      (eq_of_mem_fst_of_mem_snd he'.1 (he'.2.1 hc) (he'.2.2 ha)).symm

/-- A pair `(T₀, T₁)` with `2 ≤ #T₀` or `3 ≤ #T₁` has degree `0`. -/
lemma filter_subset_eq_empty (hT : 2 ≤ #T₀ ∨ 3 ≤ #T₁) :
    {e ∈ sumEdges A B | T₀ ⊆ e.1 ∧ T₁ ⊆ e.2} = ∅ := by
  refine filter_eq_empty_iff.2 fun e he h ↦ ?_
  grind [card_of_mem_sumEdges he, card_le_card h.1, card_le_card h.2]

private lemma le_weight_of_add_eq_one {R q m v h b : ℝ} {t₀ t₁ : ℕ} {p : Prop} [Decidable p]
    (hp : p ↔ 0 < t₀) (hE : v ^ 2 ≤ R * h) (hq : 0 < q) (hqv : q ≤ v) (hm : 0 < m)
    (ht : t₀ + t₁ = 1) :
    v ≤ R * b ^ (t₀ + t₁ - 1) / (m ^ t₀ * v ^ t₁) * h * if p then m / q else 1 := by
  have hv : 0 < v := hq.trans_le hqv
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : t₀ = 1 ∧ t₁ = 0 ∨ t₀ = 0 ∧ t₁ = 1 := by grind
  · simp only [ite_eq_left (hp.2 one_pos), Nat.reduceAdd, Nat.reduceSub, pow_zero]
    field_simp
    nlinarith
  · simp only [ite_eq_right (hp.not.2 (lt_irrefl 0)), Nat.reduceAdd, Nat.reduceSub, pow_zero]
    field_simp
    nlinarith

private lemma one_le_weight {R q m v h b : ℝ} {t₀ t₁ : ℕ} {p : Prop} [Decidable p]
    (hp : p ↔ 0 < t₀) (hE : v ^ 2 ≤ R * h) (hq : 0 < q) (hqv : q ≤ v) (hm : 0 < m)
    (hb : 1 ≤ b) (hqb : q ≤ b ^ 2) (ht : 2 ≤ t₀ + t₁) (ht₀ : t₀ ≤ 1) (ht₁ : t₁ ≤ 2) :
    1 ≤ R * b ^ (t₀ + t₁ - 1) / (m ^ t₀ * v ^ t₁) * h * if p then m / q else 1 := by
  have hv : 0 < v := hq.trans_le hqv
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
    t₀ = 0 ∧ t₁ = 2 ∨ t₀ = 1 ∧ t₁ = 1 ∨ t₀ = 1 ∧ t₁ = 2 := by grind
  · simp only [ite_eq_right (hp.not.2 (lt_irrefl 0)), Nat.reduceAdd, Nat.reduceSub]
    field_simp
    nlinarith
  · simp only [ite_eq_left (hp.2 one_pos), Nat.reduceAdd, Nat.reduceSub]
    field_simp
    nlinarith
  · simp only [ite_eq_left (hp.2 one_pos), Nat.reduceAdd, Nat.reduceSub]
    field_simp
    nlinarith

/-- The degree condition of the asymmetric container lemma for the hypergraph of sums. -/
lemma card_filter_subset_le_weight {b m : ℕ} {R q : ℝ} (hR : 0 < R) (hq : 0 < q)
    (hE : (#B : ℝ) ^ 2 ≤ R * #(sumEdges A B)) (hqB : q ≤ #B) (hm : 0 < m) (hb : 0 < b)
    (hqb : q ≤ (b : ℝ) ^ 2) (T₀ T₁ : Finset G) (hT : T₀.Nonempty ∨ T₁.Nonempty) :
    (#{e ∈ sumEdges A B | T₀ ⊆ e.1 ∧ T₁ ⊆ e.2} : ℝ) ≤
      R * b ^ (#T₀ + #T₁ - 1) / (m ^ #T₀ * #B ^ #T₁) * #(sumEdges A B) *
        if T₀.Nonempty then m / q else 1 := by
  by_cases h : 2 ≤ #T₀ ∨ 3 ≤ #T₁
  · rw [filter_subset_eq_empty h, card_empty, Nat.cast_zero]
    split_ifs <;> positivity
  by_cases h₁ : #T₀ + #T₁ = 1
  · exact (Nat.cast_le.2 (card_filter_subset_le_card hT)).trans
      (le_weight_of_add_eq_one card_pos.symm hE hq hqB (Nat.cast_pos.2 hm) h₁)
  · refine (Nat.cast_le.2 (card_filter_subset_le_one (by grind) (by grind))).trans ?_
    rw [Nat.cast_one]
    exact one_le_weight card_pos.symm hE hq hqB (Nat.cast_pos.2 hm) (Nat.one_le_cast.2 hb) hqb
      (by grind) (by grind) (by grind)

end SumsetContainers
