/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# The hypergraph of sums

For finite subsets `A` and `B` of an abelian group, `sumEdges A B` is the hypergraph with one edge
`({a + b}, {a, b})` for every two distinct elements `a`, `b` of `B` with `a + b ∉ A`. A pair
`(I, J)` with `J + J ⊆ I` is independent in it. This file bounds its number of edges from below and
its degrees from above, and deduces the degree condition of the asymmetric container lemma.

## Main definitions

* `SumsetContainers.sumEdges`: the hypergraph of sums.

## Main statements

* `SumsetContainers.card_filter_product_le`: the number of ordered pairs of elements of `B` with sum
  outside `A` is at most `2 * #(sumEdges A B) + #B`.
* `SumsetContainers.card_filter_subset_le_weight`: the degree condition of the asymmetric container
  lemma with `r₀ = 1` and `r₁ = 2`, when `#B ^ 2 ≤ R * #(sumEdges A B)`, `q ≤ #B` and `q ≤ b ^ 2`.
-/

public section

open Finset
open scoped Pointwise

namespace SumsetContainers

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A B Y I J T₀ T₁ : Finset G}
  {e : Finset G × Finset G} {e₀ e₁ : Finset G} {a a' c : G}

/-- The hypergraph of sums: its edges are the pairs `({a + b}, {a, b})` for distinct elements `a`,
`b` of `B` with `a + b ∉ A`. -/
def sumEdges (A B : Finset G) : Finset (Finset G × Finset G) :=
  (B.offDiag.filter fun (a, b) ↦ a + b ∉ A).image fun (a, b) ↦ ({a + b}, {a, b})

private lemma mem_sumEdges :
    e ∈ sumEdges A B ↔ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ a + b ∉ A ∧ e = ({a + b}, {a, b}) := by
  simp only [sumEdges, mem_image, mem_filter, mem_offDiag, Prod.exists]
  grind

/-- An edge containing `a` on the second side is `({a + b}, {a, b})` for some `b ∈ B`. -/
private lemma exists_eq_of_mem_snd (he : (e₀, e₁) ∈ sumEdges A B) (ha : a ∈ e₁) :
    ∃ b ∈ B, a ≠ b ∧ e₀ = {a + b} ∧ e₁ = {a, b} := by
  obtain ⟨x, hx, y, hy, hxy, -, ⟨⟩⟩ := mem_sumEdges.1 he
  obtain rfl | rfl : a = x ∨ a = y := by simpa using ha
  · exact ⟨y, hy, hxy, rfl, rfl⟩
  · exact ⟨x, hx, hxy.symm, by rw [add_comm], pair_comm _ _⟩

/-- An edge containing `c` on the first side and `a` on the second is `({c}, {a, c - a})`. -/
private lemma eq_of_mem_fst_of_mem_snd (he : (e₀, e₁) ∈ sumEdges A B) (hc : c ∈ e₀)
    (ha : a ∈ e₁) : (e₀, e₁) = ({c}, {a, c - a}) := by
  obtain ⟨b, -, -, rfl, rfl⟩ := exists_eq_of_mem_snd he ha
  simp [mem_singleton.1 hc]

/-- An edge containing distinct `a` and `a'` on the second side is `({a + a'}, {a, a'})`. -/
private lemma eq_of_mem_snd_of_mem_snd (he : (e₀, e₁) ∈ sumEdges A B) (ha : a ∈ e₁)
    (ha' : a' ∈ e₁) (h : a ≠ a') : (e₀, e₁) = ({a + a'}, {a, a'}) := by
  obtain ⟨b, -, -, rfl, rfl⟩ := exists_eq_of_mem_snd he ha
  obtain rfl : a' = b := by simpa [h.symm] using ha'
  rfl

/-- The two sides of an edge lie in `(Y + Y) \ A` and in `B`. -/
lemma subset_of_mem_sumEdges (hB : B ⊆ Y) (he : (e₀, e₁) ∈ sumEdges A B) :
    e₀ ⊆ (Y + Y) \ A ∧ e₁ ⊆ B := by
  obtain ⟨a, ha, b, hb, -, hab, ⟨⟩⟩ := mem_sumEdges.1 he
  simp [insert_subset_iff, ha, hb, hab, add_mem_add (hB ha) (hB hb)]

/-- The two sides of an edge have at most `1` and exactly `2` elements. -/
lemma card_of_mem_sumEdges (he : (e₀, e₁) ∈ sumEdges A B) : #e₀ ≤ 1 ∧ #e₁ = 2 := by
  obtain ⟨a, -, b, -, hab, -, ⟨⟩⟩ := mem_sumEdges.1 he
  simp [card_pair hab]

/-- If `J + J ⊆ I`, then `(I \ A, J)` is independent in the hypergraph of sums. -/
lemma not_disjoint_and_subset_of_mem_sumEdges (hJ : J + J ⊆ I) (he : (e₀, e₁) ∈ sumEdges A B) :
    ¬(Disjoint e₀ (I \ A) ∧ e₁ ⊆ J) := by
  obtain ⟨a, -, b, -, -, hab, ⟨⟩⟩ := mem_sumEdges.1 he
  simp only [disjoint_singleton_left, mem_sdiff, insert_subset_iff, singleton_subset_iff]
  rintro ⟨h, ha, hb⟩
  exact h ⟨hJ (add_mem_add ha hb), hab⟩

/-- The number of ordered pairs of elements of `B` with sum outside `A` is at most
`2 * #(sumEdges A B) + #B`. -/
lemma card_filter_product_le (A B : Finset G) :
    #((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A) ≤ 2 * #(sumEdges A B) + #B := by
  have h : #(B.offDiag.filter fun (a, b) ↦ a + b ∉ A) ≤ 2 * #(sumEdges A B) := by
    apply card_le_mul_card_image _ 2
    simp only [forall_mem_image, Prod.forall]
    intro a b _
    grw [← card_le_two (a := (a, b)) (b := (b, a))]
    gcongr
    intro p
    simp only [mem_filter, Prod.mk.injEq, mem_insert, mem_singleton, ← coe_inj, coe_pair,
      Set.pair_eq_pair_iff]
    grind
  grw [← diag_union_offDiag, filter_union, card_union_le, h, card_filter_le, diag_card, add_comm]

/-- A nonempty pair `(T₀, T₁)` has degree at most `#B`. -/
private lemma card_filter_subset_le_card (hT : T₀.Nonempty ∨ T₁.Nonempty) :
    #((sumEdges A B).filter fun (e₀, e₁) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ e₁) ≤ #B := by
  obtain ⟨c, hc⟩ | ⟨a, ha⟩ := hT
  · grw [← card_image_le (s := B) (f := fun a ↦ (({c} : Finset G), ({a, c - a} : Finset G)))]
    gcongr
    rintro ⟨e₀, e₁⟩ he
    obtain ⟨he, h₀, -⟩ := mem_filter.1 he
    obtain ⟨a, ha, b, -, -, -, ⟨⟩⟩ := mem_sumEdges.1 he
    exact mem_image.2 ⟨a, ha, by simp [mem_singleton.1 (h₀ hc)]⟩
  · grw [← card_image_le (s := B) (f := fun b ↦ (({a + b} : Finset G), ({a, b} : Finset G)))]
    gcongr
    rintro ⟨e₀, e₁⟩ he
    obtain ⟨he, -, h₁⟩ := mem_filter.1 he
    obtain ⟨b, hb, -, rfl, rfl⟩ := exists_eq_of_mem_snd he (h₁ ha)
    exact mem_image_of_mem _ hb

/-- A pair `(T₀, T₁)` with `#T₀ ≤ 1` and `2 ≤ #T₀ + #T₁` has degree at most `1`. -/
private lemma card_filter_subset_le_one (hT : 2 ≤ #T₀ + #T₁) (hT₀ : #T₀ ≤ 1) :
    #((sumEdges A B).filter fun (e₀, e₁) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ e₁) ≤ 1 := by
  rw [card_le_one_iff_subset_singleton]
  obtain h | ⟨h₀, h₁⟩ : 1 < #T₁ ∨ 0 < #T₀ ∧ 0 < #T₁ := by grind
  · obtain ⟨a, ha, a', ha', h⟩ := one_lt_card.1 h
    refine ⟨({a + a'}, {a, a'}), ?_⟩
    rintro ⟨e₀, e₁⟩ he
    obtain ⟨he, -, h₁⟩ := mem_filter.1 he
    exact mem_singleton.2 (eq_of_mem_snd_of_mem_snd he (h₁ ha) (h₁ ha') h)
  · obtain ⟨c, hc⟩ := card_pos.1 h₀
    obtain ⟨a, ha⟩ := card_pos.1 h₁
    refine ⟨({c}, {a, c - a}), ?_⟩
    rintro ⟨e₀, e₁⟩ he
    obtain ⟨he, h₀, h₁⟩ := mem_filter.1 he
    exact mem_singleton.2 (eq_of_mem_fst_of_mem_snd he (h₀ hc) (h₁ ha))

/-- A pair `(T₀, T₁)` with `2 ≤ #T₀` or `3 ≤ #T₁` has degree `0`. -/
private lemma filter_subset_eq_empty (hT : 2 ≤ #T₀ ∨ 3 ≤ #T₁) :
    ((sumEdges A B).filter fun (e₀, e₁) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ e₁) = ∅ := by
  rw [filter_eq_empty_iff]
  rintro ⟨e₀, e₁⟩ he ⟨h₀, h₁⟩
  grind [card_of_mem_sumEdges he, card_le_card h₀, card_le_card h₁]

/-- The weight of a pair `(T₀, T₁)` with `#T₀ + #T₁ = 1` is at least `v`. Here `t₀` and `t₁` stand
for `#T₀` and `#T₁`. -/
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

/-- The weight of a pair `(T₀, T₁)` with `#T₀ ≤ 1`, `#T₁ ≤ 2` and `2 ≤ #T₀ + #T₁` is at least `1`.
Here `t₀` and `t₁` stand for `#T₀` and `#T₁`. -/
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
    (hE : #B ^ 2 ≤ R * #(sumEdges A B)) (hqB : q ≤ #B) (hm : 0 < m) (hb : 0 < b)
    (hqb : q ≤ b ^ 2) (T₀ T₁ : Finset G) (hT : T₀.Nonempty ∨ T₁.Nonempty) :
    #((sumEdges A B).filter fun (e₀, e₁) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ e₁) ≤
      R * b ^ (#T₀ + #T₁ - 1) / (m ^ #T₀ * #B ^ #T₁) * #(sumEdges A B) *
        if T₀.Nonempty then m / q else 1 := by
  by_cases h : 2 ≤ #T₀ ∨ 3 ≤ #T₁
  · rw [filter_subset_eq_empty h, card_empty, Nat.cast_zero]
    positivity
  by_cases h₁ : #T₀ + #T₁ = 1
  · grw [card_filter_subset_le_card hT]
    exact le_weight_of_add_eq_one card_pos.symm hE hq hqB (Nat.cast_pos.2 hm) h₁
  · grw [card_filter_subset_le_one (by grind) (by grind), Nat.cast_one]
    exact one_le_weight card_pos.symm hE hq hqB (Nat.cast_pos.2 hm) (Nat.one_le_cast.2 hb) hqb
      (by grind) (by grind) (by grind)

end SumsetContainers
