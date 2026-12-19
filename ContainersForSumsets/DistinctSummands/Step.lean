/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ContainersForSumsets.DistinctSummands.Hypergraph
import ContainersForSumsets.DistinctSummands.Numerics
import ContainersForSumsets.Hypergraph.TwoParts
import ContainersForSumsets.Sumset.Numerics
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# One step of the container iteration for sumsets with distinct summands

Let `X₁ ⊆ Y₁`, `X₂ ⊆ Y₂` and `S ⊆ Y₁ + Y₂`, with `#Y₁ + #Y₂ ≤ n`, be such that more than
`ε ^ 2 * (#X₁ * #X₂)` pairs in `X₁ ×ˢ X₂` have their sum outside `S`, one of `X₁` and `X₂` has more
than `m / log n` elements, and both have at least `⌈√(m / log n)⌉₊`. Write `b` for this number. The
container lemma for hypergraphs with two uniform parts, applied to the hypergraph with edges
`({a + b}, a, b)` for `a ∈ X₁` and `b ∈ X₂` with `a + b ∉ S`, gives a family of at most
`(n ^ 6) ^ b` triples `(X₁', X₂', S')` with `X₁' ⊆ X₁`, `X₂' ⊆ X₂` and `S ⊆ S'`, in which `S'` is
larger than `S` by `2⁻¹ ^ 14 * ε ^ 2 * (m / log n)`, or `X₁'` is smaller than `X₁` by the factor
`1 - 2⁻¹ ^ 14 * ε ^ 2`, or `X₂'` is smaller than `X₂` by the same factor. If `A ⊆ X₁`, `B ⊆ X₂` and
`S ⊆ I` with `A + B ⊆ I` and `#I ≤ m`, then one of the triples has `A ⊆ X₁'`, `B ⊆ X₂'` and
`S' ⊆ I`.
-/

public section

open Finset Real
open scoped Pointwise

namespace DistinctSummands

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {Y₁ Y₂ X₁ X₂ S : Finset G} {n m : ℕ}
  {ε : ℝ}

/-- If `2 ^ 20 / ε ^ 2 * log n < m`, then `m / log n` is at least `16`. -/
lemma sixteen_le_div_log (hε : 0 < ε) (hε' : ε < 1 / 4) (hn : 2 ≤ n)
    (hm : 2 ^ 20 / ε ^ 2 * log n < m) : 16 ≤ m / log n := by
  have hL := SumsetContainers.half_le_log_natCast hn
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right (SumsetContainers.two_pow_le_div hε hε')
    (by linarith : 0 ≤ log n)]

/-- If `m / log n` is at least `16`, then `⌈√(m / log n)⌉₊ ≤ m`. -/
private lemma ceil_sqrt_div_log_le (hn : 2 ≤ n) (hq : 16 ≤ m / log n) : ⌈√(m / log n)⌉₊ ≤ m := by
  have hL := SumsetContainers.half_le_log_natCast hn
  have hqm : m / log n ≤ 2 * m :=
    (div_le_iff₀ (by linarith)).2 (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  obtain ⟨-, hb, -⟩ := SumsetContainers.ceil_sqrt_bounds hq
  exact (Nat.cast_le (α := ℝ)).1 (hb.trans (by linarith))

/-- The hypergraph of sums has at least `ε ^ 2 * (#X₁ * #X₂)` edges. -/
private lemma card_mul_card_le_mul_card_sumEdges (hε : 0 < ε)
    (hmiss : ε ^ 2 * (#X₁ * #X₂) < #((X₁ ×ˢ X₂).filter fun (a, b) ↦ a + b ∉ S)) :
    #X₁ * #X₂ ≤ 1 / ε ^ 2 * #(sumEdges S X₁ X₂) := by
  rw [card_sumEdges, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

/-- The hypergraph of sums is nonempty if more than `ε ^ 2 * (#X₁ * #X₂)` pairs in `X₁ ×ˢ X₂` have
their sum outside `S`. -/
private lemma sumEdges_nonempty_of_lt
    (hmiss : ε ^ 2 * (#X₁ * #X₂) < #((X₁ ×ˢ X₂).filter fun (a, b) ↦ a + b ∉ S)) :
    (sumEdges S X₁ X₂).Nonempty := by
  rw [← card_pos, card_sumEdges, ← Nat.cast_pos (α := ℝ)]
  exact lt_of_le_of_lt (by positivity) hmiss

/-- The container lemma for hypergraphs with two uniform parts, for the hypergraph of sums. -/
private lemma exists_family (hε : 0 < ε) (hε' : ε < 1 / 4) (hn : 2 ≤ n)
    (hm : 2 ^ 20 / ε ^ 2 * log n < m) (hX₁ : X₁ ⊆ Y₁) (hX₂ : X₂ ⊆ Y₂)
    (hb₁ : ⌈√(m / log n)⌉₊ ≤ #X₁) (hb₂ : ⌈√(m / log n)⌉₊ ≤ #X₂)
    (hXm : m < #X₁ * log n ∨ m < #X₂ * log n)
    (hmiss : ε ^ 2 * (#X₁ * #X₂) < #((X₁ ×ˢ X₂).filter fun (a, b) ↦ a + b ∉ S)) :
    ∃ 𝒞 : Finset (Finset G × Finset G × Finset G),
      #𝒞 ≤ (#((Y₁ + Y₂) \ S) + 1) ^ (1 * ⌈√(m / log n)⌉₊) *
        (2 * (#X₁ * #X₂) + 1) ^ (2 * ⌈√(m / log n)⌉₊) ∧
      (∀ F W₁ W₂, (F, W₁, W₂) ∈ 𝒞 → F ⊆ (Y₁ + Y₂) \ S ∧ W₁ ⊆ X₁ ∧ W₂ ⊆ X₂ ∧
        (2⁻¹ ^ 14 * ε ^ 2 * (m / log n) ≤ #F ∨ #W₁ ≤ (1 - 2⁻¹ ^ 14 * ε ^ 2) * #X₁ ∨
          #W₂ ≤ (1 - 2⁻¹ ^ 14 * ε ^ 2) * #X₂)) ∧
      ∀ A ⊆ X₁, ∀ B ⊆ X₂, ∀ I : Finset G, A + B ⊆ I → #I ≤ m →
        ∃ F W₁ W₂, (F, W₁, W₂) ∈ 𝒞 ∧ F ⊆ I ∧ A ⊆ W₁ ∧ B ⊆ W₂ := by
  have hq := sixteen_le_div_log hε hε' hn hm
  obtain ⟨hb, -, hqb⟩ := SumsetContainers.ceil_sqrt_bounds hq
  have hL : 0 < log n := by linarith [SumsetContainers.half_le_log_natCast hn]
  have hR : 0 < 1 / ε ^ 2 := by positivity
  obtain ⟨𝒞, h𝒞, h₁, h₂⟩ := AsymmetricContainers.exists_containers_of_two_parts (r₀ := 1)
    (V₀ := (Y₁ + Y₂) \ S) (sumEdges_nonempty_of_lt hmiss)
    (fun _ _ _ ↦ subset_of_mem_sumEdges hX₁ hX₂) (fun _ _ _ ↦ card_fst_of_mem_sumEdges) hR
    (by linarith) hb (ceil_sqrt_div_log_le hn hq)
    (hb₁.trans (Nat.le_mul_of_pos_right _ (hb.trans_le hb₂)))
    (card_filter_subset_le_weight hR (by linarith) (card_mul_card_le_mul_card_sumEdges hε hmiss)
      (hXm.imp (fun h ↦ ((div_lt_iff₀ hL).2 h).le) fun h ↦ ((div_lt_iff₀ hL).2 h).le)
      (hb.trans_le (ceil_sqrt_div_log_le hn hq)) hb hb₁ hb₂ hqb)
  rw [two_inv_pow_div_eq] at h₁
  exact ⟨𝒞, h𝒞, h₁, fun A hA B hB I hAB hI ↦
    h₂ I A B hA hB hI fun _ _ _ ↦ not_disjoint_and_mem_of_mem_sumEdges hAB⟩

/-- The bound of the container lemma for hypergraphs with two uniform parts, for the hypergraph of
sums, is at most `(n ^ 6) ^ b`. -/
private lemma card_family_le (hn : 2 ≤ n) (hY : #Y₁ + #Y₂ ≤ n) (hX₁ : X₁ ⊆ Y₁) (hX₂ : X₂ ⊆ Y₂)
    (b : ℕ) :
    (#((Y₁ + Y₂) \ S) + 1) ^ (1 * b) * (2 * (#X₁ * #X₂) + 1) ^ (2 * b) ≤ (n ^ 6) ^ b := by
  have h := two_mul_mul_add_one_le_sq hn hY
  grw [sdiff_subset, card_add_le, hX₁, hX₂, h, (by grind : #Y₁ * #Y₂ + 1 ≤ n ^ 2)]
  exact le_of_eq (by ring)

/-- One step of the iteration: the children of the triple `(X₁, X₂, S)`. -/
lemma exists_children (hε : 0 < ε) (hε' : ε < 1 / 4) (hn : 2 ≤ n) (hY : #Y₁ + #Y₂ ≤ n)
    (hm : 2 ^ 20 / ε ^ 2 * log n < m) (hX₁ : X₁ ⊆ Y₁) (hX₂ : X₂ ⊆ Y₂) (hS : S ⊆ Y₁ + Y₂)
    (hb₁ : ⌈√(m / log n)⌉₊ ≤ #X₁) (hb₂ : ⌈√(m / log n)⌉₊ ≤ #X₂)
    (hXm : m < #X₁ * log n ∨ m < #X₂ * log n)
    (hmiss : ε ^ 2 * (#X₁ * #X₂) < #((X₁ ×ˢ X₂).filter fun (a, b) ↦ a + b ∉ S)) :
    ∃ 𝒞 : Finset (Finset G × Finset G × Finset G),
      #𝒞 ≤ (n ^ 6) ^ ⌈√(m / log n)⌉₊ ∧
      (∀ X₁' X₂' S', (X₁', X₂', S') ∈ 𝒞 → X₁' ⊆ X₁ ∧ X₂' ⊆ X₂ ∧ S ⊆ S' ∧ S' ⊆ Y₁ + Y₂ ∧
        (#S + 2⁻¹ ^ 14 * ε ^ 2 * (m / log n) ≤ #S' ∨ #X₁' ≤ (1 - 2⁻¹ ^ 14 * ε ^ 2) * #X₁ ∨
          #X₂' ≤ (1 - 2⁻¹ ^ 14 * ε ^ 2) * #X₂)) ∧
      ∀ A ⊆ X₁, ∀ B ⊆ X₂, ∀ I : Finset G, S ⊆ I → A + B ⊆ I → #I ≤ m →
        ∃ X₁' X₂' S', (X₁', X₂', S') ∈ 𝒞 ∧ S' ⊆ I ∧ A ⊆ X₁' ∧ B ⊆ X₂' := by
  obtain ⟨𝒞, h𝒞, h₁, h₂⟩ := exists_family hε hε' hn hm hX₁ hX₂ hb₁ hb₂ hXm hmiss
  refine ⟨𝒞.image fun (F, W₁, W₂) ↦ (W₁, W₂, S ∪ F),
    card_image_le.trans (h𝒞.trans (card_family_le hn hY hX₁ hX₂ _)), ?_, ?_⟩
  · intro X₁' X₂' S' hp
    obtain ⟨⟨F, W₁, W₂⟩, hC, ⟨⟩⟩ := mem_image.1 hp
    obtain ⟨hF, hW₁, hW₂, h⟩ := h₁ _ _ _ hC
    refine ⟨hW₁, hW₂, subset_union_left, union_subset hS (hF.trans sdiff_subset), ?_⟩
    rw [card_union_of_disjoint (disjoint_sdiff.mono_right hF), Nat.cast_add]
    grind
  · intro A hA B hB I hSI hAB hI
    obtain ⟨F, W₁, W₂, hC, hF, hA', hB'⟩ := h₂ A hA B hB I hAB hI
    exact ⟨_, _, _, mem_image_of_mem _ hC, union_subset hSI hF, hA', hB'⟩

end DistinctSummands
