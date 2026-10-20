/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ContainersForSumsets.DistinctSummands.Numerics
import ContainersForSumsets.Sumset.CardBounded
import ContainersForSumsets.Sumset.Numerics
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity.Finset

/-!
# Containers for sumsets with distinct summands when `m` is small

The proof of the container theorem for sumsets $A + B$ when $|Y_1| + |Y_2| \le n$, $2 \le n$ and
$m \le 2^{20} \varepsilon^{-2} \log n$. The family consists of the triples $(A, B, A + B)$ with
$A \subseteq Y_1$, $B \subseteq Y_2$, $|A| \le m$, $|B| \le m$ and $|A + B| \le m$. There are at
most $(|Y_1| + 1)^m (|Y_2| + 1)^m \le \exp(2 m \log n)$ of them.
-/

public section

open Finset Real
open scoped Pointwise

namespace DistinctSummands

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {Y₁ Y₂ A : Finset G} {n m : ℕ} {ε : ℝ}

/-- The number of triples $(A, B, A + B)$ with $A \subseteq Y_1$, $B \subseteq Y_2$, $|A| \le m$,
$|B| \le m$ and $|A + B| \le m$ is at most the bound of the container theorem when $m$ is
small. -/
private lemma cast_card_image_le_exp (hε : 0 < ε) (hε' : ε < 1 / 4) (hn : 2 ≤ n)
    (hY : #Y₁ + #Y₂ ≤ n) (hm : m ≤ 2 ^ 20 / ε ^ 2 * log n) :
    (#((({A ∈ Y₁.powerset | #A ≤ m} ×ˢ {B ∈ Y₂.powerset | #B ≤ m}).filter
      fun (A, B) ↦ #(A + B) ≤ m).image fun (A, B) ↦ (A, B, A + B)) : ℝ) ≤
      exp (2 ^ 24 / ε ^ 2 * √m * log n ^ (3 / 2 : ℝ)) := by
  refine SumsetContainers.natCast_le_exp_of_le_pow (n := n) (k := 2 * m) (by grind) ?_ ?_
  · refine card_image_le.trans ((card_filter_le _ _).trans
      ((SumsetContainers.card_product_filter_card_le_powerset Y₁ Y₂ m m).trans ?_))
    rw [← mul_pow, pow_mul]
    exact Nat.pow_le_pow_left (add_one_mul_add_one_le_sq hn hY) m
  · push_cast
    exact two_mul_mul_le hε hε' (by grind [SumsetContainers.half_le_log_natCast hn])
      (by positivity) hm

omit [AddCommGroup G] [DecidableEq G] in
/-- If $m \ne 0$ and $m \le |A|^2 L$ then $A$ is nonempty. -/
private lemma nonempty_of_le_sq_card_mul {L : ℝ} (hm : m ≠ 0) (h : (m : ℝ) ≤ #A ^ 2 * L) :
    A.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  exact hm (by simpa using h)

/-- The container theorem for sumsets with distinct summands when $|Y_1| + |Y_2| \le n$,
$2 \le n$ and $m \le 2^{20} \varepsilon^{-2} \log n$. -/
lemma exists_containers_of_le (hε : 0 < ε) (hε' : ε < 1 / 4) (hn : 2 ≤ n) (hY : #Y₁ + #Y₂ ≤ n)
    (hm₀ : m ≠ 0) (hm : m ≤ 2 ^ 20 / ε ^ 2 * log n) :
    ∃ 𝒜 : Finset (Finset G × Finset G × Finset G),
      (#𝒜 : ℝ) ≤ exp (2 ^ 24 / ε ^ 2 * √m * log n ^ (3 / 2 : ℝ)) ∧
      (∀ X₁ X₂ S, (X₁, X₂, S) ∈ 𝒜 → X₁ ⊆ Y₁ ∧ X₂ ⊆ Y₂ ∧ S ⊆ Y₁ + Y₂ ∧ #S ≤ m ∧
        ((#X₁ * log n ≤ m ∧ #X₂ * log n ≤ m) ∨
          (#((X₁ ×ˢ X₂).filter fun (a, b) ↦ a + b ∉ S) : ℝ) ≤ ε ^ 2 * (#X₁ * #X₂))) ∧
      ∀ A ⊆ Y₁, ∀ B ⊆ Y₂, (m : ℝ) ≤ #A ^ 2 * log n → (m : ℝ) ≤ #B ^ 2 * log n →
        ∀ I : Finset G, A + B ⊆ I → #I ≤ m →
        ∃ X₁ X₂ S, (X₁, X₂, S) ∈ 𝒜 ∧ S ⊆ I ∧ A ⊆ X₁ ∧ B ⊆ X₂ := by
  refine ⟨_, cast_card_image_le_exp hε hε' hn hY hm, ?_, ?_⟩
  · intro X₁ X₂ S hXS
    obtain ⟨⟨A, B⟩, hp, ⟨⟩⟩ := mem_image.1 hXS
    simp only [mem_filter, mem_product, mem_powerset] at hp
    obtain ⟨⟨⟨hA, -⟩, hB, -⟩, hAB⟩ := hp
    refine ⟨hA, hB, add_subset_add hA hB, hAB, .inr ?_⟩
    rw [filter_false_of_mem, card_empty, Nat.cast_zero]
    · positivity
    · rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb⟩ := mem_product.1 hab
      exact not_not.2 (add_mem_add ha hb)
  · intro A hA B hB hAm hBm I hI hIm
    have h := (card_le_card hI).trans hIm
    refine ⟨A, B, A + B, mem_image.2 ⟨(A, B), ?_, rfl⟩, hI, Subset.rfl, Subset.rfl⟩
    simp only [mem_filter, mem_product, mem_powerset]
    exact ⟨⟨⟨hA, (card_le_card_add_right (nonempty_of_le_sq_card_mul hm₀ hBm)).trans h⟩, hB,
      (card_le_card_add_left (nonempty_of_le_sq_card_mul hm₀ hAm)).trans h⟩, h⟩

end DistinctSummands
