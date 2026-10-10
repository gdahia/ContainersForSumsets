/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import ContainersForSumsets.Sumset.Iteration
import ContainersForSumsets.Sumset.SmallCase

/-!
# Containers for sumsets

Theorem 4.2 of Campos, *On the number of sets with a given doubling constant*. Let `Y` be a
finite subset of an abelian group, `m` a natural number and `0 < ε < 1 / 4`. There is a family of
at most `exp (2 ^ 16 * ε⁻² * √m * (log #Y) ^ (3 / 2))` pairs `(X, S)` with `X ⊆ Y` and
`S ⊆ Y + Y` such that

* whenever `J ⊆ Y` and `J + J ⊆ I` with `#I ≤ m`, some pair has `S ⊆ I` and `J ⊆ X`;
* every pair has `#S ≤ m`, and either `#X ≤ m / log #Y` or at most `ε ^ 2 * #X ^ 2` pairs of
  elements of `X` have their sum outside `S`.
-/

public section

open Finset Real
open scoped Pointwise

namespace SumsetContainers

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Theorem 4.2 when `#Y ≤ 1`. The family consists of the pair `(Y, ∅)`. -/
private lemma exists_containers_of_card_le_one (m : ℕ) {Y : Finset G} (ε : ℝ) (hY : #Y ≤ 1) :
    ∃ 𝒜 : Finset (Finset G × Finset G),
      (#𝒜 : ℝ) ≤ exp (2 ^ 16 / ε ^ 2 * √m * log #Y ^ (3 / 2 : ℝ)) ∧
      (∀ p ∈ 𝒜, p.1 ⊆ Y ∧ p.2 ⊆ Y + Y) ∧
      (∀ J ⊆ Y, ∀ I : Finset G, J + J ⊆ I → #I ≤ m → ∃ p ∈ 𝒜, p.2 ⊆ I ∧ J ⊆ p.1) ∧
      ∀ p ∈ 𝒜, #p.2 ≤ m ∧
        (#p.1 * log #Y ≤ m ∨
          (#{b ∈ p.1 ×ˢ p.1 | b.1 + b.2 ∉ p.2} : ℝ) ≤ ε ^ 2 * #p.1 ^ 2) := by
  have hL : log #Y = 0 := by
    obtain h | h := Nat.le_one_iff_eq_zero_or_eq_one.1 hY <;> simp [h]
  exact ⟨{(Y, ∅)}, by simp [hL], by simp,
    fun J hJ I _ _ ↦ ⟨_, mem_singleton_self _, empty_subset _, hJ⟩, by simp [hL]⟩

/-- **Theorem 4.2** (containers for sumsets). -/
theorem exists_containers (m : ℕ) (Y : Finset G) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) :
    ∃ 𝒜 : Finset (Finset G × Finset G),
      (#𝒜 : ℝ) ≤ exp (2 ^ 16 / ε ^ 2 * √m * log #Y ^ (3 / 2 : ℝ)) ∧
      (∀ p ∈ 𝒜, p.1 ⊆ Y ∧ p.2 ⊆ Y + Y) ∧
      (∀ J ⊆ Y, ∀ I : Finset G, J + J ⊆ I → #I ≤ m → ∃ p ∈ 𝒜, p.2 ⊆ I ∧ J ⊆ p.1) ∧
      ∀ p ∈ 𝒜, #p.2 ≤ m ∧
        (#p.1 * log #Y ≤ m ∨
          (#{b ∈ p.1 ×ˢ p.1 | b.1 + b.2 ∉ p.2} : ℝ) ≤ ε ^ 2 * #p.1 ^ 2) := by
  obtain hY | hY := le_or_gt #Y 1
  · exact exists_containers_of_card_le_one m ε hY
  obtain hm | hm := le_or_gt (m : ℝ) (2 ^ 20 / ε ^ 2 * log #Y)
  · exact exists_containers_of_le hε hε' hY hm
  · exact exists_containers_of_lt hε hε' hY hm

end SumsetContainers
