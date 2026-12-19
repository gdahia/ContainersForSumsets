/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ContainersForSumsets.PopularSums.MissingSums
import ContainersForSumsets.Sumset.Containers
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Covering the sets with small sumset by containers

The first step of the proof of Theorem 4.1 of Campos, *On the number of sets with a given
doubling constant*. Let `Y` be a finite subset of an abelian group with `2 ≤ log #Y`, let `T` be a
real number and `0 < ε < 1 / 4` with `2 ≤ ε * T`, and let `β` bound the size of every finite
subgroup with at most `(1 + 4 * ε) * T` elements. The number of sets `J ⊆ Y` with `#J = s` and
`#(J + J) ≤ T` is at most `exp (2 ^ 16 / ε ^ 2 * √⌊T⌋₊ * log #Y ^ (3 / 2))` times
`⌊(1 / 2 + ε) * (T + β)⌋₊.choose s`.

Every such `J` lies in the first component of a pair of the container theorem with `m = ⌊T⌋₊`, and
the supersaturation result for sums outside a set shows that this component has at most
`(1 / 2 + ε) * (T + β)` elements.
-/

public section

open Finset Real
open scoped Pointwise

namespace GivenDoubling

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- If every `J ⊆ Y` with `#(J + J) ≤ m` lies in the first component of a pair in `𝒜`, and these
components have at most `M` elements, then at most `#𝒜 * M.choose s` sets `J ⊆ Y` have `#J = s` and
`#(J + J) ≤ m`. -/
private lemma card_filter_le_card_mul_choose {m s M : ℕ} {Y : Finset G}
    {𝒜 : Finset (Finset G × Finset G)}
    (h𝒜 : ∀ J ⊆ Y, ∀ I : Finset G, J + J ⊆ I → #I ≤ m → ∃ X S, (X, S) ∈ 𝒜 ∧ S ⊆ I ∧ J ⊆ X)
    (hM : ∀ X S, (X, S) ∈ 𝒜 → #X ≤ M) :
    #{J ∈ Y.powersetCard s | #(J + J) ≤ m} ≤ #𝒜 * M.choose s := by
  have h : {J ∈ Y.powersetCard s | #(J + J) ≤ m} ⊆ 𝒜.biUnion fun (X, _) ↦ X.powersetCard s := by
    intro J
    simp only [mem_filter, mem_powersetCard, mem_biUnion]
    rintro ⟨⟨hJY, hJs⟩, hJm⟩
    obtain ⟨X, S, hp, -, hJX⟩ := h𝒜 J hJY (J + J) Subset.rfl hJm
    exact ⟨(X, S), hp, hJX, hJs⟩
  grw [h, card_biUnion_le, ← smul_eq_mul]
  apply sum_le_card_nsmul
  rintro ⟨X, S⟩ hp
  grw [card_powersetCard, hM X S hp]

/-- A pair `(B, A)` of the container theorem with `m ≤ T` has `#B ≤ (1 / 2 + ε) * (T + β)`. Here
`L` stands for `log #Y`. -/
private lemma card_le_half_add_mul {A B : Finset G} {m β : ℕ} {T ε L : ℝ} (hε : 0 < ε)
    (hε' : ε < 1 / 4) (hL : 2 ≤ L) (hm : m ≤ T) (hT : 2 ≤ ε * T)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite → Nat.card H ≤ (1 + 4 * ε) * T →
      Nat.card H ≤ β)
    (hA : #A ≤ m)
    (h : #B * L ≤ m ∨ #((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A) ≤ ε ^ 2 * #B ^ 2) :
    #B ≤ (1 / 2 + ε) * (T + β) := by
  have hAT : #A ≤ T := by grw [hA, hm]
  have hhalf : T / 2 ≤ (1 / 2 + ε) * (T + β) := by
    grind [mul_nonneg hε.le (by grind : 0 ≤ T), mul_nonneg hε.le β.cast_nonneg,
      (β.cast_nonneg : (0 : ℝ) ≤ β)]
  obtain h | h := h
  · grind [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg #B)]
  obtain hB | hB := lt_or_ge (ε * #B) 1
  · grw [← hhalf]
    exact le_of_mul_le_mul_left (by grind) hε
  grw [← hAT]
  refine PopularSums.card_le_of_card_filter_add_notMem_le hε hε'.le hB ?_ h
  intro H hH hHA
  exact hβ H hH (by grw [hHA, hAT])

/-- The number of sets `J ⊆ Y` with `#J = s` and `#(J + J) ≤ T` is at most the bound for the number
of pairs of the container theorem times the number of subsets with `s` elements of a container,
where `β` bounds the size of the finite subgroups with at most `(1 + 4 * ε) * T` elements. -/
lemma card_le_exp_mul_choose_floor_of_containers (Y : Finset G) (s : ℕ) {β : ℕ} {T ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1 / 4) (hY : 2 ≤ log #Y) (hT : 2 ≤ ε * T)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite → Nat.card H ≤ (1 + 4 * ε) * T →
      Nat.card H ≤ β) :
    #{J ∈ Y.powersetCard s | #(J + J) ≤ T} ≤
      exp (2 ^ 16 / ε ^ 2 * √⌊T⌋₊ * log #Y ^ (3 / 2 : ℝ)) *
        ⌊(1 + 2 * ε) * ((T + β) / 2)⌋₊.choose s := by
  have hT0 : 0 ≤ T := by nlinarith
  obtain ⟨𝒜, h𝒜, hsize, hcover⟩ :=
    SumsetContainers.exists_family_card_le_exp_forall_exists_subset ⌊T⌋₊ Y hε hε'
  have hM : ∀ X S, (X, S) ∈ 𝒜 → #X ≤ ⌊(1 + 2 * ε) * ((T + β) / 2)⌋₊ := by
    intro X S hp
    obtain ⟨-, -, hA, hB⟩ := hsize X S hp
    apply Nat.le_floor
    grw [card_le_half_add_mul hε hε' hY (Nat.floor_le hT0) hT hβ hA hB]
    grind
  simp_rw [← Nat.le_floor_iff hT0]
  grw [card_filter_le_card_mul_choose hcover hM, Nat.cast_mul, h𝒜]

end GivenDoubling
