/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.GivenDoubling.Constants
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ContainersForSumsets.GivenDoubling.CountAsymptotic
import ContainersForSumsets.GivenDoubling.CountAsymptotic.ErrorTerm
import ContainersForSumsets.GivenDoubling.StructureAsymptotic
import Mathlib.Tactic.TypeStar

/-!
# The number of sets with a given doubling

Proofs of the statements of `Challenge.lean` by the theorems of the library. The library proves
them with the constants `GivenDoubling.Count.C` and `GivenDoubling.Structure.C`, which are at most
the constant `GivenDoubling.C` of the statements.
-/

public section

open Finset Real
open scoped Pointwise

namespace GivenDoubling

/-- **Theorem 1.1**. Let `Y` be a finite set of integers, `0 < δ`, `2 ≤ K` and
`C δ * K * log #Y ^ 3 ≤ s`. Then at most `2 ^ (δ * s) * ⌊K * s / 2⌋₊.choose s` sets `J ⊆ Y`
with `#J = s` have `#(J + J) ≤ K * s`. -/
theorem card_filter_le_two_pow_mul_choose_int' (Y : Finset ℤ) {s : ℕ} {δ K : ℝ} (hδ : 0 < δ)
    (hK : 2 ≤ K) (hs : C δ * K * log #Y ^ 3 ≤ s) :
    #{J ∈ Y.powersetCard s | #(J + J) ≤ K * s} ≤
      (2 : ℝ) ^ (δ * s) * ⌊K * s / 2⌋₊.choose s :=
  card_filter_le_two_pow_mul_choose_int Y hδ hK
    (mul_mul_pow_le_of_le (by grind) (log_natCast_nonneg _) (Count.C_le_C hδ) hs)

open Classical in
/-- **Theorem 1.2**. Let `0 < δ`, `2 ≤ K` and `C δ * K * log n ^ 3 ≤ s`. Among the sets
`J ⊆ Icc 1 n` with `#J = s` and `#(J + J) ≤ K * s`, the number of those for which no `T ⊆ J` with
`#T ≤ δ * s` leaves `J \ T` inside an arithmetic progression with at most `(1 + δ) * (K * s / 2)`
terms is at most `δ` times the number of all of them. -/
theorem card_filter_not_exists_progression_le_mul' {n s : ℕ} {δ K : ℝ} (hδ : 0 < δ) (hK : 2 ≤ K)
    (hs : C δ * K * log n ^ 3 ≤ s) :
    #{J ∈ (Icc (1 : ℤ) n).powersetCard s | #(J + J) ≤ K * s ∧
        ¬∃ T ⊆ J, #T ≤ δ * s ∧ ∃ (a d : ℤ) (L : ℕ), L ≤ (1 + δ) * (K * s / 2) ∧
          J \ T ⊆ a +ᵥ range L • {d}} ≤
      δ * #{J ∈ (Icc (1 : ℤ) n).powersetCard s | #(J + J) ≤ K * s} :=
  card_filter_not_exists_progression_le_mul hδ hK
    (mul_mul_pow_le_of_le (by grind) (log_natCast_nonneg _) (Structure.C_le_C hδ) hs)

/-- **Theorem 1.3**. Let `Y` be a finite subset of an abelian group, `0 < δ`, `2 ≤ K` and
`C δ * K * log #Y ^ 3 ≤ s`, and let `β` bound the size of every finite subgroup with at most
`(1 + δ) * (K * s)` elements. Then at most `2 ^ (δ * s) * ⌊(K * s + β) / 2⌋₊.choose s` sets `J ⊆ Y`
with `#J = s` have `#(J + J) ≤ K * s`. -/
theorem card_filter_le_two_pow_mul_choose' {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Y : Finset G) {s β : ℕ} {δ K : ℝ} (hδ : 0 < δ) (hK : 2 ≤ K)
    (hs : C δ * K * log #Y ^ 3 ≤ s)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite →
      Nat.card H ≤ (1 + δ) * (K * s) → Nat.card H ≤ β) :
    #{J ∈ Y.powersetCard s | #(J + J) ≤ K * s} ≤
      (2 : ℝ) ^ (δ * s) * ⌊(K * s + β) / 2⌋₊.choose s :=
  card_filter_le_two_pow_mul_choose Y hδ hK
    (mul_mul_pow_le_of_le (by grind) (log_natCast_nonneg _) (Count.C_le_C hδ) hs) hβ

end GivenDoubling
