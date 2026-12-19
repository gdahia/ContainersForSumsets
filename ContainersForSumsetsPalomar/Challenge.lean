/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.TypeStar

/-!
# The number of sets with a given doubling

Theorems 1.1, 1.2 and 1.3 of Campos, *On the number of sets with a given doubling constant*,
arXiv:1811.05793.

The proofs are in `Solution.lean`.
-/

@[expose] public section

open Finset Real
open scoped Pointwise

/-- The constant of Theorems 1.1 and 1.3. With `θ = min δ 1 / 32` it is
`2 ^ 38 + 2 * (2 ^ 9 / θ ^ 3) ^ 6 + 8 / θ ^ 2 + 2 ^ 7 / δ ^ 2`. -/
noncomputable def GivenDoubling.Count.C (δ : ℝ) : ℝ :=
  2 ^ 38 + 2 * (2 ^ 9 / (min δ 1 / 32) ^ 3) ^ 6 + 8 / (min δ 1 / 32) ^ 2 + 2 ^ 7 / δ ^ 2

/-- The constant of Theorem 1.2. -/
noncomputable def GivenDoubling.Structure.C (δ : ℝ) : ℝ :=
  2 ^ 120 + (2 ^ 18 / δ) ^ 6 + 16 / δ ^ 2

namespace GivenDoubling

/-- **Theorem 1.1**. Let `Y` be a finite set of integers, `0 < δ`, `2 ≤ K` and
`Count.C δ * K * log #Y ^ 3 ≤ s`. Then at most `2 ^ (δ * s) * ⌊K * s / 2⌋₊.choose s` sets `J ⊆ Y`
with `#J = s` have `#(J + J) ≤ K * s`. -/
theorem card_filter_le_two_pow_mul_choose_int' (Y : Finset ℤ) {s : ℕ} {δ K : ℝ} (hδ : 0 < δ)
    (hK : 2 ≤ K) (hs : Count.C δ * K * log #Y ^ 3 ≤ s) :
    #{J ∈ Y.powersetCard s | #(J + J) ≤ K * s} ≤
      (2 : ℝ) ^ (δ * s) * ⌊K * s / 2⌋₊.choose s := by
  sorry

open Classical in
/-- **Theorem 1.2**. Let `0 < δ`, `2 ≤ K` and `Structure.C δ * K * log n ^ 3 ≤ s`. Among the sets
`J ⊆ Icc 1 n` with `#J = s` and `#(J + J) ≤ K * s`, the number of those for which no `T ⊆ J` with
`#T ≤ δ * s` leaves `J \ T` inside an arithmetic progression with at most `(1 + δ) * (K * s / 2)`
terms is at most `δ` times the number of all of them. -/
theorem card_filter_not_exists_progression_le_mul' {n s : ℕ} {δ K : ℝ} (hδ : 0 < δ) (hK : 2 ≤ K)
    (hs : Structure.C δ * K * log n ^ 3 ≤ s) :
    #{J ∈ (Icc (1 : ℤ) n).powersetCard s | #(J + J) ≤ K * s ∧
        ¬∃ T ⊆ J, #T ≤ δ * s ∧ ∃ (a d : ℤ) (L : ℕ), L ≤ (1 + δ) * (K * s / 2) ∧
          J \ T ⊆ (range L).image fun i : ℕ ↦ a + i * d} ≤
      δ * #{J ∈ (Icc (1 : ℤ) n).powersetCard s | #(J + J) ≤ K * s} := by
  sorry

/-- **Theorem 1.3**. Let `Y` be a finite subset of an abelian group, `0 < δ`, `2 ≤ K` and
`Count.C δ * K * log #Y ^ 3 ≤ s`, and let `β` bound the size of every finite subgroup with at most
`(1 + δ) * (K * s)` elements. Then at most `2 ^ (δ * s) * ⌊(K * s + β) / 2⌋₊.choose s` sets `J ⊆ Y`
with `#J = s` have `#(J + J) ≤ K * s`. -/
theorem card_filter_le_two_pow_mul_choose' {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Y : Finset G) {s β : ℕ} {δ K : ℝ} (hδ : 0 < δ) (hK : 2 ≤ K)
    (hs : Count.C δ * K * log #Y ^ 3 ≤ s)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite →
      Nat.card H ≤ (1 + δ) * (K * s) → Nat.card H ≤ β) :
    #{J ∈ Y.powersetCard s | #(J + J) ≤ K * s} ≤
      (2 : ℝ) ^ (δ * s) * ⌊(K * s + β) / 2⌋₊.choose s := by
  sorry

end GivenDoubling
