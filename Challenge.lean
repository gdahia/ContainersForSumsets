/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Containers for sumsets: statements

Two results of Campos, *On the number of sets with a given doubling constant*, arXiv:1811.05793,
in terms of Mathlib.

* `SumsetContainers.exists_family_card_le_exp_forall_exists_subset`: Theorem 4.2, the container
  theorem for sumsets.
* `AsymmetricContainers.exists_forall_exists_fingerprint_subset`: Theorem 2.2, the variant of the
  asymmetric container lemma of Morris, Samotij and Saxton, for hypergraphs whose edges have the
  same number of vertices in `V₁`.
* `AsymmetricContainers.exists_forall_exists_fingerprint_subset_of_two_consts`: the same lemma
  with a separate constant for each of the two alternatives.
-/

public section

open Finset Real
open scoped Pointwise

namespace SumsetContainers

/-- **Theorem 4.2**. Let `Y` be a finite subset of an abelian group and `0 < ε < 1 / 4`. There is
a family of at most `exp (2 ^ 16 * ε⁻² * √m * (log |Y|) ^ (3 / 2))` pairs `(X, S)` with `X ⊆ Y`
and `S ⊆ Y + Y` such that

* whenever `J ⊆ Y` and `J + J ⊆ I` with `|I| ≤ m`, some pair has `S ⊆ I` and `J ⊆ X`;
* every pair has `|S| ≤ m`, and either `|X| ≤ m / log |Y|` or at most `ε ^ 2 * |X| ^ 2` pairs of
  elements of `X` have their sum outside `S`. -/
theorem exists_family_card_le_exp_forall_exists_subset {G : Type*} [AddCommGroup G]
    [DecidableEq G] (m : ℕ) (Y : Finset G) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) :
    ∃ 𝒜 : Finset (Finset G × Finset G),
      (#𝒜 : ℝ) ≤ exp (2 ^ 16 / ε ^ 2 * √m * log #Y ^ (3 / 2 : ℝ)) ∧
      (∀ p ∈ 𝒜, p.1 ⊆ Y ∧ p.2 ⊆ Y + Y) ∧
      (∀ J ⊆ Y, ∀ I : Finset G, J + J ⊆ I → #I ≤ m → ∃ p ∈ 𝒜, p.2 ⊆ I ∧ J ⊆ p.1) ∧
      ∀ p ∈ 𝒜, #p.2 ≤ m ∧
        (#p.1 * log #Y ≤ m ∨
          (#{b ∈ p.1 ×ˢ p.1 | b.1 + b.2 ∉ p.2} : ℝ) ≤ ε ^ 2 * #p.1 ^ 2) := by
  sorry

end SumsetContainers

namespace AsymmetricContainers

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- **Theorem 2.2** (asymmetric container lemma). Let `H` be a nonempty set of pairs `e` with
`e.1 ⊆ V₀`, `e.2 ⊆ V₁`, `|e.1| ≤ r₀` and `|e.2| = r₁`. Suppose that for all `T₀` and `T₁`, not
both empty, the number of `e ∈ H` with `T₀ ⊆ e.1` and `T₁ ⊆ e.2` is at most
`R * b ^ (|T₀| + |T₁| - 1) / (m ^ |T₀| * |V₁| ^ |T₁|) * |H|`, times `m / q` if `T₀` is nonempty.
Let `δ = 2 ^ (-(r₀ + r₁ + 1) * (r₀ + r₁)) / R`. Then there is a function `f` such that every
pair `(I, J)` with `J ⊆ V₁` and `|I| ≤ m` for which no `e ∈ H` has `e.1` disjoint from `I` and
`e.2 ⊆ J` has a fingerprint `S` with `S.1 ⊆ V₀ \ I`, `S.2 ⊆ J`, `|S.1| ≤ r₀ * b` and
`|S.2| ≤ r₁ * b`, whose container `(A, B) = f S` satisfies `A ⊆ I`, `J ⊆ B ⊆ V₁`, and `|A| ≥ δ * q`
or `|B| ≤ (1 - δ) * |V₁|`. Moreover `|A| ≥ δ * q` if `S.1` is nonempty. -/
theorem exists_forall_exists_fingerprint_subset {r₀ r₁ b m : ℕ} {R q : ℝ} {V₀ : Finset α}
    {V₁ : Finset β} {H : Finset (Finset α × Finset β)} (hH : H.Nonempty)
    (hV : ∀ e ∈ H, e.1 ⊆ V₀ ∧ e.2 ⊆ V₁) (hr : ∀ e ∈ H, #e.1 ≤ r₀ ∧ #e.2 = r₁) (hR : 0 < R)
    (hq : 0 < q) (hb : 0 < b) (hbm : b ≤ m) (hbV : b ≤ #V₁)
    (hdeg : ∀ (T₀ : Finset α) (T₁ : Finset β), T₀.Nonempty ∨ T₁.Nonempty →
      (#{e ∈ H | T₀ ⊆ e.1 ∧ T₁ ⊆ e.2} : ℝ) ≤
        R * b ^ (#T₀ + #T₁ - 1) / (m ^ #T₀ * #V₁ ^ #T₁) * #H *
          if T₀.Nonempty then m / q else 1) :
    ∃ f : Finset α × Finset β → Finset α × Finset β,
      ∀ (I : Finset α) (J : Finset β), J ⊆ V₁ → #I ≤ m →
        (∀ e ∈ H, ¬(Disjoint e.1 I ∧ e.2 ⊆ J)) →
        ∃ S : Finset α × Finset β, S.1 ⊆ V₀ \ I ∧ S.2 ⊆ J ∧ #S.1 ≤ r₀ * b ∧ #S.2 ≤ r₁ * b ∧
          (f S).1 ⊆ V₀ ∩ I ∧ J ⊆ (f S).2 ∧ (f S).2 ⊆ V₁ ∧
          (2⁻¹ ^ ((r₀ + r₁ + 1) * (r₀ + r₁)) / R * q ≤ #(f S).1 ∨
            (#(f S).2 : ℝ) ≤ (1 - 2⁻¹ ^ ((r₀ + r₁ + 1) * (r₀ + r₁)) / R) * #V₁) ∧
          (S.1.Nonempty → 2⁻¹ ^ ((r₀ + r₁ + 1) * (r₀ + r₁)) / R * q ≤ #(f S).1) := by
  sorry

/-- The asymmetric container lemma with the constants
`δ₀ = 2 ^ (-((r₀ + r₁ - 1) * (r₀ + r₁ + 2) + 1)) / R` and
`δ₁ = 2 ^ (-((r₁ - 1) * (r₀ + r₁ + 2) + 1)) / R`: the container `(A, B)` has `|A| ≥ δ₀ * q` or
`|B| ≤ (1 - δ₁) * |V₁|`. -/
theorem exists_forall_exists_fingerprint_subset_of_two_consts {r₀ r₁ b m : ℕ} {R q : ℝ}
    {V₀ : Finset α} {V₁ : Finset β} {H : Finset (Finset α × Finset β)} (hH : H.Nonempty)
    (hV : ∀ e ∈ H, e.1 ⊆ V₀ ∧ e.2 ⊆ V₁) (hr : ∀ e ∈ H, #e.1 ≤ r₀ ∧ #e.2 = r₁) (hR : 0 < R)
    (hq : 0 < q) (hb : 0 < b) (hbm : b ≤ m) (hbV : b ≤ #V₁)
    (hdeg : ∀ (T₀ : Finset α) (T₁ : Finset β), T₀.Nonempty ∨ T₁.Nonempty →
      (#{e ∈ H | T₀ ⊆ e.1 ∧ T₁ ⊆ e.2} : ℝ) ≤
        R * b ^ (#T₀ + #T₁ - 1) / (m ^ #T₀ * #V₁ ^ #T₁) * #H *
          if T₀.Nonempty then m / q else 1) :
    ∃ f : Finset α × Finset β → Finset α × Finset β,
      ∀ (I : Finset α) (J : Finset β), J ⊆ V₁ → #I ≤ m →
        (∀ e ∈ H, ¬(Disjoint e.1 I ∧ e.2 ⊆ J)) →
        ∃ S : Finset α × Finset β, S.1 ⊆ V₀ \ I ∧ S.2 ⊆ J ∧ #S.1 ≤ r₀ * b ∧ #S.2 ≤ r₁ * b ∧
          (f S).1 ⊆ V₀ ∩ I ∧ J ⊆ (f S).2 ∧ (f S).2 ⊆ V₁ ∧
          (2⁻¹ ^ ((r₀ + r₁ - 1) * (r₀ + r₁ + 2) + 1) / R * q ≤ #(f S).1 ∨
            (#(f S).2 : ℝ) ≤ (1 - 2⁻¹ ^ ((r₁ - 1) * (r₀ + r₁ + 2) + 1) / R) * #V₁) ∧
          (S.1.Nonempty → 2⁻¹ ^ ((r₀ + r₁ - 1) * (r₀ + r₁ + 2) + 1) / R * q ≤ #(f S).1) := by
  sorry

end AsymmetricContainers
