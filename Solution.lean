/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import ContainersForSumsets.Hypergraph.Containers
import ContainersForSumsets.Sumset.Containers

/-!
# Containers for sumsets: proofs

Proofs of the statements of `Challenge.lean` from the library.
-/

public section

open Finset Real
open scoped Pointwise

namespace SumsetContainers

theorem exists_family_card_le_exp_forall_exists_subset {G : Type*} [AddCommGroup G]
    [DecidableEq G] (m : ℕ) (Y : Finset G) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) :
    ∃ 𝒜 : Finset (Finset G × Finset G),
      (#𝒜 : ℝ) ≤ exp (2 ^ 16 / ε ^ 2 * √m * log #Y ^ (3 / 2 : ℝ)) ∧
      (∀ p ∈ 𝒜, p.1 ⊆ Y ∧ p.2 ⊆ Y + Y) ∧
      (∀ J ⊆ Y, ∀ I : Finset G, J + J ⊆ I → #I ≤ m → ∃ p ∈ 𝒜, p.2 ⊆ I ∧ J ⊆ p.1) ∧
      ∀ p ∈ 𝒜, #p.2 ≤ m ∧
        (#p.1 * log #Y ≤ m ∨
          (#{b ∈ p.1 ×ˢ p.1 | b.1 + b.2 ∉ p.2} : ℝ) ≤ ε ^ 2 * #p.1 ^ 2) :=
  exists_containers m Y hε hε'

end SumsetContainers

namespace AsymmetricContainers

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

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
          (S.1.Nonempty → 2⁻¹ ^ ((r₀ + r₁ + 1) * (r₀ + r₁)) / R * q ≤ #(f S).1) :=
  exists_container_of_fingerprint' hH hV hr hR hq hb hbm hbV hdeg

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
          (S.1.Nonempty → 2⁻¹ ^ ((r₀ + r₁ - 1) * (r₀ + r₁ + 2) + 1) / R * q ≤ #(f S).1) :=
  exists_container_of_fingerprint hH hV hr hR hq hb hbm hbV hdeg

end AsymmetricContainers
