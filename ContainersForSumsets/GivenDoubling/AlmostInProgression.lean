/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Lemma

/-!
# Sets of integers that are almost contained in a progression

A finite set `J` of integers is almost in a progression, with parameters `τ` and `ℓ`, if removing
at most `τ` elements from `J` leaves a subset of an arithmetic progression with at most `ℓ` terms.
This is the structure in Theorems 1.2 and 5.1 of Campos, *On the number of sets with a given
doubling constant*.

## Main definitions

* `GivenDoubling.AlmostInProgression`: the set `J` is almost in a progression.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace GivenDoubling

/-- There is `T ⊆ J` with `#T ≤ τ` such that `J \ T` lies in an arithmetic progression with first
term `a`, difference `d` and `L` terms, where `L ≤ ℓ`. -/
def AlmostInProgression (J : Finset ℤ) (τ ℓ : ℝ) : Prop :=
  ∃ T ⊆ J, #T ≤ τ ∧ ∃ (a d : ℤ) (L : ℕ), L ≤ ℓ ∧ J \ T ⊆ a +ᵥ range L • {d}

/-- Being almost in a progression is monotone in both parameters. -/
lemma AlmostInProgression.mono {J : Finset ℤ} {τ τ' ℓ ℓ' : ℝ} (h : AlmostInProgression J τ ℓ)
    (hτ : τ ≤ τ') (hℓ : ℓ ≤ ℓ') : AlmostInProgression J τ' ℓ' := by
  obtain ⟨T, hT, hTτ, a, d, L, hL, hJ⟩ := h
  exact ⟨T, hT, hTτ.trans hτ, a, d, L, hL.trans hℓ, hJ⟩

end GivenDoubling
