/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card

/-!
# Sets of integers that are almost contained in a progression

A finite set $J$ of integers is almost in a progression, with parameters $\tau$ and $\ell$, if
removing at most $\tau$ elements from $J$ leaves a subset of an arithmetic progression with at
most $\ell$ terms. This is the structure in Theorems 1.2 and 5.1 of Campos, *On the number of sets
with a given doubling constant*.
-/

@[expose] public section

open Finset

namespace GivenDoubling

/-- There is $T \subseteq J$ with $|T| \le \tau$ such that $J \setminus T$ lies in a progression
$a, a + d, \dots, a + (L - 1) d$ with $L \le \ell$. -/
def AlmostInProgression (J : Finset ℤ) (τ ℓ : ℝ) : Prop :=
  ∃ T ⊆ J, (#T : ℝ) ≤ τ ∧ ∃ (a d : ℤ) (L : ℕ), (L : ℝ) ≤ ℓ ∧
    J \ T ⊆ (range L).image fun i : ℕ ↦ a + i * d

/-- Being almost in a progression is monotone in both parameters. -/
lemma AlmostInProgression.mono {J : Finset ℤ} {τ τ' ℓ ℓ' : ℝ} (h : AlmostInProgression J τ ℓ)
    (hτ : τ ≤ τ') (hℓ : ℓ ≤ ℓ') : AlmostInProgression J τ' ℓ' := by
  obtain ⟨T, hT, hTτ, a, d, L, hL, hJ⟩ := h
  exact ⟨T, hT, hTτ.trans hτ, a, d, L, hL.trans hℓ, hJ⟩

end GivenDoubling
