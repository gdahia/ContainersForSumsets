/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# The constant of the asymptotic theorems

The explicit constant in the hypotheses of Theorems 1.1, 1.2 and 1.3 of Campos, *On the number of
sets with a given doubling constant*, as stated in `Challenge.lean`, which repeats this definition.
The library proves the theorems with the smaller constants `GivenDoubling.Count.C` and
`GivenDoubling.Structure.C`, each at most `GivenDoubling.C`.

## Main definitions

* `GivenDoubling.C`: the constant of Theorems 1.1, 1.2 and 1.3.
-/

@[expose] public section

/-- The constant of Theorems 1.1, 1.2 and 1.3. -/
noncomputable def GivenDoubling.C (δ : ℝ) : ℝ :=
  2 ^ 146 / min δ 1 ^ 18
