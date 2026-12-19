/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# The constants of the asymptotic theorems

The explicit constants in the hypotheses of Theorems 1.1, 1.2 and 1.3 of Campos, *On the number of
sets with a given doubling constant*. `Challenge.lean` states the same definitions in the same
order.

## Main definitions

* `GivenDoubling.Count.C`: the constant of Theorems 1.1 and 1.3.
* `GivenDoubling.Structure.C`: the constant of Theorem 1.2.
-/

@[expose] public section

/-- The constant of Theorems 1.1 and 1.3. With `θ = min δ 1 / 32` it is
`2 ^ 38 + 2 * (2 ^ 9 / θ ^ 3) ^ 6 + 8 / θ ^ 2 + 2 ^ 7 / δ ^ 2`. -/
noncomputable def GivenDoubling.Count.C (δ : ℝ) : ℝ :=
  2 ^ 38 + 2 * (2 ^ 9 / (min δ 1 / 32) ^ 3) ^ 6 + 8 / (min δ 1 / 32) ^ 2 + 2 ^ 7 / δ ^ 2

/-- The constant of Theorem 1.2. -/
noncomputable def GivenDoubling.Structure.C (δ : ℝ) : ℝ :=
  2 ^ 120 + (2 ^ 18 / δ) ^ 6 + 16 / δ ^ 2
