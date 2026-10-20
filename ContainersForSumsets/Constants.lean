/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The constants of the main theorems

The explicit constants in the statements of the main theorems of Campos, *On the number of sets
with a given doubling constant*: the factor $\lambda$ of Theorem 4.1, the constants $C(\delta)$ of
Theorems 1.1, 1.2 and 1.3, and the constant $\delta$ of the asymmetric container lemma
(Theorem 2.2). `Challenge.lean` states the same definitions in the same order.
-/

@[expose] public section

open Real

/-- The factor $\lambda = \min\{K / (K - 2), \log s\}$ of Theorem 4.1. For $K \le 2$ it is
$\log s$, which is the value of the minimum at $K = 2$, where $K / (K - 2)$ is infinite. -/
noncomputable def GivenDoubling.lambda (K : ℝ) (s : ℕ) : ℝ :=
  if 2 < K then min (K / (K - 2)) (log s) else log s

/-- The constant $C(\delta)$ of Theorems 1.1 and 1.3,
$C = 2^{38} + 2 (2^9 / \theta^3)^6 + 8 / \theta^2 + 2^7 / \delta^2$ with
$\theta = \min(\delta, 1) / 32$. -/
noncomputable def GivenDoubling.Count.C (δ : ℝ) : ℝ :=
  2 ^ 38 + 2 * (2 ^ 9 / (min δ 1 / 32) ^ 3) ^ 6 + 8 / (min δ 1 / 32) ^ 2 + 2 ^ 7 / δ ^ 2

/-- The constant $C(\delta) = 2^{120} + (2^{18} / \delta)^6 + 16 / \delta^2$ of Theorem 1.2. -/
noncomputable def GivenDoubling.Structure.C (δ : ℝ) : ℝ :=
  2 ^ 120 + (2 ^ 18 / δ) ^ 6 + 16 / δ ^ 2

/-- The constant $\delta = 2^{-(r_0 + r_1 + 1)(r_0 + r_1)} / R$ of the asymmetric container
lemma. -/
noncomputable def AsymmetricContainers.delta (r₀ r₁ : ℕ) (R : ℝ) : ℝ :=
  2⁻¹ ^ ((r₀ + r₁ + 1) * (r₀ + r₁)) / R
