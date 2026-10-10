/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# Degree thresholds of the container algorithm

The algorithm starts from a hypergraph whose edges have at most `r₀` vertices in `V₀` and
exactly `r₁` vertices in `V₁`. Round `s` removes one vertex from every edge it keeps: a vertex of
`V₁` when `s < r₁` and a vertex of `V₀` afterwards. This file defines the bounds on the degrees
and on the number of edges of the hypergraph before round `s`.

## Main definitions

* `Params`: the parameters `r₀`, `r₁`, `b`, `m`, `|V₁|`, `e(H)`, `R` and `q`.
* `Params.side s`: `|V₁|` if `s < r₁` and `m` otherwise.
* `Params.ratio s`: `(b / |V₁|) ^ min s r₁ * (b / m) ^ (s - r₁)`.
* `Params.weight ℓ₀ ℓ₁`: the bound assumed on the degree of a pair with `ℓ₀` vertices in `V₀`
  and `ℓ₁` in `V₁`.
* `Params.bound s ℓ₀ ℓ₁`: the bound on the same degree before round `s`.
* `Params.edgeBound s`: the number of edges required before round `s`.
-/

@[expose] public section

namespace AsymmetricContainers

/-- The parameters of the asymmetric container lemma. -/
structure Params where
  /-- The edges have at most `r₀` vertices in `V₀`. -/
  r₀ : ℕ
  /-- The edges have exactly `r₁` vertices in `V₁`. -/
  r₁ : ℕ
  /-- The number of vertices selected in a round. -/
  b : ℕ
  /-- The bound on the size of the first set of an independent pair. -/
  m : ℕ
  /-- The number of vertices of `V₁`. -/
  v₁ : ℕ
  /-- The number of edges. -/
  e : ℕ
  /-- The constant in the degree condition. -/
  R : ℝ
  /-- The parameter `q` in the degree condition. -/
  q : ℝ

namespace Params

variable (P : Params)

/-- The size `|V₁|` or `m` attached to the side from which round `s` removes vertices. -/
def side (s : ℕ) : ℝ :=
  if s < P.r₁ then P.v₁ else P.m

/-- `(b / |V₁|) ^ min s r₁ * (b / m) ^ (s - r₁)`. -/
noncomputable def ratio (s : ℕ) : ℝ :=
  (P.b / P.v₁) ^ min s P.r₁ * (P.b / P.m) ^ (s - P.r₁)

/-- The assumed bound `R * b ^ (ℓ₀ + ℓ₁ - 1) / (m ^ ℓ₀ * |V₁| ^ ℓ₁) * e(H)`, with the
additional factor `m / q` when `ℓ₀ > 0`, on the degree of a pair with `ℓ₀` vertices in `V₀` and
`ℓ₁` vertices in `V₁`. -/
noncomputable def weight (ℓ₀ ℓ₁ : ℕ) : ℝ :=
  P.R * P.b ^ (ℓ₀ + ℓ₁ - 1) / (P.m ^ ℓ₀ * P.v₁ ^ ℓ₁) * P.e * if 0 < ℓ₀ then P.m / P.q else 1

/-- The bound on the degree of a pair with `ℓ₀` vertices in `V₀` and `ℓ₁` vertices in `V₁` in
the hypergraph before round `s`. -/
noncomputable def bound (s ℓ₀ ℓ₁ : ℕ) : ℝ :=
  2 ^ s * P.ratio s * P.weight ℓ₀ ℓ₁

/-- The number of edges `2 ^ (-s * (r₀ + r₁ + 1)) * ratio s * e(H)` that the hypergraph before
round `s` must have for the algorithm to reach round `s`. -/
noncomputable def edgeBound (s : ℕ) : ℝ :=
  2⁻¹ ^ (s * (P.r₀ + P.r₁ + 1)) * P.ratio s * P.e

end Params

/-- The constant `δ₀ = 2 ^ (-((r₀ + r₁ - 1) * (r₀ + r₁ + 2) + 1)) / R`: a container whose first
set is nonempty has at least `δ₀ * q` elements in it. -/
noncomputable def growConst (r₀ r₁ : ℕ) (R : ℝ) : ℝ :=
  2⁻¹ ^ ((r₀ + r₁ - 1) * (r₀ + r₁ + 2) + 1) / R

/-- The constant `δ₁ = 2 ^ (-((r₁ - 1) * (r₀ + r₁ + 2) + 1)) / R`: a container whose first set
is empty misses at least `δ₁ * |V₁|` elements of `V₁`. -/
noncomputable def shrinkConst (r₀ r₁ : ℕ) (R : ℝ) : ℝ :=
  2⁻¹ ^ ((r₁ - 1) * (r₀ + r₁ + 2) + 1) / R

end AsymmetricContainers
