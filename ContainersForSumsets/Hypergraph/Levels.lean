/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# Degree thresholds of the container algorithm

The algorithm starts from a hypergraph whose edges have at most $r_0$ vertices in $V_0$ and
exactly $r_1$ vertices in $V_1$. Round $s$ removes one vertex from every edge it keeps: a vertex
of $V_1$ when $s < r_1$ and a vertex of $V_0$ afterwards. This file defines the bounds on the
degrees and on the number of edges of the hypergraph before round $s$.

## Main definitions

* `Params`: the parameters $r_0$, $r_1$, $b$, $m$, $|V_1|$, $e(H)$, $R$ and $q$.
* `Params.side s`: $|V_1|$ if $s < r_1$ and $m$ otherwise.
* `Params.ratio s`: $(b / |V_1|)^{\min(s, r_1)} (b / m)^{s - r_1}$.
* `Params.initDegBound ℓ₀ ℓ₁`: the bound assumed on the degree of a pair with $\ell_0$ vertices
  in $V_0$ and $\ell_1$ vertices in $V_1$.
* `Params.degBound s ℓ₀ ℓ₁`: the bound on the same degree before round $s$.
* `Params.edgeBound s`: the number of edges required before round $s$.
* `delta₀` and `delta₁`: the constants $\delta_0$ and $\delta_1$ of the two alternatives
  of the container lemma.
-/

@[expose] public section

namespace AsymmetricContainers

/-- The parameters of the asymmetric container lemma. -/
structure Params where
  /-- The edges have at most $r_0$ vertices in $V_0$. -/
  r₀ : ℕ
  /-- The edges have exactly $r_1$ vertices in $V_1$. -/
  r₁ : ℕ
  /-- The number of vertices selected in a round. -/
  b : ℕ
  /-- The bound on the size of the first set of an independent pair. -/
  m : ℕ
  /-- The number of vertices of $V_1$. -/
  v₁ : ℕ
  /-- The number of edges. -/
  e : ℕ
  /-- The constant in the degree condition. -/
  R : ℝ
  /-- The parameter $q$ in the degree condition. -/
  q : ℝ

namespace Params

variable (P : Params)

/-- The size $|V_1|$ or $m$ attached to the side from which round $s$ removes vertices. -/
def side (s : ℕ) : ℝ :=
  if s < P.r₁ then P.v₁ else P.m

/-- The ratio $(b / |V_1|)^{\min(s, r_1)} (b / m)^{s - r_1}$. -/
noncomputable def ratio (s : ℕ) : ℝ :=
  (P.b / P.v₁) ^ min s P.r₁ * (P.b / P.m) ^ (s - P.r₁)

/-- The bound $R b^{\ell_0 + \ell_1 - 1} e(H) / (m^{\ell_0} |V_1|^{\ell_1})$, with the additional
factor $m / q$ when $\ell_0 > 0$, assumed on the degree of a pair with $\ell_0$ vertices in $V_0$
and $\ell_1$ vertices in $V_1$. -/
noncomputable def initDegBound (ℓ₀ ℓ₁ : ℕ) : ℝ :=
  P.R * P.b ^ (ℓ₀ + ℓ₁ - 1) / (P.m ^ ℓ₀ * P.v₁ ^ ℓ₁) * P.e * if 0 < ℓ₀ then P.m / P.q else 1

/-- The product of $2^s$, `ratio s` and `initDegBound ℓ₀ ℓ₁`. It bounds the degree of a pair with
$\ell_0$ vertices in $V_0$ and $\ell_1$ vertices in $V_1$ in the hypergraph before round $s$. -/
noncomputable def degBound (s ℓ₀ ℓ₁ : ℕ) : ℝ :=
  2 ^ s * P.ratio s * P.initDegBound ℓ₀ ℓ₁

/-- The product of $2^{-s (r_0 + r_1 + 1)}$, `ratio s` and $e(H)$. The hypergraph before round
$s$ has at least this many edges when the algorithm reaches round $s$. -/
noncomputable def edgeBound (s : ℕ) : ℝ :=
  2⁻¹ ^ (s * (P.r₀ + P.r₁ + 1)) * P.ratio s * P.e

end Params

/-- The constant $\delta_0 = 2^{-((r_0 + r_1 - 1)(r_0 + r_1 + 2) + 1)} / R$. A container whose
first set is nonempty has at least $\delta_0 q$ elements in it. -/
noncomputable def delta₀ (r₀ r₁ : ℕ) (R : ℝ) : ℝ :=
  2⁻¹ ^ ((r₀ + r₁ - 1) * (r₀ + r₁ + 2) + 1) / R

/-- The constant $\delta_1 = 2^{-((r_1 - 1)(r_0 + r_1 + 2) + 1)} / R$. A container whose first
set is empty misses at least $\delta_1 |V_1|$ elements of $V_1$. -/
noncomputable def delta₁ (r₀ r₁ : ℕ) (R : ℝ) : ℝ :=
  2⁻¹ ^ ((r₁ - 1) * (r₀ + r₁ + 2) + 1) / R

end AsymmetricContainers
