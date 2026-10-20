/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Int.Interval
public import ContainersForSumsets.GivenDoubling.AlmostInProgression
import Mathlib.Algebra.Group.Pointwise.Finset.Interval
import Mathlib.Data.Finset.Powerset

/-!
# Subsets of an interval of integers

Two facts about subsets of $\{1, \dots, N\}$ used in the proof of Theorem 5.1 of Campos, *On the
number of sets with a given doubling constant*. Such a set lies in a progression with $N$ terms,
and its sumset has at most $2N$ elements. The second fact gives the lower bound $\binom{N}{s}$ for
the number of sets $J \subseteq \{1, \dots, n\}$ with $|J| = s$ and $|J + J| \le K s$ when
$N \le n$ and $2N \le K s$.
-/

public section

open Finset
open scoped Pointwise

namespace GivenDoubling

/-- A subset of $\{1, \dots, n\}$ is almost in a progression with parameters $\tau \ge 0$ and
$\ell \ge n$. -/
lemma almostInProgression_of_subset_Icc {J : Finset ℤ} {n : ℕ} {τ ℓ : ℝ} (hJ : J ⊆ Icc 1 n)
    (hτ : 0 ≤ τ) (hn : n ≤ ℓ) : AlmostInProgression J τ ℓ := by
  refine ⟨∅, empty_subset _, by simpa using hτ, 1, 1, n, hn, ?_⟩
  intro z hz
  obtain ⟨h₁, h₂⟩ := mem_Icc.1 (hJ (sdiff_subset hz))
  exact mem_image.2 ⟨(z - 1).toNat, mem_range.2 (by grind), by grind⟩

/-- The sumset of a subset of $\{1, \dots, N\}$ has at most $2N$ elements. -/
private lemma card_add_self_le_of_subset_Icc {J : Finset ℤ} {N : ℕ} (hJ : J ⊆ Icc 1 N) :
    #(J + J) ≤ 2 * N := by
  refine (card_le_card ((add_subset_add hJ hJ).trans (Icc_add_Icc_subset _ _ _ _))).trans ?_
  rw [Int.card_Icc]
  grind

/-- If $N \le n$ and $2N \le K s$, then there are at least $\binom{N}{s}$ sets
$J \subseteq \{1, \dots, n\}$ with $|J| = s$ and $|J + J| \le K s$. -/
lemma choose_le_card_of_forall_mem {n s N : ℕ} {K : ℝ} (hN : N ≤ n) (hK : (2 * N : ℝ) ≤ K * s)
    {𝒥 : Finset (Finset ℤ)}
    (h : ∀ J ⊆ Icc (1 : ℤ) n, #J = s → (#(J + J) : ℝ) ≤ K * s → J ∈ 𝒥) : N.choose s ≤ #𝒥 := by
  refine (by simp : N.choose s = #((Icc (1 : ℤ) N).powersetCard s)).trans_le (card_le_card ?_)
  intro J hJ
  obtain ⟨hJN, rfl⟩ := mem_powersetCard.1 hJ
  exact h J (hJN.trans (Icc_subset_Icc_right (mod_cast hN))) rfl
    ((mod_cast card_add_self_le_of_subset_Icc hJN : (#(J + J) : ℝ) ≤ 2 * N).trans hK)

end GivenDoubling
