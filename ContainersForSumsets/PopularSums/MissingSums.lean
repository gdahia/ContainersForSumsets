/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.Convolution
public import Mathlib.SetTheory.Cardinal.Finite
import ContainersForSumsets.PopularSums.LowerBound
import ContainersForSumsets.PopularSums.MissingSums.Numerics
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Supersaturation for sums outside a set

A form of Corollary 3.2 of Campos, *On the number of sets with a given doubling constant*. Let
$A$ and $B$ be finite subsets of an abelian group, let $0 < \varepsilon \le 1/4$ with
$\varepsilon |B| \ge 1$, and let $\beta$ bound the size of every finite subgroup with at most
$(1 + 4 \varepsilon) |A|$ elements. If at most $\varepsilon^2 |B|^2$ pairs of elements of $B$ have
their sum outside $A$, then $|B| \le (1/2 + \varepsilon) (|A| + \beta)$.

The paper states the contrapositive for $\varepsilon < 1/2$ and without the hypothesis
$\varepsilon |B| \ge 1$. Its proof applies Theorem 3.1 with $t = \varepsilon |B|$, which need not
be an integer. Here $t = \lceil \varepsilon |B| \rceil$, and the two hypotheses pay for the
rounding.
-/

public section

open Finset
open scoped Pointwise

namespace PopularSums

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The number of pairs of elements of $B$ is at most the number of pairs with sum outside $A$
plus $|A| |B|$. -/
private lemma card_mul_card_le_card_filter_add_notMem_add (A B : Finset G) :
    #B * #B ≤ #((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A) + #A * #B := by
  rw [← card_product B B,
    ← card_filter_add_card_filter_not (s := B ×ˢ B) fun (a, b) ↦ a + b ∉ A]
  refine Nat.add_le_add_left ?_ _
  simp only [not_not]
  rw [← sum_card_fiberwise_eq_card_filter, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun x _ ↦ addConvolution_le_card_left

/-- The sum over $x$ of the minimum of $t$ and the number of representations of $x$ as a sum of
two elements of $B$ is at most $t |A|$ plus the number of pairs with sum outside $A$. -/
lemma sum_min_addConvolution_le_mul_card_add (A B : Finset G) (t : ℕ) :
    ∑ x ∈ B + B, min (B.addConvolution B x) t ≤
      t * #A + #((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A) := by
  rw [← sum_filter_add_sum_filter_not (B + B) (· ∈ A)]
  refine add_le_add ?_ ?_
  · refine (sum_le_card_nsmul _ _ t fun x _ ↦ min_le_right _ _).trans ?_
    rw [smul_eq_mul, mul_comm, filter_mem_eq_inter]
    exact Nat.mul_le_mul_left t (card_le_card inter_subset_right)
  · refine (sum_le_sum fun x _ ↦ min_le_left _ _).trans ?_
    refine (sum_card_fiberwise_eq_card_filter (B ×ˢ B) _ fun (a, b) ↦ a + b).trans_le ?_
    exact card_le_card fun p hp ↦ by grind

omit [DecidableEq G] in
/-- Let $\beta$ bound the size of every finite subgroup with at most $(1 + 4 \varepsilon) |A|$
elements. If $W$ generates a finite subgroup $H$ with $|H| + |W| \le 2 |B|$, then $|W|$ is at most
the maximum of $\beta$ and the integer part of $2 |B| - (1 + 4 \varepsilon) |A|$. -/
private lemma card_le_max_floor_of_card_closure_add_card_le {A B W : Finset G} {ε : ℝ} {β : ℕ}
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite → (Nat.card H : ℝ) ≤ (1 + 4 * ε) * #A →
      Nat.card H ≤ β)
    (hfin : (AddSubgroup.closure (W : Set G) : Set G).Finite)
    (hW : Nat.card (AddSubgroup.closure (W : Set G)) + #W ≤ #B + #B) :
    #W ≤ max β ⌊2 * (#B : ℝ) - (1 + 4 * ε) * #A⌋₊ := by
  have hle : #W ≤ Nat.card (AddSubgroup.closure (W : Set G)) := by
    simpa using Nat.card_mono hfin AddSubgroup.subset_closure
  obtain h | h := le_or_gt (Nat.card (AddSubgroup.closure (W : Set G)) : ℝ) ((1 + 4 * ε) * #A)
  · exact le_max_of_le_left (hle.trans (hβ _ hfin h))
  · refine le_max_of_le_right (Nat.le_floor ?_)
    have h' := (Nat.cast_le (α := ℝ)).2 hW
    push_cast at h'
    linarith

/-- Theorem 3.1 for $U = V = B$, after discarding the sums in $A$. The number of pairs of
elements of $B$ with sum outside $A$ is at least $t (2 |B| - \alpha - |A| - t)$. -/
private lemma mul_sub_le_card_filter_add_notMem {A B : Finset G} {t α : ℕ} (ht : 0 < t)
    (htB : t ≤ #B)
    (hα : ∀ W : Finset G, #W ≤ #B → (AddSubgroup.closure (W : Set G) : Set G).Finite →
      Nat.card (AddSubgroup.closure (W : Set G)) + #W ≤ #B + #B → #W ≤ α) :
    (t : ℝ) * (2 * #B - α - #A - t) ≤ #((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A) := by
  have h := (mul_sub_le_sum_min_addConvolution ht htB le_rfl hα).trans
    (Int.ofNat_le.2 (sum_min_addConvolution_le_mul_card_add A B t))
  have h' := (Int.cast_le (R := ℝ)).2 h
  push_cast at h'
  linarith

/-- **Corollary 3.2**, in the form used for containers. If at most $\varepsilon^2 |B|^2$ pairs of
elements of $B$ have their sum outside $A$, then $|B| \le (1/2 + \varepsilon) (|A| + \beta)$,
where $\beta$ bounds the size of the finite subgroups with at most $(1 + 4 \varepsilon) |A|$
elements. -/
lemma card_le_of_card_filter_add_notMem_le {A B : Finset G} {ε : ℝ} {β : ℕ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) (hB : 1 ≤ ε * #B)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite → (Nat.card H : ℝ) ≤ (1 + 4 * ε) * #A →
      Nat.card H ≤ β)
    (h : (#((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A) : ℝ) ≤ ε ^ 2 * #B ^ 2) :
    (#B : ℝ) ≤ (1 / 2 + ε) * (#A + β) := by
  by_contra! hlt
  have hb : (0 : ℝ) < #B := by nlinarith
  obtain hab | hab := le_or_gt ((1 + ε) * #A) (#B : ℝ)
  · exact h.not_gt (sq_mul_sq_lt_of_one_add_mul_le hε hε' hb hab
      (mod_cast card_mul_card_le_card_filter_add_notMem_add A B))
  · rw [← mul_pow] at h
    refine h.not_gt (sq_lt_of_mul_sub_le hB (Nat.le_ceil _)
      (Nat.ceil_lt_add_one (zero_le_one.trans hB))
      (mul_lt_two_mul_sub_sub hε hε' (Nat.cast_nonneg _) hb (natCast_max_floor_le β _) hlt hab)
      ?_)
    exact mul_sub_le_card_filter_add_notMem (Nat.ceil_pos.2 (zero_lt_one.trans_le hB))
      (Nat.ceil_le.2 (by nlinarith)) fun W _ ↦ card_le_max_floor_of_card_closure_add_card_le hβ

end PopularSums

/-- A finite subgroup of $\mathbb{Z}$ has at most one element. Hence $\beta = 1$ bounds the size
of every finite subgroup in Corollary 3.2 for sets of integers. -/
lemma Int.natCard_addSubgroup_le_one_of_finite {H : AddSubgroup ℤ} (hH : (H : Set ℤ).Finite) :
    Nat.card H ≤ 1 := by
  have := hH.to_subtype
  rw [AddSubgroup.card_le_one_iff_eq_bot]
  by_contra h
  exact (IsAddCyclic.infinite_of_ne_bot h).not_finite this
