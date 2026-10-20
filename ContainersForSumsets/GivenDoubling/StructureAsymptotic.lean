/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.Constants
public import ContainersForSumsets.GivenDoubling.AlmostInProgression
import ContainersForSumsets.GivenDoubling.CountAsymptotic.ErrorTerm
import ContainersForSumsets.GivenDoubling.Structure
import ContainersForSumsets.Sumset.Numerics
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity.Finset

/-!
# The typical structure of a set with a given doubling, asymptotically

Theorem 1.2 of Campos, *On the number of sets with a given doubling constant*. The paper states
it for $K = o(s / (\log n)^3)$. Here, if $\delta > 0$, $2 \le K$ and $C K (\log n)^3 \le s$, then
all but a proportion $\delta$ of the sets $J \subseteq \{1, \dots, n\}$ with $|J| = s$ and
$|J + J| \le K s$ are contained, up to at most $\delta s$ elements, in an arithmetic progression
with at most $(1 + \delta) K s / 2$ terms.

The constant is $C = 2^{120} + (2^{18} / \delta)^6 + 16 / \delta^2$ (`Structure.C`). The first
term gives the hypothesis of Theorem 5.1, the second makes the parameters of Theorem 5.1 at most
$\delta s$ and $(1 + \delta) K s / 2$, and the third makes its proportion $e^{-x}$ at most
$\delta$.
-/

public section

open Finset Real
open scoped Pointwise

namespace GivenDoubling

/-- If $1 / \delta \le x$ then $e^{-x} \le \delta$. -/
private lemma exp_neg_le_of_one_div_le {δ x : ℝ} (hδ : 0 < δ) (h : 1 / δ ≤ x) :
    exp (-x) ≤ δ := by
  rw [exp_neg, inv_le_comm₀ (exp_pos x) hδ, ← one_div]
  grind [add_one_le_exp x]

/-- If $2^{18} x / \delta \le s$ then $2^{15} x \le \delta s$. -/
private lemma two_pow_mul_le_of_div_mul_le {δ x s : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x)
    (h : 2 ^ 18 / δ * x ≤ s) : 2 ^ 15 * x ≤ δ * s := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h
  grind

/-- If $2^{18} x / \delta \le s$ then $K s / 2 + 2^{17} K x \le (1 + \delta) K s / 2$. -/
private lemma half_add_two_pow_mul_le {δ K x s : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (h : 2 ^ 18 / δ * x ≤ s) : K * s / 2 + 2 ^ 17 * (K * x) ≤ (1 + δ) * (K * s / 2) := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h
  grind [mul_le_mul_of_nonneg_left h hK]

/-- A set of integers with at most one element is almost in a progression. -/
private lemma almostInProgression_of_card_le_one {J : Finset ℤ} {τ ℓ : ℝ} (hJ : #J ≤ 1)
    (hτ : 0 ≤ τ) (hℓ : (#J : ℝ) ≤ ℓ) : AlmostInProgression J τ ℓ := by
  obtain ⟨a, ha⟩ := card_le_one_iff_subset_singleton.1 hJ
  refine ⟨∅, empty_subset _, by simpa, a, 0, #J, hℓ, ?_⟩
  intro x hx
  rw [sdiff_empty] at hx
  exact mem_image.2 ⟨0, mem_range.2 (card_pos.2 ⟨x, hx⟩), by simp [mem_singleton.1 (ha hx)]⟩

/-- Theorem 1.2 when $n \le 1$. Every set is almost in a progression. -/
private lemma almostInProgression_of_mem_powersetCard {δ K : ℝ} {n s : ℕ} {J : Finset ℤ}
    (hδ : 0 < δ) (hK : 2 ≤ K) (hn : n ≤ 1) (hJ : J ∈ (Icc (1 : ℤ) n).powersetCard s) :
    AlmostInProgression J (δ * s) ((1 + δ) * (K * s / 2)) := by
  obtain ⟨hJn, rfl⟩ := mem_powersetCard.1 hJ
  refine almostInProgression_of_card_le_one ((card_le_card hJn).trans ?_) (by positivity) ?_
  · simpa using hn
  · nlinarith [mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) #J), Nat.cast_nonneg (α := ℝ) #J]

open Classical in
/-- Theorem 1.2 when $n \ge 2$, for a constant $C$ that is at least $2^{120}$,
$(2^{18} / \delta)^6$ and $16 / \delta^2$. -/
private lemma card_not_almostInProgression_le_of_two_le {δ K C : ℝ} {n s : ℕ} (hδ : 0 < δ)
    (hn : 2 ≤ n) (hK : 2 ≤ K) (hC₁ : 2 ^ 120 ≤ C) (hC₂ : (2 ^ 18 / δ) ^ 6 ≤ C)
    (hC₃ : 16 / δ ^ 2 ≤ C) (hs : C * K * log n ^ 3 ≤ s) :
    (#{J ∈ (Icc (1 : ℤ) n).powersetCard s | (#(J + J) : ℝ) ≤ K * s ∧
        ¬AlmostInProgression J (δ * s) ((1 + δ) * (K * s / 2))} : ℝ) ≤
      δ * #{J ∈ (Icc (1 : ℤ) n).powersetCard s | (#(J + J) : ℝ) ≤ K * s} := by
  have hL := SumsetContainers.half_le_log_natCast hn
  have hK₀ : 0 ≤ K := by grind
  have hx := mul_rpow_mul_rpow_mul_sqrt_le (c := 2 ^ 18 / δ) hK₀ (Nat.cast_nonneg s)
    (by grind) (mul_mul_pow_le_of_le hK₀ (by grind) hC₂ hs)
  have hs' := div_four_le_of_mul_mul_pow_le (by grind) hK hL hs
  refine (Nat.cast_le.2 (card_le_card ?_)).trans ((card_not_almostInProgression_le hK
    (mul_mul_pow_le_of_le hK₀ (by grind) hC₁ hs)).trans ?_)
  · intro J hJ
    obtain ⟨hJ, hJK, hJ'⟩ := mem_filter.1 hJ
    refine mem_filter.2 ⟨hJ, hJK, ?_⟩
    intro h
    refine hJ' (h.mono ?_ ?_)
    · exact two_pow_mul_le_of_div_mul_le hδ (by positivity) hx
    · rw [rpow_seven_sixths hK₀, mul_assoc K, mul_assoc K]
      exact half_add_two_pow_mul_le hδ hK₀ hx
  · gcongr
    refine exp_neg_le_of_one_div_le hδ ?_
    exact one_div_le_rpow_mul_rpow_mul_sqrt hδ (by grind) (by grind) (by grind) (by grind)

open Classical in
/-- Theorem 1.2 for the predicate `AlmostInProgression`. -/
lemma card_not_almostInProgression_le_mul {n s : ℕ} {δ K : ℝ} (hδ : 0 < δ) (hK : 2 ≤ K)
    (hs : Structure.C δ * K * log n ^ 3 ≤ s) :
    (#{J ∈ (Icc (1 : ℤ) n).powersetCard s | (#(J + J) : ℝ) ≤ K * s ∧
        ¬AlmostInProgression J (δ * s) ((1 + δ) * (K * s / 2))} : ℝ) ≤
      δ * #{J ∈ (Icc (1 : ℤ) n).powersetCard s | (#(J + J) : ℝ) ≤ K * s} := by
  have h₁ : 0 ≤ (2 ^ 18 / δ) ^ 6 := by positivity
  have h₂ : 0 ≤ 16 / δ ^ 2 := by positivity
  obtain hn | hn := le_or_gt n 1
  · rw [filter_eq_empty_iff.2 ?_, card_empty, Nat.cast_zero]
    · positivity
    · rintro J hJ ⟨-, h⟩
      exact h (almostInProgression_of_mem_powersetCard hδ hK hn hJ)
  · exact card_not_almostInProgression_le_of_two_le hδ hn hK (by grind [Structure.C])
      (by grind [Structure.C]) (by grind [Structure.C]) hs

open Classical in
/-- **Theorem 1.2**. Let $\delta > 0$, $2 \le K$ and $C K (\log n)^3 \le s$ with
$C = C(\delta)$ (`Structure.C`). Among the sets $J \subseteq \{1, \dots, n\}$ with $|J| = s$ and
$|J + J| \le K s$, the number of those for which no $T \subseteq J$ with $|T| \le \delta s$
leaves $J \setminus T$ inside an arithmetic progression with at most $(1 + \delta) K s / 2$ terms
is at most $\delta$ times the number of all of them. -/
theorem card_filter_not_exists_progression_le_mul {n s : ℕ} {δ K : ℝ} (hδ : 0 < δ) (hK : 2 ≤ K)
    (hs : Structure.C δ * K * log n ^ 3 ≤ s) :
    (#{J ∈ (Icc (1 : ℤ) n).powersetCard s | (#(J + J) : ℝ) ≤ K * s ∧
        ¬∃ T ⊆ J, (#T : ℝ) ≤ δ * s ∧
          ∃ (a d : ℤ) (L : ℕ), (L : ℝ) ≤ (1 + δ) * (K * s / 2) ∧
            J \ T ⊆ (range L).image fun i : ℕ ↦ a + i * d} : ℝ) ≤
      δ * #{J ∈ (Icc (1 : ℤ) n).powersetCard s | (#(J + J) : ℝ) ≤ K * s} := by
  convert card_not_almostInProgression_le_mul hδ hK hs using 4
  rfl

end GivenDoubling
