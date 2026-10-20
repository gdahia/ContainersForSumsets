/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ContainersForSumsets.Sumset.Numerics
import ContainersForSumsets.Sumset.Step
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity.Finset

/-!
# The container iteration for sumsets

The proof of Theorem 4.2 of Campos, *On the number of sets with a given doubling constant*, when
$|Y| \ge 2$ and $m > 2^{20} \varepsilon^{-2} \log |Y|$. Write $L = \log |Y|$. Starting from the
pair $(Y, \emptyset)$, every pair $(B, A)$ that is not terminal is replaced by its children. A
pair is terminal if $|A| > m$, or $|B| \le m / L$, or at most $\varepsilon^2 |B|^2$ pairs of
elements of $B$ have their sum outside $A$. In every step $A$ grows by
$2^{-13} \varepsilon^2 m / L$ or $B$ shrinks by the factor $1 - 2^{-8} \varepsilon^2$. Hence
every pair is terminal after more than $L / (2^{-13} \varepsilon^2) + L / (2^{-8} \varepsilon^2)$
steps.
-/

public section

open Finset Real
open scoped Pointwise

namespace SumsetContainers

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {Y A B A' B' : Finset G} {m t : ℕ}
  {ε : ℝ}

/-- A pair $(B, A)$ is terminal if $|A| > m$, or $|B| \log |Y| \le m$, or at most
$\varepsilon^2 |B|^2$ pairs of elements of $B$ have their sum outside $A$. -/
private def IsTerminal (Y : Finset G) (m : ℕ) (ε : ℝ) (B A : Finset G) : Prop :=
  m < #A ∨ #B * log #Y ≤ m ∨
    (#((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A) : ℝ) ≤ ε ^ 2 * #B ^ 2

/-- A pair $(B, A)$ has progressed $t$ times if there are $g$ and $s$ with $g + s = t$ such that
$|A| \ge g \cdot 2^{-13} \varepsilon^2 m / \log |Y|$ and
$|B| \le (1 - 2^{-8} \varepsilon^2)^s |Y|$. -/
private def HasProgress (Y : Finset G) (m : ℕ) (ε : ℝ) (t : ℕ) (B A : Finset G) : Prop :=
  ∃ g s : ℕ, g + s = t ∧ g * (2⁻¹ ^ 13 * ε ^ 2 * (m / log #Y)) ≤ #A ∧
    (#B : ℝ) ≤ (1 - 2⁻¹ ^ 8 * ε ^ 2) ^ s * #Y

omit [AddCommGroup G] [DecidableEq G] in
/-- A pair $(B', A')$ with $B' \subseteq B$ and $A \subseteq A'$ in which $A'$ is larger than $A$
by $2^{-13} \varepsilon^2 m / \log |Y|$ or $B'$ is smaller than $B$ by the factor
$1 - 2^{-8} \varepsilon^2$ has progressed once more than $(B, A)$. -/
private lemma HasProgress.succ (hε : 0 < ε) (hε' : ε < 1 / 4)
    (hp : HasProgress Y m ε t B A) (hB : B' ⊆ B) (hA : A ⊆ A')
    (h : #A + 2⁻¹ ^ 13 * ε ^ 2 * (m / log #Y) ≤ #A' ∨
      (#B' : ℝ) ≤ (1 - 2⁻¹ ^ 8 * ε ^ 2) * #B) :
    HasProgress Y m ε (t + 1) B' A' := by
  obtain ⟨g, s, rfl, hg, hs⟩ := hp
  obtain h | h := h
  · exact ⟨g + 1, s, by grind, by grind, (Nat.cast_le.2 (card_le_card hB)).trans hs⟩
  · refine ⟨g, s + 1, by grind, hg.trans (mod_cast card_le_card hA), h.trans ?_⟩
    rw [pow_succ' _ s, mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (by nlinarith)

/-- The successors of a pair: the pair itself if it is terminal, its children otherwise. -/
private lemma exists_successors (hε : 0 < ε) (hε' : ε < 1 / 4) (hY : 2 ≤ #Y)
    (hm : 2 ^ 20 / ε ^ 2 * log #Y < m) (hBA : B ⊆ Y ∧ A ⊆ Y + Y) :
    ∃ 𝒞 : Finset (Finset G × Finset G),
      #𝒞 ≤ (#Y ^ 7) ^ ⌈√(m / log #Y)⌉₊ ∧
      (∀ B' A', (B', A') ∈ 𝒞 → B' ⊆ Y ∧ A' ⊆ Y + Y) ∧
      (∀ B' A', (B', A') ∈ 𝒞 → ∀ t, IsTerminal Y m ε B A ∨ HasProgress Y m ε t B A →
        IsTerminal Y m ε B' A' ∨ HasProgress Y m ε (t + 1) B' A') ∧
      ∀ J ⊆ B, ∀ I : Finset G, A ⊆ I → J + J ⊆ I → #I ≤ m →
        ∃ B' A', (B', A') ∈ 𝒞 ∧ A' ⊆ I ∧ J ⊆ B' := by
  obtain ⟨hB, hA⟩ := hBA
  by_cases hp : IsTerminal Y m ε B A
  · refine ⟨{(B, A)}, by simpa using Nat.one_le_pow _ _ (by positivity), by simpa using ⟨hB, hA⟩,
      by simp [hp], ?_⟩
    intro J hJ I hI _ _
    exact ⟨B, A, mem_singleton_self _, hI, hJ⟩
  obtain ⟨-, hBm, hmiss⟩ := (not_or.1 hp).imp_right not_or.1
  obtain ⟨𝒞, h𝒞, hsub, hcov⟩ :=
    exists_children hε hε' hY hm hA hB (not_le.1 hBm) (not_le.1 hmiss)
  refine ⟨𝒞, h𝒞, ?_, ?_, hcov⟩
  · intro B' A' hq
    obtain ⟨hqB, -, hqA, -⟩ := hsub B' A' hq
    exact ⟨hqB.trans hB, hqA⟩
  · rintro B' A' hq t (ht | ht)
    · exact absurd ht hp
    obtain ⟨hqB, hAq, -, h⟩ := hsub B' A' hq
    exact .inr (ht.succ hε hε' hqB hAq h)

/-- The family of pairs after $t$ steps of the iteration. -/
private lemma exists_level (hε : 0 < ε) (hε' : ε < 1 / 4) (hY : 2 ≤ #Y)
    (hm : 2 ^ 20 / ε ^ 2 * log #Y < m) (t : ℕ) :
    ∃ 𝒜 : Finset (Finset G × Finset G),
      #𝒜 ≤ ((#Y ^ 7) ^ ⌈√(m / log #Y)⌉₊) ^ t ∧
      (∀ B A, (B, A) ∈ 𝒜 → B ⊆ Y ∧ A ⊆ Y + Y) ∧
      (∀ B A, (B, A) ∈ 𝒜 → IsTerminal Y m ε B A ∨ HasProgress Y m ε t B A) ∧
      ∀ J ⊆ Y, ∀ I : Finset G, J + J ⊆ I → #I ≤ m → ∃ B A, (B, A) ∈ 𝒜 ∧ A ⊆ I ∧ J ⊆ B := by
  induction t with
  | zero =>
    exact ⟨{(Y, ∅)}, by simp, by simp, by simp [HasProgress],
      fun J hJ I _ _ ↦ ⟨Y, ∅, mem_singleton_self _, empty_subset _, hJ⟩⟩
  | succ t ih =>
    obtain ⟨𝒜, hcard, hsub, hprog, hcov⟩ := ih
    choose! 𝒞 h𝒞 hsub' hprog' hcov' using
      fun (B A : Finset G) (hBA : B ⊆ Y ∧ A ⊆ Y + Y) ↦ exists_successors hε hε' hY hm hBA
    refine ⟨𝒜.biUnion fun (B, A) ↦ 𝒞 B A, ?_, ?_, ?_, ?_⟩
    · rw [pow_succ]
      refine (card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ hcard)
      rintro ⟨B, A⟩ hp
      exact h𝒞 B A (hsub B A hp)
    · simp only [mem_biUnion, Prod.exists, forall_exists_index, and_imp]
      intro B' A' B A hp hq
      exact hsub' B A (hsub B A hp) B' A' hq
    · simp only [mem_biUnion, Prod.exists, forall_exists_index, and_imp]
      intro B' A' B A hp hq
      exact hprog' B A (hsub B A hp) B' A' hq t (hprog B A hp)
    · intro J hJ I hI hIm
      obtain ⟨B, A, hp, hAI, hJB⟩ := hcov J hJ I hI hIm
      obtain ⟨B', A', hq, h⟩ := hcov' B A (hsub B A hp) J hJB I hAI hI hIm
      exact ⟨B', A', mem_biUnion.2 ⟨(B, A), hp, hq⟩, h⟩

/-- A pair that has progressed more than $L / (2^{-13} \varepsilon^2) + L / (2^{-8}
\varepsilon^2)$ times, where $L = \log |Y|$, is terminal. -/
private lemma isTerminal_of_hasProgress (hε : 0 < ε) (hε' : ε < 1 / 4) (hY : 2 ≤ #Y)
    (hm : 2 ^ 20 / ε ^ 2 * log #Y < m)
    (ht : log #Y / (2⁻¹ ^ 13 * ε ^ 2) + log #Y / (2⁻¹ ^ 8 * ε ^ 2) < t)
    (hp : HasProgress Y m ε t B A) : IsTerminal Y m ε B A := by
  obtain ⟨g, s, rfl, hg, hs⟩ := hp
  have hL : 0 < log #Y := by grind [half_le_log_natCast hY]
  obtain h | h : log #Y / (2⁻¹ ^ 13 * ε ^ 2) < g ∨ log #Y / (2⁻¹ ^ 8 * ε ^ 2) < s := by
    grind
  · left
    exact mod_cast lt_of_div_lt_of_mul_le (by positivity) hL (lt_trans (by positivity) hm) h hg
  · obtain h0 : #B = 0 := Nat.lt_one_iff.1 (mod_cast lt_one_of_le_pow_mul (by positivity)
      (by nlinarith) (mod_cast (by grind : 0 < #Y)) h hs)
    exact .inr (.inl (by simp [h0]))

omit [AddCommGroup G] [DecidableEq G] in
/-- The number of pairs after
$t \le L / (2^{-13} \varepsilon^2) + L / (2^{-8} \varepsilon^2) + 1$ steps, where
$L = \log |Y|$, is at most the bound $\exp(2^{16} \varepsilon^{-2} \sqrt{m} L^{3/2})$ of
Theorem 4.2. -/
private lemma cast_card_le_exp (hε : 0 < ε) (hε' : ε < 1 / 4) (hY : 2 ≤ #Y)
    (hm : 2 ^ 20 / ε ^ 2 * log #Y < m)
    (ht : t ≤ log #Y / (2⁻¹ ^ 13 * ε ^ 2) + log #Y / (2⁻¹ ^ 8 * ε ^ 2) + 1)
    {𝒜 : Finset (Finset G × Finset G)} (h𝒜 : #𝒜 ≤ ((#Y ^ 7) ^ ⌈√(m / log #Y)⌉₊) ^ t) :
    (#𝒜 : ℝ) ≤ exp (2 ^ 16 / ε ^ 2 * √m * log #Y ^ (3 / 2 : ℝ)) := by
  refine natCast_le_exp_of_le_pow (n := #Y) (k := 7 * ⌈√(m / log #Y)⌉₊ * t) (by grind)
    (h𝒜.trans_eq (by ring)) ?_
  push_cast
  exact seven_mul_mul_mul_le hε hε' (half_le_log_natCast hY) hm
    (Nat.ceil_lt_add_one (sqrt_nonneg _)).le (by positivity) ht

/-- Theorem 4.2 when $|Y| \ge 2$ and $m > 2^{20} \varepsilon^{-2} \log |Y|$. -/
lemma exists_containers_of_lt (hε : 0 < ε) (hε' : ε < 1 / 4) (hY : 2 ≤ #Y)
    (hm : 2 ^ 20 / ε ^ 2 * log #Y < m) :
    ∃ 𝒜 : Finset (Finset G × Finset G),
      (#𝒜 : ℝ) ≤ exp (2 ^ 16 / ε ^ 2 * √m * log #Y ^ (3 / 2 : ℝ)) ∧
      (∀ X S, (X, S) ∈ 𝒜 → X ⊆ Y ∧ S ⊆ Y + Y ∧ #S ≤ m ∧
        (#X * log #Y ≤ m ∨
          (#((X ×ˢ X).filter fun (a, b) ↦ a + b ∉ S) : ℝ) ≤ ε ^ 2 * #X ^ 2)) ∧
      ∀ J ⊆ Y, ∀ I : Finset G, J + J ⊆ I → #I ≤ m → ∃ X S, (X, S) ∈ 𝒜 ∧ S ⊆ I ∧ J ⊆ X := by
  obtain ⟨𝒜, hcard, hsub, hprog, hcov⟩ := exists_level hε hε' hY hm
    (⌊log #Y / (2⁻¹ ^ 13 * ε ^ 2) + log #Y / (2⁻¹ ^ 8 * ε ^ 2)⌋₊ + 1)
  refine ⟨𝒜.filter fun (_, S) ↦ #S ≤ m, cast_card_le_exp hε hε' hY hm ?_
    ((card_filter_le _ _).trans hcard), ?_, ?_⟩
  · push_cast
    exact add_le_add_left (Nat.floor_le (by positivity)) 1
  · intro X S hp
    obtain ⟨hp, hSm⟩ := mem_filter.1 hp
    obtain ⟨hX, hS⟩ := hsub X S hp
    refine ⟨hX, hS, hSm, (?_ : IsTerminal Y m ε X S).resolve_left hSm.not_gt⟩
    exact (hprog X S hp).elim id (isTerminal_of_hasProgress hε hε' hY hm
      (mod_cast Nat.lt_floor_add_one _))
  · intro J hJ I hI hIm
    obtain ⟨X, S, hp, hSI, hJX⟩ := hcov J hJ I hI hIm
    exact ⟨X, S, mem_filter.2 ⟨hp, (card_le_card hSI).trans hIm⟩, hSI, hJX⟩

end SumsetContainers
