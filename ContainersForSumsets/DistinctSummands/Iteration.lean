/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ContainersForSumsets.DistinctSummands.Numerics
import ContainersForSumsets.DistinctSummands.Step
import ContainersForSumsets.Sumset.Numerics
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity.Finset

/-!
# The container iteration for sumsets with distinct summands

The proof of the container theorem for sumsets $A + B$ when $|Y_1| + |Y_2| \le n$, $2 \le n$ and
$m > 2^{20} \varepsilon^{-2} \log n$. Starting from the triple $(Y_1, Y_2, \emptyset)$, every
triple $(X_1, X_2, S)$ that is not terminal is replaced by its children. A triple is terminal if
$|S| > m$, or one of $X_1$ and $X_2$ has less than $\lceil \sqrt{m / \log n} \rceil$ elements, or
both have at most $m / \log n$ elements, or at most $\varepsilon^2 |X_1| |X_2|$ pairs in
$X_1 \times X_2$ have their sum outside $S$. In every step $S$ grows by
$2^{-14} \varepsilon^2 m / \log n$, or one of $X_1$ and $X_2$ shrinks by the factor
$1 - 2^{-14} \varepsilon^2$. Hence every triple is terminal after more than
$3 \log n / (2^{-14} \varepsilon^2)$ steps.
-/

public section

open Finset Real
open scoped Pointwise

namespace DistinctSummands

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {Y₁ Y₂ X₁ X₂ S X₁' X₂' S' : Finset G}
  {n m t : ℕ} {ε : ℝ}

/-- A triple $(X_1, X_2, S)$ is terminal if $|S| > m$, or one of $X_1$ and $X_2$ has less than
$\lceil \sqrt{m / \log n} \rceil$ elements, or $|X_1| \log n \le m$ and $|X_2| \log n \le m$, or
at most $\varepsilon^2 |X_1| |X_2|$ pairs in $X_1 \times X_2$ have their sum outside $S$. -/
private def IsTerminal (n m : ℕ) (ε : ℝ) (X₁ X₂ S : Finset G) : Prop :=
  m < #S ∨ #X₁ < ⌈√(m / log n)⌉₊ ∨ #X₂ < ⌈√(m / log n)⌉₊ ∨
    (#X₁ * log n ≤ m ∧ #X₂ * log n ≤ m) ∨
    (#((X₁ ×ˢ X₂).filter fun (a, b) ↦ a + b ∉ S) : ℝ) ≤ ε ^ 2 * (#X₁ * #X₂)

/-- A triple $(X_1, X_2, S)$ has progressed $t$ times if there are $g$, $s_1$ and $s_2$ with
$g + s_1 + s_2 = t$ such that $|S| \ge g \cdot 2^{-14} \varepsilon^2 m / \log n$,
$|X_1| \le (1 - 2^{-14} \varepsilon^2)^{s_1} |Y_1|$ and
$|X_2| \le (1 - 2^{-14} \varepsilon^2)^{s_2} |Y_2|$. -/
private def HasProgress (Y₁ Y₂ : Finset G) (n m : ℕ) (ε : ℝ) (t : ℕ) (X₁ X₂ S : Finset G) :
    Prop :=
  ∃ g s₁ s₂ : ℕ, g + s₁ + s₂ = t ∧ g * (2⁻¹ ^ 14 * ε ^ 2 * (m / log n)) ≤ #S ∧
    (#X₁ : ℝ) ≤ (1 - 2⁻¹ ^ 14 * ε ^ 2) ^ s₁ * #Y₁ ∧
    (#X₂ : ℝ) ≤ (1 - 2⁻¹ ^ 14 * ε ^ 2) ^ s₂ * #Y₂

omit [AddCommGroup G] [DecidableEq G] in
/-- A set that is smaller by the factor $1 - \delta$ than a set of size at most
$(1 - \delta)^s y$ has size at most $(1 - \delta)^{s + 1} y$. -/
private lemma le_pow_succ_mul {δ a c y : ℝ} {s : ℕ} (hδ : δ ≤ 1) (hc : c ≤ (1 - δ) ^ s * y)
    (h : a ≤ (1 - δ) * c) : a ≤ (1 - δ) ^ (s + 1) * y := by
  rw [pow_succ' _ s, mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hc (by linarith))

omit [AddCommGroup G] [DecidableEq G] in
/-- A triple $(X_1', X_2', S')$ with $X_1' \subseteq X_1$, $X_2' \subseteq X_2$ and
$S \subseteq S'$ in which $S'$ is larger than $S$ by $2^{-14} \varepsilon^2 m / \log n$, or one of
$X_1'$ and $X_2'$ is smaller than $X_1$ or $X_2$ by the factor $1 - 2^{-14} \varepsilon^2$, has
progressed once more than $(X_1, X_2, S)$. -/
private lemma HasProgress.succ (hε : 0 < ε) (hε' : ε < 1 / 4)
    (hp : HasProgress Y₁ Y₂ n m ε t X₁ X₂ S) (hX₁ : X₁' ⊆ X₁) (hX₂ : X₂' ⊆ X₂) (hS : S ⊆ S')
    (h : #S + 2⁻¹ ^ 14 * ε ^ 2 * (m / log n) ≤ #S' ∨
      (#X₁' : ℝ) ≤ (1 - 2⁻¹ ^ 14 * ε ^ 2) * #X₁ ∨
      (#X₂' : ℝ) ≤ (1 - 2⁻¹ ^ 14 * ε ^ 2) * #X₂) :
    HasProgress Y₁ Y₂ n m ε (t + 1) X₁' X₂' S' := by
  obtain ⟨g, s₁, s₂, rfl, hg, hs₁, hs₂⟩ := hp
  have hX₁' : (#X₁' : ℝ) ≤ #X₁ := mod_cast card_le_card hX₁
  have hX₂' : (#X₂' : ℝ) ≤ #X₂ := mod_cast card_le_card hX₂
  have hS' : (#S : ℝ) ≤ #S' := mod_cast card_le_card hS
  have hδ : 2⁻¹ ^ 14 * ε ^ 2 ≤ 1 := by nlinarith
  obtain h | h | h := h
  · exact ⟨g + 1, s₁, s₂, by grind, by grind, hX₁'.trans hs₁, hX₂'.trans hs₂⟩
  · exact ⟨g, s₁ + 1, s₂, by grind, hg.trans hS', le_pow_succ_mul hδ hs₁ h, hX₂'.trans hs₂⟩
  · exact ⟨g, s₁, s₂ + 1, by grind, hg.trans hS', hX₁'.trans hs₁, le_pow_succ_mul hδ hs₂ h⟩

/-- The successors of a triple: the triple itself if it is terminal, its children otherwise. -/
private lemma exists_successors (hε : 0 < ε) (hε' : ε < 1 / 4) (hn : 2 ≤ n)
    (hY : #Y₁ + #Y₂ ≤ n) (hm : 2 ^ 20 / ε ^ 2 * log n < m)
    (hXS : X₁ ⊆ Y₁ ∧ X₂ ⊆ Y₂ ∧ S ⊆ Y₁ + Y₂) :
    ∃ 𝒞 : Finset (Finset G × Finset G × Finset G),
      #𝒞 ≤ (n ^ 6) ^ ⌈√(m / log n)⌉₊ ∧
      (∀ X₁' X₂' S', (X₁', X₂', S') ∈ 𝒞 → X₁' ⊆ Y₁ ∧ X₂' ⊆ Y₂ ∧ S' ⊆ Y₁ + Y₂) ∧
      (∀ X₁' X₂' S', (X₁', X₂', S') ∈ 𝒞 → ∀ t,
        IsTerminal n m ε X₁ X₂ S ∨ HasProgress Y₁ Y₂ n m ε t X₁ X₂ S →
        IsTerminal n m ε X₁' X₂' S' ∨ HasProgress Y₁ Y₂ n m ε (t + 1) X₁' X₂' S') ∧
      ∀ A ⊆ X₁, ∀ B ⊆ X₂, ∀ I : Finset G, S ⊆ I → A + B ⊆ I → #I ≤ m →
        ∃ X₁' X₂' S', (X₁', X₂', S') ∈ 𝒞 ∧ S' ⊆ I ∧ A ⊆ X₁' ∧ B ⊆ X₂' := by
  obtain ⟨hX₁, hX₂, hS⟩ := hXS
  by_cases hp : IsTerminal n m ε X₁ X₂ S
  · refine ⟨{(X₁, X₂, S)}, by simpa using Nat.one_le_pow _ _ (by positivity), ?_, ?_, ?_⟩
    · simp only [mem_singleton, Prod.mk.injEq, and_imp]
      rintro _ _ _ rfl rfl rfl
      exact ⟨hX₁, hX₂, hS⟩
    · simp only [mem_singleton, Prod.mk.injEq, and_imp]
      rintro _ _ _ rfl rfl rfl t -
      exact .inl hp
    · intro A hA B hB I hI _ _
      exact ⟨X₁, X₂, S, mem_singleton_self _, hI, hA, hB⟩
  obtain ⟨-, hb₁, hb₂, hXm, hmiss⟩ : ¬m < #S ∧ ⌈√(m / log n)⌉₊ ≤ #X₁ ∧
      ⌈√(m / log n)⌉₊ ≤ #X₂ ∧ ((m : ℝ) < #X₁ * log n ∨ (m : ℝ) < #X₂ * log n) ∧
      ε ^ 2 * (#X₁ * #X₂ : ℝ) < #((X₁ ×ˢ X₂).filter fun (a, b) ↦ a + b ∉ S) := by
    simpa only [IsTerminal, not_or, not_and_or, not_le, not_lt] using hp
  obtain ⟨𝒞, h𝒞, hsub, hcov⟩ := exists_children hε hε' hn hY hm hX₁ hX₂ hS hb₁ hb₂ hXm hmiss
  refine ⟨𝒞, h𝒞, ?_, ?_, hcov⟩
  · intro X₁' X₂' S' hq
    obtain ⟨hq₁, hq₂, -, hqS, -⟩ := hsub X₁' X₂' S' hq
    exact ⟨hq₁.trans hX₁, hq₂.trans hX₂, hqS⟩
  · intro X₁' X₂' S' hq t ht
    obtain ⟨hq₁, hq₂, hSq, -, h⟩ := hsub X₁' X₂' S' hq
    exact .inr ((ht.resolve_left hp).succ hε hε' hq₁ hq₂ hSq h)

/-- The family of triples after $t$ steps of the iteration. -/
private lemma exists_level (hε : 0 < ε) (hε' : ε < 1 / 4) (hn : 2 ≤ n) (hY : #Y₁ + #Y₂ ≤ n)
    (hm : 2 ^ 20 / ε ^ 2 * log n < m) (t : ℕ) :
    ∃ 𝒜 : Finset (Finset G × Finset G × Finset G),
      #𝒜 ≤ ((n ^ 6) ^ ⌈√(m / log n)⌉₊) ^ t ∧
      (∀ X₁ X₂ S, (X₁, X₂, S) ∈ 𝒜 → X₁ ⊆ Y₁ ∧ X₂ ⊆ Y₂ ∧ S ⊆ Y₁ + Y₂) ∧
      (∀ X₁ X₂ S, (X₁, X₂, S) ∈ 𝒜 →
        IsTerminal n m ε X₁ X₂ S ∨ HasProgress Y₁ Y₂ n m ε t X₁ X₂ S) ∧
      ∀ A ⊆ Y₁, ∀ B ⊆ Y₂, ∀ I : Finset G, A + B ⊆ I → #I ≤ m →
        ∃ X₁ X₂ S, (X₁, X₂, S) ∈ 𝒜 ∧ S ⊆ I ∧ A ⊆ X₁ ∧ B ⊆ X₂ := by
  induction t with
  | zero =>
    refine ⟨{(Y₁, Y₂, ∅)}, by simp, ?_, ?_, ?_⟩
    · simp only [mem_singleton, Prod.mk.injEq, and_imp]
      rintro _ _ _ rfl rfl rfl
      exact ⟨Subset.rfl, Subset.rfl, empty_subset _⟩
    · simp only [mem_singleton, Prod.mk.injEq, and_imp]
      rintro _ _ _ rfl rfl rfl
      exact .inr ⟨0, 0, 0, rfl, by simp, by simp, by simp⟩
    · intro A hA B hB I _ _
      exact ⟨Y₁, Y₂, ∅, mem_singleton_self _, empty_subset _, hA, hB⟩
  | succ t ih =>
    obtain ⟨𝒜, hcard, hsub, hprog, hcov⟩ := ih
    choose! 𝒞 h𝒞 hsub' hprog' hcov' using
      fun (X₁ X₂ S : Finset G) (hXS : X₁ ⊆ Y₁ ∧ X₂ ⊆ Y₂ ∧ S ⊆ Y₁ + Y₂) ↦
        exists_successors (ε := ε) (m := m) hε hε' hn hY hm hXS
    refine ⟨𝒜.biUnion fun (X₁, X₂, S) ↦ 𝒞 X₁ X₂ S, ?_, ?_, ?_, ?_⟩
    · rw [pow_succ]
      refine (card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ hcard)
      rintro ⟨X₁, X₂, S⟩ hp
      exact h𝒞 X₁ X₂ S (hsub X₁ X₂ S hp)
    · simp only [mem_biUnion, Prod.exists, forall_exists_index, and_imp]
      intro X₁' X₂' S' X₁ X₂ S hp hq
      exact hsub' X₁ X₂ S (hsub X₁ X₂ S hp) X₁' X₂' S' hq
    · simp only [mem_biUnion, Prod.exists, forall_exists_index, and_imp]
      intro X₁' X₂' S' X₁ X₂ S hp hq
      exact hprog' X₁ X₂ S (hsub X₁ X₂ S hp) X₁' X₂' S' hq t (hprog X₁ X₂ S hp)
    · intro A hA B hB I hI hIm
      obtain ⟨X₁, X₂, S, hp, hSI, hAX, hBX⟩ := hcov A hA B hB I hI hIm
      obtain ⟨X₁', X₂', S', hq, h⟩ := hcov' X₁ X₂ S (hsub X₁ X₂ S hp) A hAX B hBX I hSI hI hIm
      exact ⟨X₁', X₂', S', mem_biUnion.2 ⟨(X₁, X₂, S), hp, hq⟩, h⟩

/-- A triple that has progressed often enough is terminal. -/
private lemma isTerminal_of_hasProgress (hε : 0 < ε) (hε' : ε < 1 / 4) (hn : 2 ≤ n)
    (hY : #Y₁ + #Y₂ ≤ n) (hm : 2 ^ 20 / ε ^ 2 * log n < m)
    (ht : 3 * (log n / (2⁻¹ ^ 14 * ε ^ 2)) < t) (hp : HasProgress Y₁ Y₂ n m ε t X₁ X₂ S) :
    IsTerminal n m ε X₁ X₂ S := by
  obtain ⟨g, s₁, s₂, rfl, hg, hs₁, hs₂⟩ := hp
  have hL : 0 < log n := by grind [SumsetContainers.half_le_log_natCast hn]
  obtain ⟨hb, -, -⟩ := SumsetContainers.ceil_sqrt_bounds (sixteen_le_div_log hε hε' hn hm)
  have hδ : 2⁻¹ ^ 14 * ε ^ 2 ≤ 1 := by nlinarith
  push_cast at ht
  obtain h | h | h : log n / (2⁻¹ ^ 14 * ε ^ 2) < g ∨ log n / (2⁻¹ ^ 14 * ε ^ 2) < s₁ ∨
      log n / (2⁻¹ ^ 14 * ε ^ 2) < s₂ := by grind
  · exact .inl (mod_cast SumsetContainers.lt_of_div_lt_of_mul_le (by positivity) hL
      (lt_trans (by positivity) hm) h hg)
  · exact .inr (.inl
      ((eq_zero_of_le_pow_mul (by positivity) hδ (by grind : #Y₁ ≤ n) h hs₁).symm ▸ hb))
  · exact .inr (.inr (.inl
      ((eq_zero_of_le_pow_mul (by positivity) hδ (by grind : #Y₂ ≤ n) h hs₂).symm ▸ hb)))

omit [AddCommGroup G] [DecidableEq G] in
/-- The number of triples after $t \le 3 \log n / (2^{-14} \varepsilon^2) + 1$ steps is at most
the bound of the container theorem. -/
private lemma cast_card_le_exp (hε : 0 < ε) (hε' : ε < 1 / 4) (hn : 2 ≤ n)
    (hm : 2 ^ 20 / ε ^ 2 * log n < m) (ht : t ≤ 3 * (log n / (2⁻¹ ^ 14 * ε ^ 2)) + 1)
    {𝒜 : Finset (Finset G × Finset G × Finset G)}
    (h𝒜 : #𝒜 ≤ ((n ^ 6) ^ ⌈√(m / log n)⌉₊) ^ t) :
    (#𝒜 : ℝ) ≤ exp (2 ^ 24 / ε ^ 2 * √m * log n ^ (3 / 2 : ℝ)) := by
  refine SumsetContainers.natCast_le_exp_of_le_pow (n := n) (k := 6 * ⌈√(m / log n)⌉₊ * t)
    (by grind) (h𝒜.trans_eq (by rw [← pow_mul, ← pow_mul, mul_assoc])) ?_
  push_cast
  exact six_mul_mul_mul_le hε hε' (SumsetContainers.half_le_log_natCast hn) hm
    (Nat.cast_nonneg _) (Nat.ceil_lt_add_one (sqrt_nonneg _)).le ht

/-- The container theorem for sumsets with distinct summands when $|Y_1| + |Y_2| \le n$,
$2 \le n$ and $m > 2^{20} \varepsilon^{-2} \log n$. -/
lemma exists_containers_of_lt (hε : 0 < ε) (hε' : ε < 1 / 4) (hn : 2 ≤ n) (hY : #Y₁ + #Y₂ ≤ n)
    (hm : 2 ^ 20 / ε ^ 2 * log n < m) :
    ∃ 𝒜 : Finset (Finset G × Finset G × Finset G),
      (#𝒜 : ℝ) ≤ exp (2 ^ 24 / ε ^ 2 * √m * log n ^ (3 / 2 : ℝ)) ∧
      (∀ X₁ X₂ S, (X₁, X₂, S) ∈ 𝒜 → X₁ ⊆ Y₁ ∧ X₂ ⊆ Y₂ ∧ S ⊆ Y₁ + Y₂ ∧ #S ≤ m ∧
        ((#X₁ * log n ≤ m ∧ #X₂ * log n ≤ m) ∨
          (#((X₁ ×ˢ X₂).filter fun (a, b) ↦ a + b ∉ S) : ℝ) ≤ ε ^ 2 * (#X₁ * #X₂))) ∧
      ∀ A ⊆ Y₁, ∀ B ⊆ Y₂, (m : ℝ) ≤ #A ^ 2 * log n → (m : ℝ) ≤ #B ^ 2 * log n →
        ∀ I : Finset G, A + B ⊆ I → #I ≤ m →
        ∃ X₁ X₂ S, (X₁, X₂, S) ∈ 𝒜 ∧ S ⊆ I ∧ A ⊆ X₁ ∧ B ⊆ X₂ := by
  obtain ⟨𝒜, hcard, hsub, hprog, hcov⟩ := exists_level (ε := ε) hε hε' hn hY hm
    (⌊3 * (log n / (2⁻¹ ^ 14 * ε ^ 2))⌋₊ + 1)
  have hL : 0 < log n := by grind [SumsetContainers.half_le_log_natCast hn]
  have ht := Nat.lt_floor_add_one (3 * (log n / (2⁻¹ ^ 14 * ε ^ 2)))
  have ht' := Nat.floor_le (by positivity : 0 ≤ 3 * (log n / (2⁻¹ ^ 14 * ε ^ 2)))
  refine ⟨𝒜.filter fun (X₁, X₂, S) ↦
      #S ≤ m ∧ ⌈√(m / log n)⌉₊ ≤ #X₁ ∧ ⌈√(m / log n)⌉₊ ≤ #X₂,
    cast_card_le_exp hε hε' hn hm (by grind) ((card_filter_le _ _).trans hcard), ?_, ?_⟩
  · intro X₁ X₂ S hp
    obtain ⟨hp, hSm, hb₁, hb₂⟩ := mem_filter.1 hp
    obtain ⟨hX₁, hX₂, hS⟩ := hsub X₁ X₂ S hp
    have h := (hprog X₁ X₂ S hp).elim id
      (isTerminal_of_hasProgress hε hε' hn hY hm (mod_cast ht))
    exact ⟨hX₁, hX₂, hS, hSm,
      ((h.resolve_left hSm.not_gt).resolve_left hb₁.not_gt).resolve_left hb₂.not_gt⟩
  · intro A hA B hB hAm hBm I hI hIm
    obtain ⟨X₁, X₂, S, hp, hSI, hAX, hBX⟩ := hcov A hA B hB I hI hIm
    exact ⟨X₁, X₂, S, mem_filter.2 ⟨hp, (card_le_card hSI).trans hIm,
      (ceil_sqrt_div_le hL hAm).trans (card_le_card hAX),
      (ceil_sqrt_div_le hL hBm).trans (card_le_card hBX)⟩, hSI, hAX, hBX⟩

end DistinctSummands
