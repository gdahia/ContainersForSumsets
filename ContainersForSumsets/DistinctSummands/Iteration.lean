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
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# The container iteration for sumsets with distinct summands

The proof of the container theorem for sumsets `A + B` when `#Y₁ + #Y₂ ≤ n`, `2 ≤ n` and
`2 ^ 20 / ε ^ 2 * log n < m`. Starting from the triple `(Y₁, Y₂, ∅)`, every triple `(X₁, X₂, S)`
that is not terminal is replaced by its children. A triple is terminal if `m < #S`, or one of `X₁`
and `X₂` has less than `⌈√(m / log n)⌉₊` elements, or both have at most `m / log n` elements, or at
most `ε ^ 2 * (#X₁ * #X₂)` pairs in `X₁ ×ˢ X₂` have their sum outside `S`. In every step `S` grows
by `2⁻¹ ^ 14 * ε ^ 2 * (m / log n)`, or one of `X₁` and `X₂` shrinks by the factor
`1 - 2⁻¹ ^ 14 * ε ^ 2`. Hence every triple is terminal after more than
`3 * (log n / (2⁻¹ ^ 14 * ε ^ 2))` steps.
-/

public section

open Finset Real
open scoped Pointwise

namespace DistinctSummands

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {Y₁ Y₂ X₁ X₂ S X₁' X₂' S' : Finset G}
  {n m t : ℕ} {ε : ℝ}

/-- A triple `(X₁, X₂, S)` is terminal if `m < #S`, or one of `X₁` and `X₂` has less than
`⌈√(m / log n)⌉₊` elements, or `#X₁ * log n ≤ m` and `#X₂ * log n ≤ m`, or at most
`ε ^ 2 * (#X₁ * #X₂)` pairs in `X₁ ×ˢ X₂` have their sum outside `S`. -/
private def IsTerminal (n m : ℕ) (ε : ℝ) (X₁ X₂ S : Finset G) : Prop :=
  m < #S ∨ #X₁ < ⌈√(m / log n)⌉₊ ∨ #X₂ < ⌈√(m / log n)⌉₊ ∨
    (#X₁ * log n ≤ m ∧ #X₂ * log n ≤ m) ∨
    #((X₁ ×ˢ X₂).filter fun (a, b) ↦ a + b ∉ S) ≤ ε ^ 2 * (#X₁ * #X₂)

/-- A triple `(X₁, X₂, S)` has progressed `t` times if `t` is the sum of a number `g` of steps in
which `S` has grown and of numbers `s₁` and `s₂` of steps in which `X₁` and `X₂` have shrunk. -/
private def HasProgress (Y₁ Y₂ : Finset G) (n m : ℕ) (ε : ℝ) (t : ℕ) (X₁ X₂ S : Finset G) :
    Prop :=
  ∃ g s₁ s₂ : ℕ, g + s₁ + s₂ = t ∧ g * (2⁻¹ ^ 14 * ε ^ 2 * (m / log n)) ≤ #S ∧
    #X₁ ≤ (1 - 2⁻¹ ^ 14 * ε ^ 2) ^ s₁ * #Y₁ ∧ #X₂ ≤ (1 - 2⁻¹ ^ 14 * ε ^ 2) ^ s₂ * #Y₂

omit [AddCommGroup G] [DecidableEq G] in
/-- A set that is smaller by the factor `1 - δ` than a set of size at most `(1 - δ) ^ s * y` has
size at most `(1 - δ) ^ (s + 1) * y`. -/
private lemma le_pow_succ_mul {δ a c y : ℝ} {s : ℕ} (hδ : δ ≤ 1) (hc : c ≤ (1 - δ) ^ s * y)
    (h : a ≤ (1 - δ) * c) : a ≤ (1 - δ) ^ (s + 1) * y := by
  grw [h, pow_succ' _ s, mul_assoc, hc]

omit [AddCommGroup G] [DecidableEq G] in
/-- A triple `(X₁', X₂', S')` with `X₁' ⊆ X₁`, `X₂' ⊆ X₂` and `S ⊆ S'` in which `S'` is larger than
`S` by `2⁻¹ ^ 14 * ε ^ 2 * (m / log n)`, or one of `X₁'` and `X₂'` is smaller than `X₁` or `X₂` by
the factor `1 - 2⁻¹ ^ 14 * ε ^ 2`, has progressed once more than `(X₁, X₂, S)`. -/
private lemma HasProgress.succ (hε : 0 < ε) (hε' : ε < 1 / 4)
    (hp : HasProgress Y₁ Y₂ n m ε t X₁ X₂ S) (hX₁ : X₁' ⊆ X₁) (hX₂ : X₂' ⊆ X₂) (hS : S ⊆ S')
    (h : #S + 2⁻¹ ^ 14 * ε ^ 2 * (m / log n) ≤ #S' ∨ #X₁' ≤ (1 - 2⁻¹ ^ 14 * ε ^ 2) * #X₁ ∨
      #X₂' ≤ (1 - 2⁻¹ ^ 14 * ε ^ 2) * #X₂) :
    HasProgress Y₁ Y₂ n m ε (t + 1) X₁' X₂' S' := by
  obtain ⟨g, s₁, s₂, rfl, hg, hs₁, hs₂⟩ := hp
  have hδ : 2⁻¹ ^ 14 * ε ^ 2 ≤ 1 := by nlinarith
  obtain h | h | h := h
  · exact ⟨g + 1, s₁, s₂, by grind, by push_cast; linarith, by grw [hX₁, hs₁],
      by grw [hX₂, hs₂]⟩
  · exact ⟨g, s₁ + 1, s₂, by grind, by grw [hg, hS], le_pow_succ_mul hδ hs₁ h, by grw [hX₂, hs₂]⟩
  · exact ⟨g, s₁, s₂ + 1, by grind, by grw [hg, hS], by grw [hX₁, hs₁], le_pow_succ_mul hδ hs₂ h⟩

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
      ⌈√(m / log n)⌉₊ ≤ #X₂ ∧ (m < #X₁ * log n ∨ m < #X₂ * log n) ∧
      ε ^ 2 * (#X₁ * #X₂) < #((X₁ ×ˢ X₂).filter fun (a, b) ↦ a + b ∉ S) := by
    simpa only [IsTerminal, not_or, not_and_or, not_le, not_lt] using hp
  obtain ⟨𝒞, h𝒞, hsub, hcov⟩ := exists_children hε hε' hn hY hm hX₁ hX₂ hS hb₁ hb₂ hXm hmiss
  refine ⟨𝒞, h𝒞, ?_, ?_, hcov⟩
  · intro X₁' X₂' S' hq
    obtain ⟨hq₁, hq₂, -, hqS, -⟩ := hsub X₁' X₂' S' hq
    exact ⟨hq₁.trans hX₁, hq₂.trans hX₂, hqS⟩
  · intro X₁' X₂' S' hq t ht
    obtain ⟨hq₁, hq₂, hSq, -, h⟩ := hsub X₁' X₂' S' hq
    exact .inr ((ht.resolve_left hp).succ hε hε' hq₁ hq₂ hSq h)

/-- The family of triples after `t` steps of the iteration. -/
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
    · grw [card_biUnion_le_card_mul _ _ ((n ^ 6) ^ ⌈√(m / log n)⌉₊) ?_, hcard, ← pow_succ]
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
  have hL : 0 < log n := by linarith [SumsetContainers.half_le_log_natCast hn]
  obtain ⟨hb, -, -⟩ := SumsetContainers.ceil_sqrt_bounds (sixteen_le_div_log hε hε' hn hm)
  have hδ : 2⁻¹ ^ 14 * ε ^ 2 ≤ 1 := by nlinarith
  push_cast at ht
  obtain h | h | h : log n / (2⁻¹ ^ 14 * ε ^ 2) < g ∨ log n / (2⁻¹ ^ 14 * ε ^ 2) < s₁ ∨
      log n / (2⁻¹ ^ 14 * ε ^ 2) < s₂ := by
    by_contra! h
    obtain ⟨h₁, h₂, h₃⟩ := h
    linarith
  · exact .inl (mod_cast SumsetContainers.lt_of_div_lt_of_mul_le (by positivity) hL
      (lt_trans (by positivity) hm) h hg)
  · exact .inr (.inl
      ((eq_zero_of_le_pow_mul (by positivity) hδ (by grind : #Y₁ ≤ n) h hs₁).symm ▸ hb))
  · exact .inr (.inr (.inl
      ((eq_zero_of_le_pow_mul (by positivity) hδ (by grind : #Y₂ ≤ n) h hs₂).symm ▸ hb)))

omit [AddCommGroup G] [DecidableEq G] in
/-- The number of triples after at most `3 * (log n / (2⁻¹ ^ 14 * ε ^ 2)) + 1` steps is at most the
bound of the container theorem. -/
private lemma cast_card_le_exp (hε : 0 < ε) (hε' : ε < 1 / 4) (hn : 2 ≤ n)
    (hm : 2 ^ 20 / ε ^ 2 * log n < m) (ht : t ≤ 3 * (log n / (2⁻¹ ^ 14 * ε ^ 2)) + 1)
    {𝒜 : Finset (Finset G × Finset G × Finset G)}
    (h𝒜 : #𝒜 ≤ ((n ^ 6) ^ ⌈√(m / log n)⌉₊) ^ t) :
    #𝒜 ≤ exp (2 ^ 24 / ε ^ 2 * √m * log n ^ (3 / 2 : ℝ)) := by
  refine SumsetContainers.natCast_le_exp_of_le_pow (n := n) (k := 6 * ⌈√(m / log n)⌉₊ * t)
    (by grind) (by rwa [pow_mul, pow_mul]) ?_
  push_cast
  exact six_mul_mul_mul_le hε hε' (SumsetContainers.half_le_log_natCast hn) hm
    (Nat.cast_nonneg _) (Nat.ceil_lt_add_one (sqrt_nonneg _)).le ht

/-- The container theorem for sumsets with distinct summands when `#Y₁ + #Y₂ ≤ n`, `2 ≤ n` and
`2 ^ 20 / ε ^ 2 * log n < m`. -/
lemma exists_containers_of_lt (hε : 0 < ε) (hε' : ε < 1 / 4) (hn : 2 ≤ n) (hY : #Y₁ + #Y₂ ≤ n)
    (hm : 2 ^ 20 / ε ^ 2 * log n < m) :
    ∃ 𝒜 : Finset (Finset G × Finset G × Finset G),
      #𝒜 ≤ exp (2 ^ 24 / ε ^ 2 * √m * log n ^ (3 / 2 : ℝ)) ∧
      (∀ X₁ X₂ S, (X₁, X₂, S) ∈ 𝒜 → X₁ ⊆ Y₁ ∧ X₂ ⊆ Y₂ ∧ S ⊆ Y₁ + Y₂ ∧ #S ≤ m ∧
        ((#X₁ * log n ≤ m ∧ #X₂ * log n ≤ m) ∨
          #((X₁ ×ˢ X₂).filter fun (a, b) ↦ a + b ∉ S) ≤ ε ^ 2 * (#X₁ * #X₂))) ∧
      ∀ A ⊆ Y₁, ∀ B ⊆ Y₂, m ≤ #A ^ 2 * log n → m ≤ #B ^ 2 * log n →
        ∀ I : Finset G, A + B ⊆ I → #I ≤ m →
        ∃ X₁ X₂ S, (X₁, X₂, S) ∈ 𝒜 ∧ S ⊆ I ∧ A ⊆ X₁ ∧ B ⊆ X₂ := by
  obtain ⟨𝒜, hcard, hsub, hprog, hcov⟩ := exists_level (ε := ε) hε hε' hn hY hm
    (⌊3 * (log n / (2⁻¹ ^ 14 * ε ^ 2))⌋₊ + 1)
  have hL : 0 < log n := by linarith [SumsetContainers.half_le_log_natCast hn]
  have ht := Nat.lt_floor_add_one (3 * (log n / (2⁻¹ ^ 14 * ε ^ 2)))
  have ht' := Nat.floor_le (by positivity : 0 ≤ 3 * (log n / (2⁻¹ ^ 14 * ε ^ 2)))
  refine ⟨𝒜.filter fun (X₁, X₂, S) ↦
      #S ≤ m ∧ ⌈√(m / log n)⌉₊ ≤ #X₁ ∧ ⌈√(m / log n)⌉₊ ≤ #X₂,
    cast_card_le_exp hε hε' hn hm (by push_cast; linarith) ((card_filter_le _ _).trans hcard),
    ?_, ?_⟩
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
