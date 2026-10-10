/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import ContainersForSumsets.Sumset.Numerics
import ContainersForSumsets.Sumset.Step

/-!
# The container iteration for sumsets

The proof of Theorem 4.2 of Campos, *On the number of sets with a given doubling constant*, when
`2 ≤ #Y` and `m > 2 ^ 20 / ε ^ 2 * log #Y`. Starting from the pair `(Y, ∅)`, every pair `(B, A)`
that is not terminal is replaced by its children. A pair is terminal if `#A > m`, or
`#B ≤ m / log #Y`, or at most `ε ^ 2 * #B ^ 2` pairs of elements of `B` have their sum outside
`A`. In every step `A` grows by `2 ^ (-13) * ε ^ 2 * (m / log #Y)` or `B` shrinks by the factor
`1 - 2 ^ (-8) * ε ^ 2`. Hence every pair is terminal after more than
`log #Y / (2 ^ (-13) * ε ^ 2) + log #Y / (2 ^ (-8) * ε ^ 2)` steps.
-/

public section

open Finset Real
open scoped Pointwise

namespace SumsetContainers

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {Y : Finset G} {m t : ℕ} {ε : ℝ}
  {p q : Finset G × Finset G}

/-- A pair `(B, A)` is terminal if `#A > m`, or `#B * log #Y ≤ m`, or at most `ε ^ 2 * #B ^ 2`
pairs of elements of `B` have their sum outside `A`. -/
private def IsTerminal (Y : Finset G) (m : ℕ) (ε : ℝ) (p : Finset G × Finset G) : Prop :=
  m < #p.2 ∨ #p.1 * log #Y ≤ m ∨
    (#{b ∈ p.1 ×ˢ p.1 | b.1 + b.2 ∉ p.2} : ℝ) ≤ ε ^ 2 * #p.1 ^ 2

/-- A pair `(B, A)` has progressed `t` times if there are `g` and `s` with `g + s = t` such that
`#A ≥ g * (2 ^ (-13) * ε ^ 2 * (m / log #Y))` and `#B ≤ (1 - 2 ^ (-8) * ε ^ 2) ^ s * #Y`. -/
private def HasProgress (Y : Finset G) (m : ℕ) (ε : ℝ) (t : ℕ) (p : Finset G × Finset G) : Prop :=
  ∃ g s : ℕ, g + s = t ∧ g * (2⁻¹ ^ 13 * ε ^ 2 * (m / log #Y)) ≤ #p.2 ∧
    (#p.1 : ℝ) ≤ (1 - 2⁻¹ ^ 8 * ε ^ 2) ^ s * #Y

omit [AddCommGroup G] [DecidableEq G] in
/-- A pair `(B', A')` with `B' ⊆ B` and `A ⊆ A'` in which `A'` is larger than `A` by
`2 ^ (-13) * ε ^ 2 * (m / log #Y)` or `B'` is smaller than `B` by the factor
`1 - 2 ^ (-8) * ε ^ 2` has progressed once more than `(B, A)`. -/
private lemma HasProgress.succ (hε : 0 < ε) (hε' : ε < 1 / 4)
    (hp : HasProgress Y m ε t p) (h1 : q.1 ⊆ p.1) (h2 : p.2 ⊆ q.2)
    (h : #p.2 + 2⁻¹ ^ 13 * ε ^ 2 * (m / log #Y) ≤ #q.2 ∨
      (#q.1 : ℝ) ≤ (1 - 2⁻¹ ^ 8 * ε ^ 2) * #p.1) :
    HasProgress Y m ε (t + 1) q := by
  obtain ⟨g, s, rfl, hg, hs⟩ := hp
  have h1' : (#q.1 : ℝ) ≤ #p.1 := mod_cast card_le_card h1
  have h2' : (#p.2 : ℝ) ≤ #q.2 := mod_cast card_le_card h2
  obtain h | h := h
  · exact ⟨g + 1, s, by grind, by grind, h1'.trans hs⟩
  · refine ⟨g, s + 1, by grind, hg.trans h2', h.trans ?_⟩
    rw [pow_succ' _ s, mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (by nlinarith)

/-- The successors of a pair: the pair itself if it is terminal, its children otherwise. -/
private lemma exists_successors (hε : 0 < ε) (hε' : ε < 1 / 4) (hY : 2 ≤ #Y)
    (hm : 2 ^ 20 / ε ^ 2 * log #Y < m) (hp : p.1 ⊆ Y ∧ p.2 ⊆ Y + Y) :
    ∃ 𝒞 : Finset (Finset G × Finset G),
      #𝒞 ≤ (#Y ^ 7) ^ ⌈√(m / log #Y)⌉₊ ∧
      (∀ q ∈ 𝒞, q.1 ⊆ Y ∧ q.2 ⊆ Y + Y) ∧
      (∀ q ∈ 𝒞, ∀ t, IsTerminal Y m ε p ∨ HasProgress Y m ε t p →
        IsTerminal Y m ε q ∨ HasProgress Y m ε (t + 1) q) ∧
      ∀ J ⊆ p.1, ∀ I : Finset G, p.2 ⊆ I → J + J ⊆ I → #I ≤ m →
        ∃ q ∈ 𝒞, q.2 ⊆ I ∧ J ⊆ q.1 := by
  by_cases hp' : IsTerminal Y m ε p
  · exact ⟨{p}, by simpa using Nat.one_le_pow _ _ (by positivity), by simpa using hp,
      by simp [hp'], fun J hJ I hI _ _ ↦ ⟨p, mem_singleton_self p, hI, hJ⟩⟩
  · have h := hp'
    rw [IsTerminal, not_or, not_or, not_le, not_le] at h
    obtain ⟨𝒞, h𝒞, hsub, hcov⟩ := exists_children hε hε' hY hm hp.2 hp.1 h.2.1 h.2.2
    refine ⟨𝒞, h𝒞, fun q hq ↦ ⟨(hsub q hq).1.trans hp.1, (hsub q hq).2.2.1⟩,
      fun q hq t ht ↦ .inr ?_, hcov⟩
    exact (ht.resolve_left hp').succ hε hε' (hsub q hq).1 (hsub q hq).2.1 (hsub q hq).2.2.2

/-- The family of pairs after `t` steps of the iteration. -/
private lemma exists_level (hε : 0 < ε) (hε' : ε < 1 / 4) (hY : 2 ≤ #Y)
    (hm : 2 ^ 20 / ε ^ 2 * log #Y < m) (t : ℕ) :
    ∃ 𝒜 : Finset (Finset G × Finset G),
      #𝒜 ≤ ((#Y ^ 7) ^ ⌈√(m / log #Y)⌉₊) ^ t ∧
      (∀ p ∈ 𝒜, p.1 ⊆ Y ∧ p.2 ⊆ Y + Y) ∧
      (∀ p ∈ 𝒜, IsTerminal Y m ε p ∨ HasProgress Y m ε t p) ∧
      ∀ J ⊆ Y, ∀ I : Finset G, J + J ⊆ I → #I ≤ m → ∃ p ∈ 𝒜, p.2 ⊆ I ∧ J ⊆ p.1 := by
  induction t with
  | zero =>
    exact ⟨{(Y, ∅)}, by simp, by simp, by simp [HasProgress],
      fun J hJ I _ _ ↦ ⟨_, mem_singleton_self _, empty_subset _, hJ⟩⟩
  | succ t ih =>
    obtain ⟨𝒜, hcard, hsub, hprog, hcov⟩ := ih
    choose! 𝒞 h𝒞 hsub' hprog' hcov' using
      fun (p : Finset G × Finset G) (hp : p.1 ⊆ Y ∧ p.2 ⊆ Y + Y) ↦
        exists_successors hε hε' hY hm hp
    refine ⟨𝒜.biUnion 𝒞, ?_, ?_, ?_, ?_⟩
    · rw [pow_succ]
      exact (card_biUnion_le_card_mul _ _ _ fun p hp ↦ h𝒞 p (hsub p hp)).trans
        (Nat.mul_le_mul_right _ hcard)
    · intro q hq
      obtain ⟨p, hp, hq⟩ := mem_biUnion.1 hq
      exact hsub' p (hsub p hp) q hq
    · intro q hq
      obtain ⟨p, hp, hq⟩ := mem_biUnion.1 hq
      exact hprog' p (hsub p hp) q hq t (hprog p hp)
    · intro J hJ I hI hIm
      obtain ⟨p, hp, hpI, hJp⟩ := hcov J hJ I hI hIm
      obtain ⟨q, hq, h⟩ := hcov' p (hsub p hp) J hJp I hpI hI hIm
      exact ⟨q, mem_biUnion.2 ⟨p, hp, hq⟩, h⟩

/-- A pair that has progressed often enough is terminal. -/
private lemma isTerminal_of_hasProgress (hε : 0 < ε) (hε' : ε < 1 / 4) (hY : 2 ≤ #Y)
    (hm : 2 ^ 20 / ε ^ 2 * log #Y < m)
    (ht : log #Y / (2⁻¹ ^ 13 * ε ^ 2) + log #Y / (2⁻¹ ^ 8 * ε ^ 2) < t)
    (hp : HasProgress Y m ε t p) : IsTerminal Y m ε p := by
  obtain ⟨g, s, rfl, hg, hs⟩ := hp
  have hL : 0 < log #Y := by grind [half_le_log_natCast hY]
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  obtain h | h : log #Y / (2⁻¹ ^ 13 * ε ^ 2) < g ∨ log #Y / (2⁻¹ ^ 8 * ε ^ 2) < s := by
    grind
  · exact .inl (mod_cast lt_of_div_lt_of_mul_le (by positivity) hL hm0 h hg)
  · have h0 : #p.1 = 0 := Nat.lt_one_iff.1 (mod_cast lt_one_of_le_pow_mul (by positivity)
      (by nlinarith) (mod_cast (by grind : 0 < #Y)) h hs)
    exact .inr (.inl (by simp [h0]))

omit [AddCommGroup G] [DecidableEq G] in
/-- The number of pairs after `t ≤ log #Y / (2 ^ (-13) * ε ^ 2) + log #Y / (2 ^ (-8) * ε ^ 2) + 1`
steps is at most the bound of Theorem 4.2. -/
private lemma cast_card_le_exp (hε : 0 < ε) (hε' : ε < 1 / 4) (hY : 2 ≤ #Y)
    (hm : 2 ^ 20 / ε ^ 2 * log #Y < m)
    (ht : t ≤ log #Y / (2⁻¹ ^ 13 * ε ^ 2) + log #Y / (2⁻¹ ^ 8 * ε ^ 2) + 1)
    {𝒜 : Finset (Finset G × Finset G)} (h𝒜 : #𝒜 ≤ ((#Y ^ 7) ^ ⌈√(m / log #Y)⌉₊) ^ t) :
    (#𝒜 : ℝ) ≤ exp (2 ^ 16 / ε ^ 2 * √m * log #Y ^ (3 / 2 : ℝ)) := by
  refine natCast_le_exp_of_le_pow (n := #Y) (k := 7 * ⌈√(m / log #Y)⌉₊ * t) (by grind)
    (h𝒜.trans_eq (by rw [← pow_mul, ← pow_mul, mul_assoc])) ?_
  push_cast
  exact seven_mul_mul_mul_le hε hε' (half_le_log_natCast hY) hm
    (Nat.ceil_lt_add_one (sqrt_nonneg _)).le (by positivity) ht

/-- Theorem 4.2 when `2 ≤ #Y` and `m > 2 ^ 20 / ε ^ 2 * log #Y`. -/
lemma exists_containers_of_lt (hε : 0 < ε) (hε' : ε < 1 / 4) (hY : 2 ≤ #Y)
    (hm : 2 ^ 20 / ε ^ 2 * log #Y < m) :
    ∃ 𝒜 : Finset (Finset G × Finset G),
      (#𝒜 : ℝ) ≤ exp (2 ^ 16 / ε ^ 2 * √m * log #Y ^ (3 / 2 : ℝ)) ∧
      (∀ p ∈ 𝒜, p.1 ⊆ Y ∧ p.2 ⊆ Y + Y) ∧
      (∀ J ⊆ Y, ∀ I : Finset G, J + J ⊆ I → #I ≤ m → ∃ p ∈ 𝒜, p.2 ⊆ I ∧ J ⊆ p.1) ∧
      ∀ p ∈ 𝒜, #p.2 ≤ m ∧
        (#p.1 * log #Y ≤ m ∨
          (#{b ∈ p.1 ×ˢ p.1 | b.1 + b.2 ∉ p.2} : ℝ) ≤ ε ^ 2 * #p.1 ^ 2) := by
  obtain ⟨𝒜, hcard, hsub, hprog, hcov⟩ := exists_level hε hε' hY hm
    (⌊log #Y / (2⁻¹ ^ 13 * ε ^ 2) + log #Y / (2⁻¹ ^ 8 * ε ^ 2)⌋₊ + 1)
  have ht := Nat.lt_floor_add_one (log #Y / (2⁻¹ ^ 13 * ε ^ 2) + log #Y / (2⁻¹ ^ 8 * ε ^ 2))
  have ht' := Nat.floor_le
    (by positivity : 0 ≤ log #Y / (2⁻¹ ^ 13 * ε ^ 2) + log #Y / (2⁻¹ ^ 8 * ε ^ 2))
  refine ⟨{p ∈ 𝒜 | #p.2 ≤ m}, cast_card_le_exp hε hε' hY hm (by grind)
    ((card_filter_le _ _).trans hcard), fun p hp ↦ hsub p (mem_filter.1 hp).1,
    fun J hJ I hI hIm ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨p, hp, hpI, hJp⟩ := hcov J hJ I hI hIm
    exact ⟨p, mem_filter.2 ⟨hp, (card_le_card hpI).trans hIm⟩, hpI, hJp⟩
  · rw [mem_filter] at hp
    exact ⟨hp.2, ((hprog p hp.1).elim id
      (isTerminal_of_hasProgress hε hε' hY hm (mod_cast ht))).resolve_left hp.2.not_gt⟩

end SumsetContainers
