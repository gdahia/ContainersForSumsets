/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Rat.Floor
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Lemma

/-!
# Unwrapping a coset of a cyclic group into a progression of integers

Let `H` be a subgroup of `ZMod n` with `n ≠ 0`. The integers of an interval `Ico a₀ (a₀ + n)` whose
residues modulo `n` lie in a coset `x + H` are contained in an arithmetic progression with at most
`Nat.card H` terms. Indeed, the preimage of `H` in `ℤ` consists of the multiples of some `d` with
`0 < d`, so these integers are the elements of a residue class modulo `d` in the interval, and
reduction modulo `n` maps them injectively into `x + H`.

Consequently, if `S₀ ⊆ S` lies in the interval and its image in `ZMod n` lies in `x + H` up to a set
`A'`, then such a progression contains all but `#S - #S₀ + #A'` elements of `S`.

## Main statements

* `PopularSums.exists_progression_card_sdiff_add_le`: the existence of the progression.
-/

public section

open Finset
open scoped Pointwise

namespace PopularSums

/-- Reduction modulo `n` is injective on an interval of `n` consecutive integers. -/
lemma injOn_intCast_Ico (a : ℤ) (n : ℕ) :
    Set.InjOn ((↑) : ℤ → ZMod n) (Ico a (a + n) : Finset ℤ) := by
  intro x hx y hy hxy
  rw [mem_coe, mem_Ico] at hx hy
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hxy
  grind [Int.eq_zero_of_abs_lt_dvd hxy (abs_sub_lt_iff.2 ⟨by grind, by grind⟩)]

private lemma image_range_subset_filter_dvd {lo hi z₁ d z₀ : ℤ} {q : ℕ} (hd : 0 < d)
    (h₀ : z₀ ∈ {z ∈ Ico lo hi | d ∣ z - z₁}) (hq : z₀ + q * d ∈ {z ∈ Ico lo hi | d ∣ z - z₁}) :
    (range (q + 1)).image (fun i : ℕ ↦ z₀ + i * d) ⊆ {z ∈ Ico lo hi | d ∣ z - z₁} := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
  rw [mem_filter, mem_Ico] at h₀ hq ⊢
  obtain ⟨⟨hlo, -⟩, hdz₀⟩ := h₀
  obtain ⟨⟨-, hhi⟩, -⟩ := hq
  have hiq : (i : ℤ) ≤ q := mod_cast Nat.lt_succ_iff.1 (mem_range.1 hi)
  refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
  rw [add_sub_right_comm]
  exact dvd_add hdz₀ (dvd_mul_left d i)

/-- The integers of an interval that lie in a fixed residue class modulo a positive `d` are
contained in a progression of common difference `d` with as many terms as there are such
integers. -/
private lemma exists_filter_dvd_sub_subset_vadd (lo hi z₁ : ℤ) {d : ℤ} (hd : 0 < d) :
    ∃ a : ℤ, {z ∈ Ico lo hi | d ∣ z - z₁} ⊆
      a +ᵥ range #{z ∈ Ico lo hi | d ∣ z - z₁} • {d} := by
  obtain hP | hP := {z ∈ Ico lo hi | d ∣ z - z₁}.eq_empty_or_nonempty
  · exact ⟨0, by simp [hP]⟩
  refine ⟨min' _ hP, ?_⟩
  intro z hz
  have h₀ := min'_mem _ hP
  have hle := min'_le _ z hz
  obtain ⟨-, hdz⟩ := mem_filter.1 hz
  obtain ⟨-, hdz₀⟩ := mem_filter.1 h₀
  obtain ⟨q, hq⟩ : d ∣ z - min' _ hP := by simpa using dvd_sub hdz hdz₀
  lift q to ℕ using (by nlinarith)
  obtain rfl : z = min' _ hP + q * d := by grind
  have hcard := card_le_card (image_range_subset_filter_dvd hd h₀ hz)
  rw [card_image_of_injective _ fun i j hij ↦ by simpa [hd.ne'] using hij, card_range] at hcard
  exact vadd_mem_vadd_finset (mem_smul.2 ⟨q, mem_range.2 hcard, d, mem_singleton_self d, by simp⟩)

variable {n : ℕ} [NeZero n]

/-- A subgroup of `ZMod n` with `n ≠ 0` consists of the residues of the multiples of some positive
integer. -/
private lemma exists_pos_forall_intCast_mem_iff_dvd (H : AddSubgroup (ZMod n)) :
    ∃ d : ℤ, 0 < d ∧ ∀ z : ℤ, (z : ZMod n) ∈ H ↔ d ∣ z := by
  obtain ⟨d, hd⟩ :=
    (H.comap (Int.castAddHom (ZMod n))).isAddCyclic_iff_exists_zmultiples_eq.1 inferInstance
  have hmem (z : ℤ) : (z : ZMod n) ∈ H ↔ d ∣ z := by
    rw [← Int.mem_zmultiples_iff, hd]
    rfl
  refine ⟨|d|, abs_pos.2 ?_, fun z ↦ (hmem z).trans (abs_dvd d z).symm⟩
  rintro rfl
  exact NeZero.ne n (by simpa using (hmem n).1 (by simp))

/-- A set of integers in an interval of length `n` whose residues modulo `n` lie in a coset of `H`
has at most `Nat.card H` elements. -/
private lemma card_le_natCard_of_sub_mem {H : AddSubgroup (ZMod n)} {x : ZMod n} {a₀ : ℤ}
    {P : Finset ℤ} (hP : P ⊆ Ico a₀ (a₀ + n)) (hPH : ∀ z ∈ P, (z : ZMod n) - x ∈ H) :
    #P ≤ Nat.card H := by
  rw [← card_image_of_injOn (f := fun z : ℤ ↦ (z : ZMod n) - x) fun z hz z' hz' h ↦
    injOn_intCast_Ico a₀ n (hP hz) (hP hz') (sub_left_injective h), ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rw [coe_image]
  rintro _ ⟨z, hz, rfl⟩
  exact hPH z hz

/-- The integers of an interval of length `n` whose residues modulo `n` lie in a coset `x + H` of a
subgroup `H` of `ZMod n` are contained in an arithmetic progression with at most `Nat.card H`
terms. -/
private lemma exists_progression_of_sub_mem (H : AddSubgroup (ZMod n)) (x : ZMod n)
    (a₀ : ℤ) :
    ∃ (a d : ℤ) (L : ℕ), L ≤ Nat.card H ∧ ∀ z ∈ Ico a₀ (a₀ + n), (z : ZMod n) - x ∈ H →
      z ∈ (a +ᵥ range L • {d} : Finset ℤ) := by
  by_cases hz₁ : ∃ z₁ : ℤ, (z₁ : ZMod n) - x ∈ H
  · obtain ⟨z₁, hz₁⟩ := hz₁
    obtain ⟨d, hd, hdH⟩ := exists_pos_forall_intCast_mem_iff_dvd H
    have hiff (z : ℤ) : (z : ZMod n) - x ∈ H ↔ d ∣ z - z₁ := by
      rw [← hdH, Int.cast_sub, ← H.add_mem_cancel_left (y := (z : ZMod n) - z₁) hz₁,
        sub_add_sub_cancel']
    obtain ⟨a, ha⟩ := exists_filter_dvd_sub_subset_vadd a₀ (a₀ + n) z₁ hd
    refine ⟨a, d, #{z ∈ Ico a₀ (a₀ + n) | d ∣ z - z₁},
      card_le_natCard_of_sub_mem (x := x) (filter_subset _ _) ?_, ?_⟩
    · intro z hz
      exact (hiff z).2 (by grind)
    · intro z hz hzH
      exact ha (mem_filter.2 ⟨hz, (hiff z).1 hzH⟩)
  · exact ⟨0, 0, 0, Nat.zero_le _, fun z _ hzH ↦ (hz₁ ⟨z, hzH⟩).elim⟩

/-- Let `S₀ ⊆ S` lie in an interval of length `n`. If the image of `S₀` in `ZMod n` lies in a coset
of `H` up to a set `A'`, then an arithmetic progression with at most `Nat.card H` terms contains all
but `#S - #S₀ + #A'` elements of `S`. -/
lemma exists_progression_card_sdiff_add_le {S S₀ : Finset ℤ} {a₀ : ℤ} (hS₀ : S₀ ⊆ S)
    (hI : S₀ ⊆ Ico a₀ (a₀ + n)) (H : AddSubgroup (ZMod n)) (x : ZMod n)
    {A' : Finset (ZMod n)} (hA' : ∀ y ∈ S₀.image ((↑) : ℤ → ZMod n) \ A', y - x ∈ H) :
    ∃ (a d : ℤ) (L : ℕ), L ≤ Nat.card H ∧
      #(S \ (a +ᵥ range L • {d})) + #S₀ ≤ #S + #A' := by
  obtain ⟨a, d, L, hL, hcov⟩ := exists_progression_of_sub_mem H x a₀
  have hsub : S \ (a +ᵥ range L • {d}) ⊆ (S \ S₀) ∪ {z ∈ S₀ | Int.cast z ∈ A'} := by
    intro z hz
    obtain ⟨hzS, hzL⟩ := mem_sdiff.1 hz
    by_contra hz'
    simp only [mem_union, mem_sdiff, mem_filter, not_or, not_and, not_not] at hz'
    obtain ⟨hzS₀, hzA'⟩ := hz'
    exact hzL (hcov z (hI (hzS₀ hzS)) (hA' _ (mem_sdiff.2
      ⟨mem_image_of_mem _ (hzS₀ hzS), hzA' (hzS₀ hzS)⟩)))
  have hcard : #{z ∈ S₀ | Int.cast z ∈ A'} ≤ #A' :=
    card_le_card_of_injOn _ (fun z hz ↦ by simp_all)
      ((injOn_intCast_Ico a₀ n).mono (coe_subset.2 ((filter_subset _ _).trans hI)))
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_sdiff_of_subset hS₀] at hle
  exact ⟨a, d, L, hL, by grind [card_le_card hS₀]⟩

end PopularSums
