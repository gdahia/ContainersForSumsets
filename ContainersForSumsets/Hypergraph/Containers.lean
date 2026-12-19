/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.Hypergraph.Construction
import ContainersForSumsets.Hypergraph.Fingerprint
import ContainersForSumsets.Hypergraph.Progress
import ContainersForSumsets.Hypergraph.RoundBasic
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.TypeStar

/-!
# The asymmetric container lemma

The variant of the asymmetric container lemma of Morris, Samotij and Saxton stated as Theorem 2.2
of Campos, *On the number of sets with a given doubling constant*.

Let `H` be a hypergraph on `V₀ ∪ V₁` whose edges are pairs `(e₀, e₁)` with `e₀ ⊆ V₀`, `e₁ ⊆ V₁`,
`#e₀ ≤ r₀` and `#e₁ = r₁`. A pair `(I, J)` is independent if no edge `(e₀, e₁)` has `e₀` disjoint
from `I` and `e₁ ⊆ J`. Under a bound on the degrees of `H`, every independent pair `(I, J)` with
`#I ≤ m` and `J ⊆ V₁` has a fingerprint `(S₀, S₁)` with `S₀ ⊆ V₀ \ I`, `S₁ ⊆ J`, `#S₀ ≤ r₀ * b` and
`#S₁ ≤ r₁ * b`. It also has a container `(A, B) = (f₀ S₀ S₁, f₁ S₀ S₁)` depending only on the
fingerprint, with `A ⊆ I` and `J ⊆ B`, such that `delta₀ r₀ r₁ R * q ≤ #A` or
`#B ≤ (1 - delta₁ r₀ r₁ R) * #V₁`.

## Main statements

* `AsymmetricContainers.exists_container_of_fingerprint`: the lemma with the constants `delta₀` and
  `delta₁` for the two alternatives.
* `AsymmetricContainers.exists_container_of_fingerprint'`: the lemma with the constant of Theorem
  2.2 of Campos for both alternatives.
-/

public section

open Finset

namespace AsymmetricContainers

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

section Valid

variable {P : Params} {G : Multiset (Finset α × Finset β)} {V₀ I : Finset α} {V₁ J : Finset β}

private lemma card_sdiff_rej_le (hP : P.Valid G V₀ V₁) (hind : IsIndep G I J)
    (hs : stopRound P G (V₀ \ I) J < P.r₁) :
    #(V₁ \ (round₁ P G (V₀ \ I) J (stopRound P G (V₀ \ I) J)).rej) ≤
      (1 - delta₁ P.r₀ P.r₁ P.R) * P.v₁ := by
  rw [cast_card_sdiff (round₁_rej_subset hP _ _ _), hP.card_V₁]
  linarith [delta₁_mul_le_card_rej hP hind hs]

private lemma round₀_rej_subset_inter (hP : P.Valid G V₀ V₁) (s : ℕ) :
    (round₀ P G (V₀ \ I) J s).rej ⊆ V₀ ∩ I := by
  intro v hv
  grind [round₀_rej_subset hP _ _ _ hv, disjoint_left.1 disjoint_run_rej hv]

/-- Under the hypotheses of the asymmetric container lemma, the fingerprint of an independent pair
and the container computed from it have the required properties. -/
private lemma exists_fingerprint_of_valid (hP : P.Valid G V₀ V₁) (hJ : J ⊆ V₁) (hI : #I ≤ P.m)
    (hind : IsIndep G I J) :
    ∃ S₀ S₁, S₀ ⊆ V₀ \ I ∧ S₁ ⊆ J ∧ #S₀ ≤ P.r₀ * P.b ∧ #S₁ ≤ P.r₁ * P.b ∧
      container₀ P G S₀ S₁ ⊆ V₀ ∩ I ∧ J ⊆ container₁ P G V₁ S₀ S₁ ∧
      container₁ P G V₁ S₀ S₁ ⊆ V₁ ∧
      (delta₀ P.r₀ P.r₁ P.R * P.q ≤ #(container₀ P G S₀ S₁) ∨
        #(container₁ P G V₁ S₀ S₁) ≤ (1 - delta₁ P.r₀ P.r₁ P.R) * P.v₁) ∧
      (S₀.Nonempty → delta₀ P.r₀ P.r₁ P.R * P.q ≤ #(container₀ P G S₀ S₁)) := by
  have hstop : ∃ s, Stops P G (V₀ \ I) J s := (exists_stops hP hind).imp fun _ ⟨_, h⟩ ↦ h
  refine ⟨fingerprint₀ P G (V₀ \ I) J, fingerprint₁ P G (V₀ \ I) J, fingerprint₀_subset,
    fingerprint₁_subset, card_fingerprint₀_le (stopRound_lt hP hind), card_fingerprint₁_le, ?_⟩
  rw [container₀_fingerprint hstop, container₁_fingerprint V₁ hstop]
  obtain hs | hs := lt_or_ge (stopRound P G (V₀ \ I) J) P.r₁
  · rw [container₀_of_lt hs, container₁_of_lt hs]
    exact ⟨empty_subset _, subset_sdiff.2 ⟨hJ, disjoint_run_rej.symm⟩, sdiff_subset,
      .inr (card_sdiff_rej_le hP hind hs),
      fun h ↦ absurd (le_stopRound_of_fingerprint₀_nonempty h) hs.not_ge⟩
  · rw [container₀_of_le hs, container₁_of_le hs]
    exact ⟨round₀_rej_subset_inter hP _, hJ, Subset.rfl,
      .inl (delta₀_mul_le_card_rej hP hI hind hs),
      fun _ ↦ delta₀_mul_le_card_rej hP hI hind hs⟩

end Valid

private lemma deg_val_le {r₀ r₁ b m : ℕ} {R q : ℝ} {V₁ : Finset β}
    {H : Finset (Finset α × Finset β)}
    (hdeg : ∀ (T₀ : Finset α) (T₁ : Finset β), T₀.Nonempty ∨ T₁.Nonempty →
      #(H.filter fun (e₀, e₁) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ e₁) ≤
        R * b ^ (#T₀ + #T₁ - 1) / (m ^ #T₀ * #V₁ ^ #T₁) * #H *
          if T₀.Nonempty then m / q else 1)
    {T₀ : Finset α} {T₁ : Finset β} (hT : (T₀, T₁) ≠ (∅, ∅)) :
    deg H.val (T₀, T₁) ≤ (⟨r₀, r₁, b, m, #V₁, #H, R, q⟩ : Params).initDegBound #T₀ #T₁ := by
  rw [deg, Multiset.countP_eq_card_filter, ← filter_val, ← card_def, Params.initDegBound]
  simp only [card_pos]
  exact hdeg T₀ T₁ (by grind [ne_empty_iff_nonempty])

/-- The asymmetric container lemma for a finset of edges `(e₀, e₁)`, with separate constants
`delta₀` and `delta₁` for the two alternatives. -/
lemma exists_container_of_fingerprint {r₀ r₁ b m : ℕ} {R q : ℝ} {V₀ : Finset α}
    {V₁ : Finset β} {H : Finset (Finset α × Finset β)} (hH : H.Nonempty)
    (hV : ∀ e₀ e₁, (e₀, e₁) ∈ H → e₀ ⊆ V₀ ∧ e₁ ⊆ V₁)
    (hr : ∀ e₀ e₁, (e₀, e₁) ∈ H → #e₀ ≤ r₀ ∧ #e₁ = r₁) (hR : 0 < R) (hq : 0 < q) (hb : 0 < b)
    (hbm : b ≤ m) (hbV : b ≤ #V₁)
    (hdeg : ∀ (T₀ : Finset α) (T₁ : Finset β), T₀.Nonempty ∨ T₁.Nonempty →
      #(H.filter fun (e₀, e₁) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ e₁) ≤
        R * b ^ (#T₀ + #T₁ - 1) / (m ^ #T₀ * #V₁ ^ #T₁) * #H *
          if T₀.Nonempty then m / q else 1) :
    ∃ (f₀ : Finset α → Finset β → Finset α) (f₁ : Finset α → Finset β → Finset β),
      ∀ (I : Finset α) (J : Finset β), J ⊆ V₁ → #I ≤ m →
        (∀ e₀ e₁, (e₀, e₁) ∈ H → ¬(Disjoint e₀ I ∧ e₁ ⊆ J)) →
        ∃ S₀ S₁, S₀ ⊆ V₀ \ I ∧ S₁ ⊆ J ∧ #S₀ ≤ r₀ * b ∧ #S₁ ≤ r₁ * b ∧
          f₀ S₀ S₁ ⊆ V₀ ∩ I ∧ J ⊆ f₁ S₀ S₁ ∧ f₁ S₀ S₁ ⊆ V₁ ∧
          (delta₀ r₀ r₁ R * q ≤ #(f₀ S₀ S₁) ∨ #(f₁ S₀ S₁) ≤ (1 - delta₁ r₀ r₁ R) * #V₁) ∧
          (S₀.Nonempty → delta₀ r₀ r₁ R * q ≤ #(f₀ S₀ S₁)) := by
  have hP : (⟨r₀, r₁, b, m, #V₁, #H, R, q⟩ : Params).Valid H.val V₀ V₁ :=
    ⟨rfl, hH.card_pos, rfl, hV, hr, hR, hq, hb, hbm, hbV, fun _ _ ↦ deg_val_le hdeg⟩
  exact ⟨container₀ _ H.val, container₁ _ H.val V₁,
    fun I J hJ hI hind ↦ exists_fingerprint_of_valid hP hJ hI hind⟩

private lemma sub_one_mul_add_two_add_one_le {k n : ℕ} (hk : k ≤ n) (hn : n ≠ 0) :
    (k - 1) * (n + 2) + 1 ≤ (n + 1) * n := by
  nlinarith [Nat.sub_le k 1, Nat.sub_one_lt hn, Nat.sub_le_sub_right hk 1]

private lemma inv_two_pow_div_le_delta₀ {r₀ r₁ : ℕ} {R : ℝ} (hR : 0 < R) (h : r₀ + r₁ ≠ 0) :
    2⁻¹ ^ ((r₀ + r₁ + 1) * (r₀ + r₁)) / R ≤ delta₀ r₀ r₁ R := by
  rw [delta₀]
  gcongr ?_ / R
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (sub_one_mul_add_two_add_one_le le_rfl h)

private lemma inv_two_pow_div_le_delta₁ {r₀ r₁ : ℕ} {R : ℝ} (hR : 0 < R) (h : r₀ + r₁ ≠ 0) :
    2⁻¹ ^ ((r₀ + r₁ + 1) * (r₀ + r₁)) / R ≤ delta₁ r₀ r₁ R := by
  rw [delta₁]
  gcongr ?_ / R
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (sub_one_mul_add_two_add_one_le (by grind) h)

/-- Theorem 2.2 of Campos, *On the number of sets with a given doubling constant*, for a finset of
edges `(e₀, e₁)`, with `δ = 2⁻¹ ^ ((r₀ + r₁ + 1) * (r₀ + r₁)) / R`. -/
lemma exists_container_of_fingerprint' {r₀ r₁ b m : ℕ} {R q : ℝ} {V₀ : Finset α}
    {V₁ : Finset β} {H : Finset (Finset α × Finset β)} (hH : H.Nonempty)
    (hV : ∀ e₀ e₁, (e₀, e₁) ∈ H → e₀ ⊆ V₀ ∧ e₁ ⊆ V₁)
    (hr : ∀ e₀ e₁, (e₀, e₁) ∈ H → #e₀ ≤ r₀ ∧ #e₁ = r₁) (hR : 0 < R) (hq : 0 < q) (hb : 0 < b)
    (hbm : b ≤ m) (hbV : b ≤ #V₁)
    (hdeg : ∀ (T₀ : Finset α) (T₁ : Finset β), T₀.Nonempty ∨ T₁.Nonempty →
      #(H.filter fun (e₀, e₁) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ e₁) ≤
        R * b ^ (#T₀ + #T₁ - 1) / (m ^ #T₀ * #V₁ ^ #T₁) * #H *
          if T₀.Nonempty then m / q else 1) :
    ∃ (f₀ : Finset α → Finset β → Finset α) (f₁ : Finset α → Finset β → Finset β),
      ∀ (I : Finset α) (J : Finset β), J ⊆ V₁ → #I ≤ m →
        (∀ e₀ e₁, (e₀, e₁) ∈ H → ¬(Disjoint e₀ I ∧ e₁ ⊆ J)) →
        ∃ S₀ S₁, S₀ ⊆ V₀ \ I ∧ S₁ ⊆ J ∧ #S₀ ≤ r₀ * b ∧ #S₁ ≤ r₁ * b ∧
          f₀ S₀ S₁ ⊆ V₀ ∩ I ∧ J ⊆ f₁ S₀ S₁ ∧ f₁ S₀ S₁ ⊆ V₁ ∧
          (2⁻¹ ^ ((r₀ + r₁ + 1) * (r₀ + r₁)) / R * q ≤ #(f₀ S₀ S₁) ∨
            #(f₁ S₀ S₁) ≤ (1 - 2⁻¹ ^ ((r₀ + r₁ + 1) * (r₀ + r₁)) / R) * #V₁) ∧
          (S₀.Nonempty → 2⁻¹ ^ ((r₀ + r₁ + 1) * (r₀ + r₁)) / R * q ≤ #(f₀ S₀ S₁)) := by
  obtain ⟨f₀, f₁, hf⟩ := exists_container_of_fingerprint hH hV hr hR hq hb hbm hbV hdeg
  refine ⟨f₀, f₁, ?_⟩
  intro I J hJ hI hind
  obtain hn | hn := eq_or_ne (r₀ + r₁) 0
  · obtain ⟨⟨e₀, e₁⟩, he⟩ := hH
    have : #e₀ = 0 ∧ #e₁ = 0 := by grind [hr _ _ he]
    exact (hind _ _ he ⟨by simp_all, by simp_all⟩).elim
  obtain ⟨S₀, S₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := hf I J hJ hI hind
  exact ⟨S₀, S₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
    h₈.imp (fun h ↦ by grw [inv_two_pow_div_le_delta₀ hR hn, h])
      fun h ↦ by grw [h, ← inv_two_pow_div_le_delta₁ hR hn],
    fun hS ↦ by grw [inv_two_pow_div_le_delta₀ hR hn, h₉ hS]⟩

end AsymmetricContainers
