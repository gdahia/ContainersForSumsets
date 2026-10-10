/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.Hypergraph.Levels
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
import ContainersForSumsets.Hypergraph.Fingerprint
import ContainersForSumsets.Hypergraph.Progress
import ContainersForSumsets.Hypergraph.RoundBasic
import Mathlib.Data.Finset.CastCard
import Mathlib.Tactic.Linarith

/-!
# The asymmetric container lemma

The variant of the asymmetric container lemma of Morris, Samotij and Saxton stated as Theorem 2.2
of Campos, *On the number of sets with a given doubling constant*.

Let `H` be a hypergraph on `V₀ ∪ V₁` whose edges are pairs `e` with `e.1 ⊆ V₀`, `e.2 ⊆ V₁`,
`#e.1 ≤ r₀` and `#e.2 = r₁`. A pair `(I, J)` is independent if no edge `e` has `e.1` disjoint from
`I` and `e.2 ⊆ J`. Under a bound on the degrees of `H`, every independent pair `(I, J)` with
`#I ≤ m` and `J ⊆ V₁` has a fingerprint `S` with `S.1 ⊆ V₀ \ I`, `S.2 ⊆ J`, `#S.1 ≤ r₀ * b` and
`#S.2 ≤ r₁ * b`, and a container `(A, B) = f S` depending only on `S`, with `A ⊆ I` and `J ⊆ B`,
such that `#A ≥ growConst r₀ r₁ R * q` or `#B ≤ (1 - shrinkConst r₀ r₁ R) * #V₁`.
-/

public section

open Finset

namespace AsymmetricContainers

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

section Valid

variable {P : Params} {G : Multiset (Finset α × Finset β)} {V₀ I : Finset α} {V₁ J : Finset β}

private lemma card_sdiff_rej_le (hP : P.Valid G V₀ V₁) (hind : IsIndep G I J)
    (hs : stopIdx P G (V₀ \ I, J) < P.r₁) :
    (#(V₁ \ (round₁ P G (V₀ \ I, J) (stopIdx P G (V₀ \ I, J))).rej) : ℝ) ≤
      (1 - shrinkConst P.r₀ P.r₁ P.R) * P.v₁ := by
  rw [cast_card_sdiff (round₁_rej_subset hP _ _), hP.card_V₁]
  linarith [shrinkConst_mul_le_card_rej hP hind hs]

private lemma round₀_rej_subset_inter (hP : P.Valid G V₀ V₁) (s : ℕ) :
    (round₀ P G (V₀ \ I, J) s).rej ⊆ V₀ ∩ I := by
  intro v hv
  have hV := round₀_rej_subset hP _ _ hv
  have hd := disjoint_left.1 disjoint_run_rej hv
  grind

/-- Under the hypotheses of the asymmetric container lemma, the fingerprint of an independent
pair and the container computed from it have the required properties. -/
private lemma exists_fingerprint_of_valid (hP : P.Valid G V₀ V₁) (hJ : J ⊆ V₁) (hI : #I ≤ P.m)
    (hind : IsIndep G I J) :
    ∃ S : Finset α × Finset β, S.1 ⊆ V₀ \ I ∧ S.2 ⊆ J ∧ #S.1 ≤ P.r₀ * P.b ∧
      #S.2 ≤ P.r₁ * P.b ∧ (container P G V₁ S).1 ⊆ V₀ ∩ I ∧ J ⊆ (container P G V₁ S).2 ∧
      (container P G V₁ S).2 ⊆ V₁ ∧
      (growConst P.r₀ P.r₁ P.R * P.q ≤ #(container P G V₁ S).1 ∨
        (#(container P G V₁ S).2 : ℝ) ≤ (1 - shrinkConst P.r₀ P.r₁ P.R) * P.v₁) ∧
      (S.1.Nonempty → growConst P.r₀ P.r₁ P.R * P.q ≤ #(container P G V₁ S).1) := by
  have hgrow := growConst_mul_le_card_rej hP hI hind
  refine ⟨fingerprint P G (V₀ \ I, J), fingerprint_fst_subset, fingerprint_snd_subset,
    card_fingerprint_fst_le (stopIdx_lt hP hind), card_fingerprint_snd_le, ?_⟩
  rw [container_fingerprint V₁ ((exists_stops hP hind).imp fun _ h ↦ h.2), container]
  split_ifs with hs
  · exact ⟨empty_subset _, subset_sdiff.2 ⟨hJ, disjoint_run_rej.symm⟩, sdiff_subset,
      .inr (card_sdiff_rej_le hP hind hs),
      fun h ↦ absurd (le_stopIdx_of_fingerprint_fst_nonempty h) hs.not_ge⟩
  · exact ⟨round₀_rej_subset_inter hP _, hJ, Subset.rfl, .inl (hgrow (not_lt.1 hs)),
      fun _ ↦ hgrow (not_lt.1 hs)⟩

end Valid

private lemma deg_val_le {r₀ r₁ b m : ℕ} {R q : ℝ} {V₁ : Finset β}
    {H : Finset (Finset α × Finset β)}
    (hdeg : ∀ (T₀ : Finset α) (T₁ : Finset β), T₀.Nonempty ∨ T₁.Nonempty →
      (#{e ∈ H | T₀ ⊆ e.1 ∧ T₁ ⊆ e.2} : ℝ) ≤
        R * b ^ (#T₀ + #T₁ - 1) / (m ^ #T₀ * #V₁ ^ #T₁) * #H *
          if T₀.Nonempty then m / q else 1)
    (T : Finset α × Finset β) (hT : T ≠ (∅, ∅)) :
    (deg H.val T : ℝ) ≤ (⟨r₀, r₁, b, m, #V₁, #H, R, q⟩ : Params).weight #T.1 #T.2 := by
  rw [deg, Multiset.countP_eq_card_filter, ← filter_val, ← card_def, Params.weight]
  simp only [card_pos]
  exact hdeg T.1 T.2 (by grind [Prod.ext_iff, nonempty_iff_ne_empty])

/-- **The asymmetric container lemma**, with separate constants for the two alternatives. -/
theorem exists_container_of_fingerprint {r₀ r₁ b m : ℕ} {R q : ℝ} {V₀ : Finset α}
    {V₁ : Finset β} {H : Finset (Finset α × Finset β)} (hH : H.Nonempty)
    (hV : ∀ e ∈ H, e.1 ⊆ V₀ ∧ e.2 ⊆ V₁) (hr : ∀ e ∈ H, #e.1 ≤ r₀ ∧ #e.2 = r₁) (hR : 0 < R)
    (hq : 0 < q) (hb : 0 < b) (hbm : b ≤ m) (hbV : b ≤ #V₁)
    (hdeg : ∀ (T₀ : Finset α) (T₁ : Finset β), T₀.Nonempty ∨ T₁.Nonempty →
      (#{e ∈ H | T₀ ⊆ e.1 ∧ T₁ ⊆ e.2} : ℝ) ≤
        R * b ^ (#T₀ + #T₁ - 1) / (m ^ #T₀ * #V₁ ^ #T₁) * #H *
          if T₀.Nonempty then m / q else 1) :
    ∃ f : Finset α × Finset β → Finset α × Finset β,
      ∀ (I : Finset α) (J : Finset β), J ⊆ V₁ → #I ≤ m →
        (∀ e ∈ H, ¬(Disjoint e.1 I ∧ e.2 ⊆ J)) →
        ∃ S : Finset α × Finset β, S.1 ⊆ V₀ \ I ∧ S.2 ⊆ J ∧ #S.1 ≤ r₀ * b ∧ #S.2 ≤ r₁ * b ∧
          (f S).1 ⊆ V₀ ∩ I ∧ J ⊆ (f S).2 ∧ (f S).2 ⊆ V₁ ∧
          (growConst r₀ r₁ R * q ≤ #(f S).1 ∨
            (#(f S).2 : ℝ) ≤ (1 - shrinkConst r₀ r₁ R) * #V₁) ∧
          (S.1.Nonempty → growConst r₀ r₁ R * q ≤ #(f S).1) := by
  have hP : (⟨r₀, r₁, b, m, #V₁, #H, R, q⟩ : Params).Valid H.val V₀ V₁ :=
    ⟨rfl, hH.card_pos, rfl, hV, hr, hR, hq, hb, hbm, hbV, deg_val_le hdeg⟩
  exact ⟨container _ H.val V₁, fun I J hJ hI hind ↦ exists_fingerprint_of_valid hP hJ hI hind⟩

private lemma exponent_le {k n : ℕ} (hk : k ≤ n) (hn : n ≠ 0) :
    (k - 1) * (n + 2) + 1 ≤ (n + 1) * n := by
  nlinarith [Nat.sub_le k 1, Nat.sub_one_lt hn, Nat.sub_le_sub_right hk 1]

private lemma const_le_growConst {r₀ r₁ : ℕ} {R : ℝ} (hR : 0 < R) (h : r₀ + r₁ ≠ 0) :
    2⁻¹ ^ ((r₀ + r₁ + 1) * (r₀ + r₁)) / R ≤ growConst r₀ r₁ R := by
  rw [growConst]
  gcongr ?_ / R
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (exponent_le le_rfl h)

private lemma const_le_shrinkConst {r₀ r₁ : ℕ} {R : ℝ} (hR : 0 < R) (h : r₀ + r₁ ≠ 0) :
    2⁻¹ ^ ((r₀ + r₁ + 1) * (r₀ + r₁)) / R ≤ shrinkConst r₀ r₁ R := by
  rw [shrinkConst]
  gcongr ?_ / R
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (exponent_le (by grind) h)

/-- **Theorem 2.2** of Campos, *On the number of sets with a given doubling constant*, with
`δ = 2 ^ (-(r₀ + r₁ + 1) * (r₀ + r₁)) / R`. -/
theorem exists_container_of_fingerprint' {r₀ r₁ b m : ℕ} {R q : ℝ} {V₀ : Finset α}
    {V₁ : Finset β} {H : Finset (Finset α × Finset β)} (hH : H.Nonempty)
    (hV : ∀ e ∈ H, e.1 ⊆ V₀ ∧ e.2 ⊆ V₁) (hr : ∀ e ∈ H, #e.1 ≤ r₀ ∧ #e.2 = r₁) (hR : 0 < R)
    (hq : 0 < q) (hb : 0 < b) (hbm : b ≤ m) (hbV : b ≤ #V₁)
    (hdeg : ∀ (T₀ : Finset α) (T₁ : Finset β), T₀.Nonempty ∨ T₁.Nonempty →
      (#{e ∈ H | T₀ ⊆ e.1 ∧ T₁ ⊆ e.2} : ℝ) ≤
        R * b ^ (#T₀ + #T₁ - 1) / (m ^ #T₀ * #V₁ ^ #T₁) * #H *
          if T₀.Nonempty then m / q else 1) :
    ∃ f : Finset α × Finset β → Finset α × Finset β,
      ∀ (I : Finset α) (J : Finset β), J ⊆ V₁ → #I ≤ m →
        (∀ e ∈ H, ¬(Disjoint e.1 I ∧ e.2 ⊆ J)) →
        ∃ S : Finset α × Finset β, S.1 ⊆ V₀ \ I ∧ S.2 ⊆ J ∧ #S.1 ≤ r₀ * b ∧ #S.2 ≤ r₁ * b ∧
          (f S).1 ⊆ V₀ ∩ I ∧ J ⊆ (f S).2 ∧ (f S).2 ⊆ V₁ ∧
          (2⁻¹ ^ ((r₀ + r₁ + 1) * (r₀ + r₁)) / R * q ≤ #(f S).1 ∨
            (#(f S).2 : ℝ) ≤ (1 - 2⁻¹ ^ ((r₀ + r₁ + 1) * (r₀ + r₁)) / R) * #V₁) ∧
          (S.1.Nonempty → 2⁻¹ ^ ((r₀ + r₁ + 1) * (r₀ + r₁)) / R * q ≤ #(f S).1) := by
  obtain ⟨f, hf⟩ := exists_container_of_fingerprint hH hV hr hR hq hb hbm hbV hdeg
  refine ⟨f, fun I J hJ hI hind ↦ ?_⟩
  obtain hn | hn := eq_or_ne (r₀ + r₁) 0
  · obtain ⟨e, he⟩ := hH
    refine absurd ⟨?_, ?_⟩ (hind e he)
    · rw [card_eq_zero.1 (by grind : #e.1 = 0)]
      exact disjoint_empty_left _
    · rw [card_eq_zero.1 (by grind : #e.2 = 0)]
      exact empty_subset _
  obtain ⟨S, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := hf I J hJ hI hind
  have hg := mul_le_mul_of_nonneg_right (const_le_growConst hR hn) hq.le
  refine ⟨S, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈.imp hg.trans fun h ↦ h.trans ?_,
    fun hS ↦ hg.trans (h₉ hS)⟩
  gcongr
  exact const_le_shrinkConst hR hn

end AsymmetricContainers
