/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
import ContainersForSumsets.Hypergraph.BlowUp
import ContainersForSumsets.Hypergraph.Containers
import ContainersForSumsets.Sumset.CardBounded
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# The container lemma for hypergraphs with two uniform parts

The case of three parts of Theorem 2.1 of Campos, Coulson, Serra and Wötzel, *The typical
approximate structure of sets with bounded sumset*.

Let `H` be a hypergraph on `V₀ ∪ V₁ ∪ V₂` whose edges are triples `(e₀, a, c)` with `e₀ ⊆ V₀`,
`#e₀ ≤ r₀`, `a ∈ V₁` and `c ∈ V₂`. A triple `(I, J₁, J₂)` is independent if no edge `(e₀, a, c)` has
`e₀` disjoint from `I`, `a ∈ J₁` and `c ∈ J₂`. Under a bound on the degrees of `H` in which the
vertices of `V₁` and of `V₂` are normalized by `#V₁` and by `#V₂`, there is a family of at most
`(#V₀ + 1) ^ (r₀ * b) * (2 * (#V₁ * #V₂) + 1) ^ (2 * b)` triples `(F, W₁, W₂)` such that every
independent triple `(I, J₁, J₂)` with `#I ≤ m` has `F ⊆ I`, `J₁ ⊆ W₁` and `J₂ ⊆ W₂` for one of them,
and in every triple `δ * q ≤ #F`, or `#W₁ ≤ (1 - δ) * #V₁`, or `#W₂ ≤ (1 - δ) * #V₂`.

The proof applies the asymmetric container lemma to the blow-up of `H`, in which `V₁` and `V₂` are
replaced by `#V₁ * #V₂` copies each.
-/

public section

open Finset

namespace AsymmetricContainers

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  {V₀ T₀ : Finset α} {V₁ : Finset β} {V₂ : Finset γ} {H : Finset (Finset α × β × γ)}

/-- The degree condition of the blow-up, in terms of real numbers: `l` and `r` are the numbers of
copies of vertices of `V₁` and of `V₂`. -/
private lemma mul_pow_mul_pow_le_weight {d R B M v₁ v₂ h w : ℝ} {l r : ℕ} (hl : l ≤ 1)
    (hr : r ≤ 1) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hR : 0 ≤ R) (hB : 0 ≤ B) (hM : 0 < M)
    (hh : 0 ≤ h) (hw : 0 ≤ w) (hd : d ≤ R * B / (M * v₁ ^ l * v₂ ^ r) * h * w) :
    d * (v₁ ^ (1 - r) * v₂ ^ (1 - l)) ≤
      4 * R * B / (M * (v₁ * v₂ + v₁ * v₂) ^ (l + r)) * (h * (v₁ * v₂)) * w := by
  have hK : 0 ≤ R * B * h * w * (v₁ * v₂) := by positivity
  obtain rfl | rfl : l = 0 ∨ l = 1 := by grind
  all_goals obtain rfl | rfl : r = 0 ∨ r = 1 := by grind
  all_goals
    simp only [pow_zero, pow_one, mul_one, zero_add, add_zero, Nat.sub_zero, Nat.sub_self,
      Nat.reduceAdd] at hd ⊢
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hd ⊢
    linarith [mul_le_mul_of_nonneg_right hd (mul_pos hv₁ hv₂).le]

/-- If `blowDown₁ V₁ V₂ W` and `blowDown₂ V₁ V₂ W` have at most `(1 - δ) * (2 * v₁ * v₂)` copies in
total, then one of them has shrunk by the factor `1 - δ`. -/
private lemma le_or_le_of_add_le {δ w₁ w₂ v₁ v₂ W : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (h : w₁ * v₂ + v₁ * w₂ ≤ W) (hW : W ≤ (1 - δ) * (v₁ * v₂ + v₁ * v₂)) :
    w₁ ≤ (1 - δ) * v₁ ∨ w₂ ≤ (1 - δ) * v₂ := by
  by_contra! ⟨h₁, h₂⟩
  nlinarith [mul_lt_mul_of_pos_right h₁ hv₂, mul_lt_mul_of_pos_left h₂ hv₁]

/-- The image of a set with at most one element has as many elements as the set. -/
private lemma card_image_of_card_le_one {ι κ : Type*} [DecidableEq κ] {s : Finset ι}
    (f : ι → κ) (h : #s ≤ 1) : #(s.image f) = #s :=
  card_image_of_injOn fun a ha b hb _ ↦ card_le_one.1 h a ha b hb

/-- The degree condition of the asymmetric container lemma for the blow-up of `H`, with `4 * R` in
place of `R`. -/
private lemma card_filter_blowUp_le_weight {b m : ℕ} {R q : ℝ} (hH : H.Nonempty)
    (hV : ∀ e₀ a c, (e₀, a, c) ∈ H → e₀ ⊆ V₀ ∧ a ∈ V₁ ∧ c ∈ V₂) (hR : 0 < R) (hq : 0 < q)
    (hm : 0 < m)
    (hdeg : ∀ (T₀ : Finset α) (T₁ : Finset β) (T₂ : Finset γ),
      T₀.Nonempty ∨ T₁.Nonempty ∨ T₂.Nonempty →
      #(H.filter fun (e₀, a, c) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ {a} ∧ T₂ ⊆ {c}) ≤
        R * b ^ (#T₀ + #T₁ + #T₂ - 1) / (m ^ #T₀ * #V₁ ^ #T₁ * #V₂ ^ #T₂) * #H *
          if T₀.Nonempty then m / q else 1)
    (T₀ : Finset α) (T : Finset (β × γ ⊕ β × γ)) (hT : T₀.Nonempty ∨ T.Nonempty) :
    #((blowUp V₁ V₂ H).filter fun (e₀, e₁) ↦ T₀ ⊆ e₀ ∧ T ⊆ e₁) ≤
      4 * R * b ^ (#T₀ + #T - 1) / (m ^ #T₀ * #((V₁ ×ˢ V₂).disjSum (V₁ ×ˢ V₂)) ^ #T) *
        #(blowUp V₁ V₂ H) * if T₀.Nonempty then m / q else 1 := by
  by_cases h : 2 ≤ #T.toLeft ∨ 2 ≤ #T.toRight
  · rw [filter_blowUp_eq_empty T₀ h, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨⟨e₀, a, c⟩, he⟩ := hH
  obtain ⟨-, ha, hc⟩ := hV e₀ a c he
  have hl : #T.toLeft ≤ 1 := by grind
  have hr : #T.toRight ≤ 1 := by grind
  have hne : T₀.Nonempty ∨ (T.toLeft.image fun (a', _) ↦ a').Nonempty ∨
      (T.toRight.image fun (_, c') ↦ c').Nonempty := by
    simp only [← card_pos, card_image_of_card_le_one _ hl, card_image_of_card_le_one _ hr] at hT ⊢
    grind [card_toLeft_add_card_toRight]
  have hd := hdeg T₀ _ _ hne
  rw [card_image_of_card_le_one _ hl, card_image_of_card_le_one _ hr] at hd
  grw [card_filter_blowUp_le T₀ T]
  rw [card_image_of_card_le_one _ hl, card_image_of_card_le_one _ hr, card_blowUp, card_disjSum,
    card_product, ← card_toLeft_add_card_toRight (u := T), ← add_assoc]
  push_cast
  exact mul_pow_mul_pow_le_weight hl hr (Nat.cast_pos.2 (card_pos.2 ⟨_, ha⟩))
    (Nat.cast_pos.2 (card_pos.2 ⟨_, hc⟩)) hR.le (by positivity) (by positivity) (by positivity)
    (by positivity) hd

/-- The asymmetric container lemma for the blow-up of `H`: fingerprints and containers of the
independent triples `(I, J₁, J₂)` with `#I ≤ m`. -/
private lemma exists_fingerprint_blowUp {r₀ b m : ℕ} {R q : ℝ} (hH : H.Nonempty)
    (hV : ∀ e₀ a c, (e₀, a, c) ∈ H → e₀ ⊆ V₀ ∧ a ∈ V₁ ∧ c ∈ V₂)
    (hr : ∀ e₀ a c, (e₀, a, c) ∈ H → #e₀ ≤ r₀) (hR : 0 < R) (hq : 0 < q) (hb : 0 < b)
    (hbm : b ≤ m) (hbV : b ≤ #V₁ * #V₂)
    (hdeg : ∀ (T₀ : Finset α) (T₁ : Finset β) (T₂ : Finset γ),
      T₀.Nonempty ∨ T₁.Nonempty ∨ T₂.Nonempty →
      #(H.filter fun (e₀, a, c) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ {a} ∧ T₂ ⊆ {c}) ≤
        R * b ^ (#T₀ + #T₁ + #T₂ - 1) / (m ^ #T₀ * #V₁ ^ #T₁ * #V₂ ^ #T₂) * #H *
          if T₀.Nonempty then m / q else 1) :
    ∃ (f₀ : Finset α → Finset (β × γ ⊕ β × γ) → Finset α)
      (f₁ : Finset α → Finset (β × γ ⊕ β × γ) → Finset (β × γ ⊕ β × γ)),
      ∀ (I : Finset α) (J₁ : Finset β) (J₂ : Finset γ), J₁ ⊆ V₁ → J₂ ⊆ V₂ → #I ≤ m →
        (∀ e₀ a c, (e₀, a, c) ∈ H → ¬(Disjoint e₀ I ∧ a ∈ J₁ ∧ c ∈ J₂)) →
        ∃ S₀ S₁, S₀ ⊆ V₀ ∧ S₁ ⊆ (V₁ ×ˢ V₂).disjSum (V₁ ×ˢ V₂) ∧ #S₀ ≤ r₀ * b ∧
          #S₁ ≤ 2 * b ∧ f₀ S₀ S₁ ⊆ V₀ ∧ f₀ S₀ S₁ ⊆ I ∧
          (J₁ ×ˢ V₂).disjSum (V₁ ×ˢ J₂) ⊆ f₁ S₀ S₁ ∧
          (2⁻¹ ^ ((r₀ + 3) * (r₀ + 2)) / (4 * R) * q ≤ #(f₀ S₀ S₁) ∨
            #(f₁ S₀ S₁) ≤ (1 - 2⁻¹ ^ ((r₀ + 3) * (r₀ + 2)) / (4 * R)) *
              #((V₁ ×ˢ V₂).disjSum (V₁ ×ˢ V₂))) := by
  obtain ⟨⟨e₀, a, c⟩, he⟩ := hH
  obtain ⟨-, ha, hc⟩ := hV e₀ a c he
  obtain ⟨f₀, f₁, hf⟩ := exists_container_of_fingerprint' (r₀ := r₀) (V₀ := V₀)
    ⟨_, mem_blowUp.2 ⟨a, c, he, _, ha, _, hc, rfl⟩⟩
    (fun _ _ ↦ subset_of_mem_blowUp hV) (fun _ _ ↦ card_of_mem_blowUp hr)
    (by positivity : 0 < 4 * R) hq hb hbm (by grind [card_disjSum, card_product])
    (card_filter_blowUp_le_weight ⟨_, he⟩ hV hR hq (hb.trans_le hbm) hdeg)
  refine ⟨f₀, f₁, ?_⟩
  intro I J₁ J₂ hJ₁ hJ₂ hI hind
  have hJ := disjSum_mono (product_subset_product_left (t := V₂) hJ₁)
    (product_subset_product_right (s := V₁) hJ₂)
  obtain ⟨S₀, S₁, h₁, h₂, h₃, h₄, h₅, h₆, -, h₈, -⟩ := hf I _ hJ hI
    fun _ _ ↦ not_disjoint_and_subset_of_mem_blowUp hind
  obtain ⟨h₅, h₅'⟩ := subset_inter_iff.1 h₅
  exact ⟨S₀, S₁, h₁.trans sdiff_subset, h₂.trans hJ, h₃, h₄, h₅, h₅', h₆, h₈⟩

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
/-- The family of containers obtained from maps `f₀` and `f₁` from fingerprints in the blow-up to
containers in the blow-up: the triples
`(f₀ S₀ S₁, blowDown₁ V₁ V₂ (f₁ S₀ S₁), blowDown₂ V₁ V₂ (f₁ S₀ S₁))` over the fingerprints
`(S₀, S₁)`. -/
private lemma exists_family_of_fingerprint_blowUp {k l m : ℕ} {x δ : ℝ} (hV₁ : V₁.Nonempty)
    (hV₂ : V₂.Nonempty) (f₀ : Finset α → Finset (β × γ ⊕ β × γ) → Finset α)
    (f₁ : Finset α → Finset (β × γ ⊕ β × γ) → Finset (β × γ ⊕ β × γ))
    (hf : ∀ (I : Finset α) (J₁ : Finset β) (J₂ : Finset γ), J₁ ⊆ V₁ → J₂ ⊆ V₂ → #I ≤ m →
      (∀ e₀ a c, (e₀, a, c) ∈ H → ¬(Disjoint e₀ I ∧ a ∈ J₁ ∧ c ∈ J₂)) →
      ∃ S₀ S₁, S₀ ⊆ V₀ ∧ S₁ ⊆ (V₁ ×ˢ V₂).disjSum (V₁ ×ˢ V₂) ∧ #S₀ ≤ k ∧ #S₁ ≤ l ∧
        f₀ S₀ S₁ ⊆ V₀ ∧ f₀ S₀ S₁ ⊆ I ∧ (J₁ ×ˢ V₂).disjSum (V₁ ×ˢ J₂) ⊆ f₁ S₀ S₁ ∧
        (x ≤ #(f₀ S₀ S₁) ∨ #(f₁ S₀ S₁) ≤ (1 - δ) * #((V₁ ×ˢ V₂).disjSum (V₁ ×ˢ V₂)))) :
    ∃ 𝒞 : Finset (Finset α × Finset β × Finset γ),
      #𝒞 ≤ (#V₀ + 1) ^ k * (2 * (#V₁ * #V₂) + 1) ^ l ∧
      (∀ F W₁ W₂, (F, W₁, W₂) ∈ 𝒞 → F ⊆ V₀ ∧ W₁ ⊆ V₁ ∧ W₂ ⊆ V₂ ∧
        (x ≤ #F ∨ #W₁ ≤ (1 - δ) * #V₁ ∨ #W₂ ≤ (1 - δ) * #V₂)) ∧
      ∀ (I : Finset α) (J₁ : Finset β) (J₂ : Finset γ), J₁ ⊆ V₁ → J₂ ⊆ V₂ → #I ≤ m →
        (∀ e₀ a c, (e₀, a, c) ∈ H → ¬(Disjoint e₀ I ∧ a ∈ J₁ ∧ c ∈ J₂)) →
        ∃ F W₁ W₂, (F, W₁, W₂) ∈ 𝒞 ∧ F ⊆ I ∧ J₁ ⊆ W₁ ∧ J₂ ⊆ W₂ := by
  classical
  refine ⟨(({s ∈ V₀.powerset | #s ≤ k} ×ˢ
    {s ∈ ((V₁ ×ˢ V₂).disjSum (V₁ ×ˢ V₂)).powerset | #s ≤ l}).filter fun (S₀, S₁) ↦
      f₀ S₀ S₁ ⊆ V₀ ∧ (x ≤ #(f₀ S₀ S₁) ∨
        #(f₁ S₀ S₁) ≤ (1 - δ) * #((V₁ ×ˢ V₂).disjSum (V₁ ×ˢ V₂)))).image
        fun (S₀, S₁) ↦ (f₀ S₀ S₁, blowDown₁ V₁ V₂ (f₁ S₀ S₁), blowDown₂ V₁ V₂ (f₁ S₀ S₁)),
    ?_, ?_, ?_⟩
  · grw [card_image_le, card_filter_le,
      SumsetContainers.card_product_filter_card_le_powerset _ _ k l, card_disjSum, card_product,
      two_mul]
  · intro F W₁ W₂ hC
    obtain ⟨⟨S₀, S₁⟩, hS, ⟨⟩⟩ := mem_image.1 hC
    obtain ⟨-, h₀, h⟩ := mem_filter.1 hS
    rw [card_disjSum, card_product, Nat.cast_add, Nat.cast_mul] at h
    exact ⟨h₀, blowDown₁_subset, blowDown₂_subset, h.imp_right fun h ↦
      le_or_le_of_add_le (Nat.cast_pos.2 hV₁.card_pos) (Nat.cast_pos.2 hV₂.card_pos)
        (mod_cast card_blowDown_le V₁ V₂ (f₁ S₀ S₁)) h⟩
  · intro I J₁ J₂ hJ₁ hJ₂ hI hind
    obtain ⟨S₀, S₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hf I J₁ J₂ hJ₁ hJ₂ hI hind
    refine ⟨_, _, _, mem_image_of_mem _ (a := (S₀, S₁)) ?_, h₆, subset_blowDown hJ₁ hJ₂ h₇⟩
    simpa [h₁, h₂, h₃, h₄, h₅] using h₈

/-- The container lemma for hypergraphs with two uniform parts, the case of three parts of Theorem
2.1 of Campos, Coulson, Serra and Wötzel, with `δ = 2⁻¹ ^ ((r₀ + 3) * (r₀ + 2)) / (4 * R)`, for
edges given as triples `(e₀, a, c)`. -/
lemma exists_containers_of_two_parts {r₀ b m : ℕ} {R q : ℝ} {V₀ : Finset α} {V₁ : Finset β}
    {V₂ : Finset γ} {H : Finset (Finset α × β × γ)} (hH : H.Nonempty)
    (hV : ∀ e₀ a c, (e₀, a, c) ∈ H → e₀ ⊆ V₀ ∧ a ∈ V₁ ∧ c ∈ V₂)
    (hr : ∀ e₀ a c, (e₀, a, c) ∈ H → #e₀ ≤ r₀) (hR : 0 < R) (hq : 0 < q) (hb : 0 < b)
    (hbm : b ≤ m) (hbV : b ≤ #V₁ * #V₂)
    (hdeg : ∀ (T₀ : Finset α) (T₁ : Finset β) (T₂ : Finset γ),
      T₀.Nonempty ∨ T₁.Nonempty ∨ T₂.Nonempty →
      #(H.filter fun (e₀, a, c) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ {a} ∧ T₂ ⊆ {c}) ≤
        R * b ^ (#T₀ + #T₁ + #T₂ - 1) / (m ^ #T₀ * #V₁ ^ #T₁ * #V₂ ^ #T₂) * #H *
          if T₀.Nonempty then m / q else 1) :
    ∃ 𝒞 : Finset (Finset α × Finset β × Finset γ),
      #𝒞 ≤ (#V₀ + 1) ^ (r₀ * b) * (2 * (#V₁ * #V₂) + 1) ^ (2 * b) ∧
      (∀ F W₁ W₂, (F, W₁, W₂) ∈ 𝒞 → F ⊆ V₀ ∧ W₁ ⊆ V₁ ∧ W₂ ⊆ V₂ ∧
        (2⁻¹ ^ ((r₀ + 3) * (r₀ + 2)) / (4 * R) * q ≤ #F ∨
          #W₁ ≤ (1 - 2⁻¹ ^ ((r₀ + 3) * (r₀ + 2)) / (4 * R)) * #V₁ ∨
          #W₂ ≤ (1 - 2⁻¹ ^ ((r₀ + 3) * (r₀ + 2)) / (4 * R)) * #V₂)) ∧
      ∀ (I : Finset α) (J₁ : Finset β) (J₂ : Finset γ), J₁ ⊆ V₁ → J₂ ⊆ V₂ → #I ≤ m →
        (∀ e₀ a c, (e₀, a, c) ∈ H → ¬(Disjoint e₀ I ∧ a ∈ J₁ ∧ c ∈ J₂)) →
        ∃ F W₁ W₂, (F, W₁, W₂) ∈ 𝒞 ∧ F ⊆ I ∧ J₁ ⊆ W₁ ∧ J₂ ⊆ W₂ := by
  obtain ⟨f₀, f₁, hf⟩ := exists_fingerprint_blowUp hH hV hr hR hq hb hbm hbV hdeg
  obtain ⟨⟨e₀, a, c⟩, he⟩ := hH
  obtain ⟨-, ha, hc⟩ := hV e₀ a c he
  exact exists_family_of_fingerprint_blowUp ⟨_, ha⟩ ⟨_, hc⟩ f₀ f₁ hf

end AsymmetricContainers
