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
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset

/-!
# The container lemma for hypergraphs with two uniform parts

The case of three parts of Theorem 2.1 of Campos, Coulson, Serra and Wötzel, *The typical
approximate structure of sets with bounded sumset*.

Let $H$ be a hypergraph on $V_0 \cup V_1 \cup V_2$ whose edges are triples $(e_0, a, c)$ with
$e_0 \subseteq V_0$, $|e_0| \le r_0$, $a \in V_1$ and $c \in V_2$. A triple $(I, J_1, J_2)$ is
independent if no edge $(e_0, a, c)$ has $e_0$ disjoint from $I$, $a \in J_1$ and $c \in J_2$.
Under a bound on the degrees of $H$ in which the vertices of $V_1$ and of $V_2$ are normalised by
$|V_1|$ and by $|V_2|$, there is a family of at most
$(|V_0| + 1)^{r_0 b} (2 |V_1| |V_2| + 1)^{2b}$ triples $(F, W_1, W_2)$ such that every
independent triple $(I, J_1, J_2)$ with $|I| \le m$ has $F \subseteq I$, $J_1 \subseteq W_1$ and
$J_2 \subseteq W_2$ for one of them, and in every triple $|F| \ge \delta q$, or
$|W_1| \le (1 - \delta) |V_1|$, or $|W_2| \le (1 - \delta) |V_2|$.

The proof applies the asymmetric container lemma to the blow-up of $H$, in which $V_1$ and $V_2$
are replaced by $|V_1| |V_2|$ copies each.
-/

public section

open Finset

namespace AsymmetricContainers

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  {V₀ T₀ : Finset α} {V₁ : Finset β} {V₂ : Finset γ} {H : Finset (Finset α × β × γ)}

/-- The degree condition of the blow-up, in terms of real numbers: $l$ and $r$ are the numbers of
copies of vertices of $V_1$ and of $V_2$. -/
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

/-- If `blowDown₁ V₁ V₂ W` and `blowDown₂ V₁ V₂ W` have at most
$(1 - \delta) \cdot 2 v_1 v_2$ copies in total, then one of them has shrunk by the factor
$1 - \delta$. -/
private lemma le_or_le_of_add_le {δ w₁ w₂ v₁ v₂ W : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (h : w₁ * v₂ + v₁ * w₂ ≤ W) (hW : W ≤ (1 - δ) * (v₁ * v₂ + v₁ * v₂)) :
    w₁ ≤ (1 - δ) * v₁ ∨ w₂ ≤ (1 - δ) * v₂ := by
  by_contra! ⟨h₁, h₂⟩
  nlinarith [mul_lt_mul_of_pos_right h₁ hv₂, mul_lt_mul_of_pos_left h₂ hv₁]

/-- The image of a set with at most one element has as many elements as the set. -/
private lemma card_image_of_card_le_one {ι κ : Type*} [DecidableEq κ] {s : Finset ι}
    (f : ι → κ) (h : #s ≤ 1) : #(s.image f) = #s :=
  card_image_of_injOn fun a ha b hb _ ↦ card_le_one.1 h a ha b hb

/-- The degree condition of the asymmetric container lemma for the blow-up of $H$, with $4R$ in
place of $R$. -/
private lemma card_filter_blowUp_le_weight {b m : ℕ} {R q : ℝ} (hH : H.Nonempty)
    (hV : ∀ e₀ a c, (e₀, a, c) ∈ H → e₀ ⊆ V₀ ∧ a ∈ V₁ ∧ c ∈ V₂) (hR : 0 < R) (hq : 0 < q)
    (hm : 0 < m)
    (hdeg : ∀ (T₀ : Finset α) (T₁ : Finset β) (T₂ : Finset γ),
      T₀.Nonempty ∨ T₁.Nonempty ∨ T₂.Nonempty →
      (#(H.filter fun (e₀, a, c) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ {a} ∧ T₂ ⊆ {c}) : ℝ) ≤
        R * b ^ (#T₀ + #T₁ + #T₂ - 1) / (m ^ #T₀ * #V₁ ^ #T₁ * #V₂ ^ #T₂) * #H *
          if T₀.Nonempty then m / q else 1)
    (T₀ : Finset α) (T : Finset (β × γ ⊕ β × γ)) (hT : T₀.Nonempty ∨ T.Nonempty) :
    (#((blowUp V₁ V₂ H).filter fun (e₀, e₁) ↦ T₀ ⊆ e₀ ∧ T ⊆ e₁) : ℝ) ≤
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
  refine (Nat.cast_le.2 (card_filter_blowUp_le T₀ T)).trans ?_
  rw [card_image_of_card_le_one _ hl, card_image_of_card_le_one _ hr, card_blowUp, card_disjSum,
    card_product, ← card_toLeft_add_card_toRight (u := T), ← add_assoc]
  push_cast
  exact mul_pow_mul_pow_le_weight hl hr (Nat.cast_pos.2 (card_pos.2 ⟨_, ha⟩))
    (Nat.cast_pos.2 (card_pos.2 ⟨_, hc⟩)) hR.le (by positivity) (by positivity) (by positivity)
    (by positivity) hd

/-- The asymmetric container lemma for the blow-up of $H$: fingerprints and containers of the
independent triples $(I, J_1, J_2)$ with $|I| \le m$. -/
private lemma exists_fingerprint_blowUp {r₀ b m : ℕ} {R q : ℝ} (hH : H.Nonempty)
    (hV : ∀ e₀ a c, (e₀, a, c) ∈ H → e₀ ⊆ V₀ ∧ a ∈ V₁ ∧ c ∈ V₂)
    (hr : ∀ e₀ a c, (e₀, a, c) ∈ H → #e₀ ≤ r₀) (hR : 0 < R) (hq : 0 < q) (hb : 0 < b)
    (hbm : b ≤ m) (hbV : b ≤ #V₁ * #V₂)
    (hdeg : ∀ (T₀ : Finset α) (T₁ : Finset β) (T₂ : Finset γ),
      T₀.Nonempty ∨ T₁.Nonempty ∨ T₂.Nonempty →
      (#(H.filter fun (e₀, a, c) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ {a} ∧ T₂ ⊆ {c}) : ℝ) ≤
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
            (#(f₁ S₀ S₁) : ℝ) ≤ (1 - 2⁻¹ ^ ((r₀ + 3) * (r₀ + 2)) / (4 * R)) *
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
/-- The family of containers obtained from maps $f_0$ and $f_1$ from fingerprints in the blow-up
to containers in the blow-up: the triples
`(f₀ S₀ S₁, blowDown₁ V₁ V₂ (f₁ S₀ S₁), blowDown₂ V₁ V₂ (f₁ S₀ S₁))` over the fingerprints
$(S_0, S_1)$. -/
private lemma exists_family_of_fingerprint_blowUp {k l m : ℕ} {x δ : ℝ} (hV₁ : V₁.Nonempty)
    (hV₂ : V₂.Nonempty) (f₀ : Finset α → Finset (β × γ ⊕ β × γ) → Finset α)
    (f₁ : Finset α → Finset (β × γ ⊕ β × γ) → Finset (β × γ ⊕ β × γ))
    (hf : ∀ (I : Finset α) (J₁ : Finset β) (J₂ : Finset γ), J₁ ⊆ V₁ → J₂ ⊆ V₂ → #I ≤ m →
      (∀ e₀ a c, (e₀, a, c) ∈ H → ¬(Disjoint e₀ I ∧ a ∈ J₁ ∧ c ∈ J₂)) →
      ∃ S₀ S₁, S₀ ⊆ V₀ ∧ S₁ ⊆ (V₁ ×ˢ V₂).disjSum (V₁ ×ˢ V₂) ∧ #S₀ ≤ k ∧ #S₁ ≤ l ∧
        f₀ S₀ S₁ ⊆ V₀ ∧ f₀ S₀ S₁ ⊆ I ∧ (J₁ ×ˢ V₂).disjSum (V₁ ×ˢ J₂) ⊆ f₁ S₀ S₁ ∧
        (x ≤ #(f₀ S₀ S₁) ∨
          (#(f₁ S₀ S₁) : ℝ) ≤ (1 - δ) * #((V₁ ×ˢ V₂).disjSum (V₁ ×ˢ V₂)))) :
    ∃ 𝒞 : Finset (Finset α × Finset β × Finset γ),
      #𝒞 ≤ (#V₀ + 1) ^ k * (2 * (#V₁ * #V₂) + 1) ^ l ∧
      (∀ F W₁ W₂, (F, W₁, W₂) ∈ 𝒞 → F ⊆ V₀ ∧ W₁ ⊆ V₁ ∧ W₂ ⊆ V₂ ∧
        (x ≤ #F ∨ (#W₁ : ℝ) ≤ (1 - δ) * #V₁ ∨ (#W₂ : ℝ) ≤ (1 - δ) * #V₂)) ∧
      ∀ (I : Finset α) (J₁ : Finset β) (J₂ : Finset γ), J₁ ⊆ V₁ → J₂ ⊆ V₂ → #I ≤ m →
        (∀ e₀ a c, (e₀, a, c) ∈ H → ¬(Disjoint e₀ I ∧ a ∈ J₁ ∧ c ∈ J₂)) →
        ∃ F W₁ W₂, (F, W₁, W₂) ∈ 𝒞 ∧ F ⊆ I ∧ J₁ ⊆ W₁ ∧ J₂ ⊆ W₂ := by
  classical
  refine ⟨(({s ∈ V₀.powerset | #s ≤ k} ×ˢ
    {s ∈ ((V₁ ×ˢ V₂).disjSum (V₁ ×ˢ V₂)).powerset | #s ≤ l}).filter fun (S₀, S₁) ↦
      f₀ S₀ S₁ ⊆ V₀ ∧ (x ≤ #(f₀ S₀ S₁) ∨
        (#(f₁ S₀ S₁) : ℝ) ≤ (1 - δ) * #((V₁ ×ˢ V₂).disjSum (V₁ ×ˢ V₂)))).image
        fun (S₀, S₁) ↦ (f₀ S₀ S₁, blowDown₁ V₁ V₂ (f₁ S₀ S₁), blowDown₂ V₁ V₂ (f₁ S₀ S₁)),
    ?_, ?_, ?_⟩
  · refine card_image_le.trans ((card_filter_le _ _).trans
      ((SumsetContainers.card_product_filter_card_le_powerset _ _ k l).trans_eq ?_))
    rw [card_disjSum, card_product, two_mul]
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

/-- The container lemma for hypergraphs with two uniform parts, the case of three parts of
Theorem 2.1 of Campos, Coulson, Serra and Wötzel, with
$\delta = 2^{-(r_0 + 3)(r_0 + 2)} / (4R)$, for edges given as triples $(e_0, a, c)$. -/
lemma exists_containers_of_two_parts {r₀ b m : ℕ} {R q : ℝ} {V₀ : Finset α} {V₁ : Finset β}
    {V₂ : Finset γ} {H : Finset (Finset α × β × γ)} (hH : H.Nonempty)
    (hV : ∀ e₀ a c, (e₀, a, c) ∈ H → e₀ ⊆ V₀ ∧ a ∈ V₁ ∧ c ∈ V₂)
    (hr : ∀ e₀ a c, (e₀, a, c) ∈ H → #e₀ ≤ r₀) (hR : 0 < R) (hq : 0 < q) (hb : 0 < b)
    (hbm : b ≤ m) (hbV : b ≤ #V₁ * #V₂)
    (hdeg : ∀ (T₀ : Finset α) (T₁ : Finset β) (T₂ : Finset γ),
      T₀.Nonempty ∨ T₁.Nonempty ∨ T₂.Nonempty →
      (#(H.filter fun (e₀, a, c) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ {a} ∧ T₂ ⊆ {c}) : ℝ) ≤
        R * b ^ (#T₀ + #T₁ + #T₂ - 1) / (m ^ #T₀ * #V₁ ^ #T₁ * #V₂ ^ #T₂) * #H *
          if T₀.Nonempty then m / q else 1) :
    ∃ 𝒞 : Finset (Finset α × Finset β × Finset γ),
      #𝒞 ≤ (#V₀ + 1) ^ (r₀ * b) * (2 * (#V₁ * #V₂) + 1) ^ (2 * b) ∧
      (∀ F W₁ W₂, (F, W₁, W₂) ∈ 𝒞 → F ⊆ V₀ ∧ W₁ ⊆ V₁ ∧ W₂ ⊆ V₂ ∧
        (2⁻¹ ^ ((r₀ + 3) * (r₀ + 2)) / (4 * R) * q ≤ #F ∨
          (#W₁ : ℝ) ≤ (1 - 2⁻¹ ^ ((r₀ + 3) * (r₀ + 2)) / (4 * R)) * #V₁ ∨
          (#W₂ : ℝ) ≤ (1 - 2⁻¹ ^ ((r₀ + 3) * (r₀ + 2)) / (4 * R)) * #V₂)) ∧
      ∀ (I : Finset α) (J₁ : Finset β) (J₂ : Finset γ), J₁ ⊆ V₁ → J₂ ⊆ V₂ → #I ≤ m →
        (∀ e₀ a c, (e₀, a, c) ∈ H → ¬(Disjoint e₀ I ∧ a ∈ J₁ ∧ c ∈ J₂)) →
        ∃ F W₁ W₂, (F, W₁, W₂) ∈ 𝒞 ∧ F ⊆ I ∧ J₁ ⊆ W₁ ∧ J₂ ⊆ W₂ := by
  obtain ⟨f₀, f₁, hf⟩ := exists_fingerprint_blowUp hH hV hr hR hq hb hbm hbV hdeg
  obtain ⟨⟨e₀, a, c⟩, he⟩ := hH
  obtain ⟨-, ha, hc⟩ := hV e₀ a c he
  exact exists_family_of_fingerprint_blowUp ⟨_, ha⟩ ⟨_, hc⟩ f₀ f₁ hf

end AsymmetricContainers
