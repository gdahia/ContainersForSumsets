/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ContainersForSumsets.Hypergraph.Containers
import ContainersForSumsets.Sumset.CardBounded
import ContainersForSumsets.Sumset.Hypergraph
import ContainersForSumsets.Sumset.Numerics
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity.Finset

/-!
# One step of the container iteration for sumsets

Let $A \subseteq Y + Y$ and $B \subseteq Y$ be such that more than $\varepsilon^2 |B|^2$ pairs of
elements of $B$ have their sum outside $A$, and $|B| > m / \log |Y|$. Write $q = m / \log |Y|$.
The asymmetric container lemma, applied to the hypergraph `sumEdges A B`, gives a family of at
most $|Y|^{7 \lceil \sqrt{q} \rceil}$ pairs $(B', A')$ with $B' \subseteq B$ and
$A \subseteq A'$. In each pair $A'$ is larger than $A$ by $2^{-13} \varepsilon^2 q$ or $B'$ is
smaller than $B$ by the factor $1 - 2^{-8} \varepsilon^2$. Every $J \subseteq B$ and
$I \supseteq A$ with $J + J \subseteq I$ and $|I| \le m$ have $J \subseteq B'$ and
$A' \subseteq I$ for one of the pairs.
-/

public section

open Finset Real
open scoped Pointwise

namespace SumsetContainers

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {Y A B V : Finset G} {m : ℕ} {ε : ℝ}

/-- The hypergraph of sums has at least $\varepsilon^2 |B|^2 / 4$ edges. -/
private lemma sq_card_le_mul_card_sumEdges (hε : 0 < ε) (hB : 2 ^ 20 / ε ^ 2 ≤ #B)
    (hmiss : ε ^ 2 * (#B : ℝ) ^ 2 < #((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A)) :
    (#B : ℝ) ^ 2 ≤ 4 / ε ^ 2 * #(sumEdges A B) := by
  have h : (#((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A) : ℝ) ≤ 2 * #(sumEdges A B) + #B :=
    mod_cast card_filter_product_le A B
  rw [div_le_iff₀ (by positivity)] at hB
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hB) (Nat.cast_nonneg #B)]

/-- The parameters $q = m / \log |Y|$ and $b = \lceil \sqrt{q} \rceil$ and the constant
$R = 4 / \varepsilon^2$ satisfy the hypotheses of the asymmetric container lemma for the
hypergraph of sums. -/
private lemma div_log_and_ceil_sqrt_bounds (hε : 0 < ε) (hε' : ε < 1 / 4) (hY : 2 ≤ #Y)
    (hm : 2 ^ 20 / ε ^ 2 * log #Y < m) (hBm : (m : ℝ) < #B * log #Y)
    (hmiss : ε ^ 2 * (#B : ℝ) ^ 2 < #((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A)) :
    0 < m / log #Y ∧ m / log #Y ≤ #B ∧ 0 < ⌈√(m / log #Y)⌉₊ ∧ ⌈√(m / log #Y)⌉₊ ≤ m ∧
      ⌈√(m / log #Y)⌉₊ ≤ #B ∧ m / log #Y ≤ (⌈√(m / log #Y)⌉₊ : ℝ) ^ 2 ∧
      (#B : ℝ) ^ 2 ≤ 4 / ε ^ 2 * #(sumEdges A B) := by
  have hL := half_le_log_natCast hY
  have hq₁ := (lt_div_iff₀ (by linarith)).2 hm
  have hq₂ := (div_lt_iff₀ (by linarith)).2 hBm
  have hq₃ := two_pow_le_div hε hε'
  have hq₄ : m / log #Y ≤ 2 * m :=
    (div_le_iff₀ (by linarith)).2 (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  obtain ⟨hb₀, hb₁, hb₂⟩ := ceil_sqrt_bounds (q := m / log #Y) (by linarith)
  exact ⟨by linarith, hq₂.le, hb₀, (Nat.cast_le (α := ℝ)).1 (by linarith),
    (Nat.cast_le (α := ℝ)).1 (by linarith), hb₂,
    sq_card_le_mul_card_sumEdges hε (by linarith) hmiss⟩

/-- The constant $\delta_0$ of the asymmetric container lemma for $r_0 = 1$, $r_1 = 2$ and
$R = 4 / \varepsilon^2$ is $2^{-13} \varepsilon^2$. -/
private lemma delta₀_one_two :
    AsymmetricContainers.delta₀ 1 2 (4 / ε ^ 2) = 2⁻¹ ^ 13 * ε ^ 2 := by
  rw [AsymmetricContainers.delta₀, div_div_eq_mul_div]
  ring

/-- The constant $\delta_1$ of the asymmetric container lemma for $r_0 = 1$, $r_1 = 2$ and
$R = 4 / \varepsilon^2$ is $2^{-8} \varepsilon^2$. -/
private lemma delta₁_one_two :
    AsymmetricContainers.delta₁ 1 2 (4 / ε ^ 2) = 2⁻¹ ^ 8 * ε ^ 2 := by
  rw [AsymmetricContainers.delta₁, div_div_eq_mul_div]
  ring

/-- The asymmetric container lemma for the hypergraph of sums: fingerprints and containers of the
pairs $(I, J)$ with $J \subseteq B$, $J + J \subseteq I$ and $|I| \le m$. -/
private lemma exists_fingerprint (hε : 0 < ε) (hε' : ε < 1 / 4) (hY : 2 ≤ #Y)
    (hm : 2 ^ 20 / ε ^ 2 * log #Y < m) (hB : B ⊆ Y) (hBm : (m : ℝ) < #B * log #Y)
    (hmiss : ε ^ 2 * (#B : ℝ) ^ 2 < #((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A)) :
    ∃ (f₀ f₁ : Finset G → Finset G → Finset G),
      ∀ J ⊆ B, ∀ I : Finset G, J + J ⊆ I → #I ≤ m →
        ∃ S₀ S₁, S₀ ⊆ (Y + Y) \ A ∧ S₁ ⊆ B ∧
          #S₀ ≤ ⌈√(m / log #Y)⌉₊ ∧ #S₁ ≤ 2 * ⌈√(m / log #Y)⌉₊ ∧
          f₀ S₀ S₁ ⊆ (Y + Y) \ A ∧ f₀ S₀ S₁ ⊆ I ∧ J ⊆ f₁ S₀ S₁ ∧ f₁ S₀ S₁ ⊆ B ∧
          (2⁻¹ ^ 13 * ε ^ 2 * (m / log #Y) ≤ #(f₀ S₀ S₁) ∨
            (#(f₁ S₀ S₁) : ℝ) ≤ (1 - 2⁻¹ ^ 8 * ε ^ 2) * #B) := by
  obtain ⟨hq, hqB, hb, hbm, hbB, hqb, hE⟩ :=
    div_log_and_ceil_sqrt_bounds hε hε' hY hm hBm hmiss
  have hR : 0 < 4 / ε ^ 2 := by positivity
  have hH : (0 : ℝ) < #(sumEdges A B) := by nlinarith
  obtain ⟨f₀, f₁, hf⟩ := AsymmetricContainers.exists_container_of_fingerprint (r₀ := 1)
    (V₀ := (Y + Y) \ A) (card_pos.1 (mod_cast hH)) (fun _ _ ↦ subset_of_mem_sumEdges hB)
    (fun _ _ ↦ card_of_mem_sumEdges) hR hq hb hbm hbB
    (card_filter_subset_le_weight hR hq hE hqB (hb.trans_le hbm) hb hqb)
  refine ⟨f₀, f₁, ?_⟩
  intro J hJ I hJI hI
  obtain ⟨S₀, S₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -⟩ := hf (I \ A) J hJ
    ((card_le_card sdiff_subset).trans hI) fun _ _ ↦ not_disjoint_and_subset_of_mem_sumEdges hJI
  obtain ⟨h₅, h₅'⟩ := subset_inter_iff.1 h₅
  rw [delta₀_one_two, delta₁_one_two] at h₈
  exact ⟨S₀, S₁, h₁.trans sdiff_subset, h₂.trans hJ, by simpa using h₃, h₄, h₅,
    h₅'.trans sdiff_subset, h₆, h₇, h₈⟩

/-- The family of containers obtained from maps $f_0$ and $f_1$ from fingerprints to containers:
the pairs $(f_1(S_0, S_1), A \cup f_0(S_0, S_1))$ over the fingerprints $(S_0, S_1)$. -/
private lemma exists_family_of_fingerprint {b : ℕ} {x δ : ℝ} (hAV : Disjoint A V)
    (f₀ f₁ : Finset G → Finset G → Finset G)
    (hf : ∀ J ⊆ B, ∀ I : Finset G, J + J ⊆ I → #I ≤ m →
      ∃ S₀ S₁, S₀ ⊆ V ∧ S₁ ⊆ B ∧ #S₀ ≤ b ∧ #S₁ ≤ 2 * b ∧
        f₀ S₀ S₁ ⊆ V ∧ f₀ S₀ S₁ ⊆ I ∧ J ⊆ f₁ S₀ S₁ ∧ f₁ S₀ S₁ ⊆ B ∧
        (x ≤ #(f₀ S₀ S₁) ∨ (#(f₁ S₀ S₁) : ℝ) ≤ δ * #B)) :
    ∃ 𝒞 : Finset (Finset G × Finset G), #𝒞 ≤ (#V + 1) ^ b * (#B + 1) ^ (2 * b) ∧
      (∀ B' A', (B', A') ∈ 𝒞 → B' ⊆ B ∧ A ⊆ A' ∧ A' ⊆ A ∪ V ∧
        (#A + x ≤ #A' ∨ (#B' : ℝ) ≤ δ * #B)) ∧
      ∀ J ⊆ B, ∀ I : Finset G, A ⊆ I → J + J ⊆ I → #I ≤ m →
        ∃ B' A', (B', A') ∈ 𝒞 ∧ A' ⊆ I ∧ J ⊆ B' := by
  refine ⟨(({s ∈ V.powerset | #s ≤ b} ×ˢ {s ∈ B.powerset | #s ≤ 2 * b}).filter
    fun (S₀, S₁) ↦ f₀ S₀ S₁ ⊆ V ∧ f₁ S₀ S₁ ⊆ B ∧
      (x ≤ #(f₀ S₀ S₁) ∨ (#(f₁ S₀ S₁) : ℝ) ≤ δ * #B)).image
      fun (S₀, S₁) ↦ (f₁ S₀ S₁, A ∪ f₀ S₀ S₁), ?_, ?_, ?_⟩
  · exact card_image_le.trans ((card_filter_le _ _).trans
      (card_product_filter_card_le_powerset V B b (2 * b)))
  · intro B' A' hp
    obtain ⟨⟨S₀, S₁⟩, hS, ⟨⟩⟩ := mem_image.1 hp
    obtain ⟨-, hV, hB, h⟩ := mem_filter.1 hS
    refine ⟨hB, subset_union_left, union_subset_union_right hV, ?_⟩
    rw [card_union_of_disjoint (hAV.mono_right hV), Nat.cast_add]
    exact h.imp_left fun h ↦ add_le_add_right h _
  · intro J hJ I hAI hJI hI
    obtain ⟨S₀, S₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := hf J hJ I hJI hI
    exact ⟨_, _, mem_image_of_mem _ (a := (S₀, S₁)) (by simp [*]), union_subset hAI h₆, h₇⟩

/-- The bound $(|(Y + Y) \setminus A| + 1)^b (|B| + 1)^{2b} \le |Y|^{7b}$ on the number of
fingerprints, for $B \subseteq Y$ and $|Y| \ge 2$. -/
private lemma add_one_pow_mul_add_one_pow_le (hY : 2 ≤ #Y) (hB : B ⊆ Y) (b : ℕ) :
    (#((Y + Y) \ A) + 1) ^ b * (#B + 1) ^ (2 * b) ≤ (#Y ^ 7) ^ b := by
  rw [pow_mul, ← mul_pow, (by ring : #Y ^ 7 = #Y ^ 3 * (#Y ^ 2) ^ 2)]
  gcongr
  · nlinarith [(card_le_card (sdiff_subset (s := Y + Y) (t := A))).trans card_add_le]
  · nlinarith [card_le_card hB]

/-- One step of the iteration: the children of the pair $(B, A)$. -/
lemma exists_children (hε : 0 < ε) (hε' : ε < 1 / 4) (hY : 2 ≤ #Y)
    (hm : 2 ^ 20 / ε ^ 2 * log #Y < m) (hA : A ⊆ Y + Y) (hB : B ⊆ Y)
    (hBm : (m : ℝ) < #B * log #Y)
    (hmiss : ε ^ 2 * (#B : ℝ) ^ 2 < #((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A)) :
    ∃ 𝒞 : Finset (Finset G × Finset G),
      #𝒞 ≤ (#Y ^ 7) ^ ⌈√(m / log #Y)⌉₊ ∧
      (∀ B' A', (B', A') ∈ 𝒞 → B' ⊆ B ∧ A ⊆ A' ∧ A' ⊆ Y + Y ∧
        (#A + 2⁻¹ ^ 13 * ε ^ 2 * (m / log #Y) ≤ #A' ∨
          (#B' : ℝ) ≤ (1 - 2⁻¹ ^ 8 * ε ^ 2) * #B)) ∧
      ∀ J ⊆ B, ∀ I : Finset G, A ⊆ I → J + J ⊆ I → #I ≤ m →
        ∃ B' A', (B', A') ∈ 𝒞 ∧ A' ⊆ I ∧ J ⊆ B' := by
  obtain ⟨f₀, f₁, hf⟩ := exists_fingerprint hε hε' hY hm hB hBm hmiss
  obtain ⟨𝒞, h𝒞, h₁, h₂⟩ := exists_family_of_fingerprint (A := A) disjoint_sdiff f₀ f₁ hf
  refine ⟨𝒞, h𝒞.trans (add_one_pow_mul_add_one_pow_le hY hB _), ?_, h₂⟩
  intro B' A' hp
  obtain ⟨h₃, h₄, h₅, h₆⟩ := h₁ B' A' hp
  exact ⟨h₃, h₄, h₅.trans (union_subset hA sdiff_subset), h₆⟩

end SumsetContainers
