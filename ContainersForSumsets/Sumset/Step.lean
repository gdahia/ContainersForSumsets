/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import ContainersForSumsets.Hypergraph.Containers
import ContainersForSumsets.Sumset.CardBounded
import ContainersForSumsets.Sumset.Hypergraph

/-!
# One step of the container iteration for sumsets

Let `A ⊆ Y + Y` and `B ⊆ Y` be such that more than `ε ^ 2 * #B ^ 2` pairs of elements of `B`
have their sum outside `A`, and `#B > m / log #Y`. The asymmetric container lemma, applied to the
hypergraph with edges `({a + b}, {a, b})` for distinct `a, b ∈ B` with `a + b ∉ A`, gives a
family of at most `#Y ^ (7 * ⌈√(m / log #Y)⌉₊)` pairs `(B', A')` with `B' ⊆ B` and `A ⊆ A'`, in
which `A'` is larger than `A` by `2 ^ (-13) * ε ^ 2 * (m / log #Y)` or `B'` is smaller than `B`
by the factor `1 - 2 ^ (-8) * ε ^ 2`, such that every `J ⊆ B` and `I ⊇ A` with `J + J ⊆ I` and
`#I ≤ m` have `J ⊆ B'` and `A' ⊆ I` for one of the pairs.
-/

public section

open Finset Real
open scoped Pointwise

namespace SumsetContainers

private lemma half_le_log_natCast {n : ℕ} (hn : 2 ≤ n) : 1 / 2 ≤ log n := by
  refine le_trans ?_ (log_le_log two_pos (Nat.ofNat_le_cast.2 hn))
  linarith [one_sub_inv_le_log_of_pos (two_pos : (0 : ℝ) < 2)]

private lemma two_pow_le_div {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) :
    2 ^ 24 ≤ 2 ^ 20 / ε ^ 2 :=
  (le_div_iff₀ (by positivity)).2 (by nlinarith)

private lemma ceil_sqrt_bounds {q : ℝ} (hq : 16 ≤ q) :
    0 < ⌈√q⌉₊ ∧ (⌈√q⌉₊ : ℝ) ≤ q / 2 ∧ q ≤ (⌈√q⌉₊ : ℝ) ^ 2 := by
  have h := sq_sqrt (by linarith : 0 ≤ q)
  have h₄ : 4 ≤ √q := (le_sqrt' (by norm_num)).2 (by linarith)
  refine ⟨Nat.ceil_pos.2 (by linarith), ?_, h.symm.le.trans ?_⟩
  · nlinarith [Nat.ceil_lt_add_one (sqrt_nonneg q)]
  · exact pow_le_pow_left₀ (sqrt_nonneg q) (Nat.le_ceil _) 2

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {Y A B V : Finset G} {m : ℕ} {ε : ℝ}

/-- The hypergraph of sums has at least `ε ^ 2 / 4 * #B ^ 2` edges. -/
private lemma sq_card_le_mul_card_sumEdges (hε : 0 < ε) (hB : 2 ^ 20 / ε ^ 2 ≤ #B)
    (hmiss : ε ^ 2 * (#B : ℝ) ^ 2 < #{p ∈ B ×ˢ B | p.1 + p.2 ∉ A}) :
    (#B : ℝ) ^ 2 ≤ 4 / ε ^ 2 * #(sumEdges A B) := by
  have h : (#{p ∈ B ×ˢ B | p.1 + p.2 ∉ A} : ℝ) ≤ 2 * #(sumEdges A B) + #B :=
    mod_cast card_filter_product_le A B
  rw [div_le_iff₀ (by positivity)] at hB
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hB) (Nat.cast_nonneg #B)]

/-- The parameters `q = m / log #Y` and `b = ⌈√q⌉₊` satisfy the hypotheses of the asymmetric
container lemma for the hypergraph of sums. -/
private lemma parameters_bounds (hε : 0 < ε) (hε' : ε < 1 / 4) (hY : 2 ≤ #Y)
    (hm : 2 ^ 20 / ε ^ 2 * log #Y < m) (hBm : (m : ℝ) < #B * log #Y)
    (hmiss : ε ^ 2 * (#B : ℝ) ^ 2 < #{p ∈ B ×ˢ B | p.1 + p.2 ∉ A}) :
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

private lemma growConst_one_two :
    AsymmetricContainers.growConst 1 2 (4 / ε ^ 2) = 2⁻¹ ^ 13 * ε ^ 2 := by
  rw [AsymmetricContainers.growConst, div_div_eq_mul_div]
  ring

private lemma shrinkConst_one_two :
    AsymmetricContainers.shrinkConst 1 2 (4 / ε ^ 2) = 2⁻¹ ^ 8 * ε ^ 2 := by
  rw [AsymmetricContainers.shrinkConst, div_div_eq_mul_div]
  ring

/-- The asymmetric container lemma for the hypergraph of sums: fingerprints and containers of the
pairs `(I, J)` with `J ⊆ B`, `J + J ⊆ I` and `#I ≤ m`. -/
private lemma exists_fingerprint (hε : 0 < ε) (hε' : ε < 1 / 4) (hY : 2 ≤ #Y)
    (hm : 2 ^ 20 / ε ^ 2 * log #Y < m) (hB : B ⊆ Y) (hBm : (m : ℝ) < #B * log #Y)
    (hmiss : ε ^ 2 * (#B : ℝ) ^ 2 < #{p ∈ B ×ˢ B | p.1 + p.2 ∉ A}) :
    ∃ f : Finset G × Finset G → Finset G × Finset G,
      ∀ J ⊆ B, ∀ I : Finset G, J + J ⊆ I → #I ≤ m →
        ∃ S : Finset G × Finset G, S.1 ⊆ (Y + Y) \ A ∧ S.2 ⊆ B ∧
          #S.1 ≤ ⌈√(m / log #Y)⌉₊ ∧ #S.2 ≤ 2 * ⌈√(m / log #Y)⌉₊ ∧
          (f S).1 ⊆ (Y + Y) \ A ∧ (f S).1 ⊆ I ∧ J ⊆ (f S).2 ∧ (f S).2 ⊆ B ∧
          (2⁻¹ ^ 13 * ε ^ 2 * (m / log #Y) ≤ #(f S).1 ∨
            (#(f S).2 : ℝ) ≤ (1 - 2⁻¹ ^ 8 * ε ^ 2) * #B) := by
  obtain ⟨hq, hqB, hb, hbm, hbB, hqb, hE⟩ := parameters_bounds hε hε' hY hm hBm hmiss
  have hR : 0 < 4 / ε ^ 2 := by positivity
  obtain ⟨f, hf⟩ := AsymmetricContainers.exists_container_of_fingerprint (r₀ := 1)
    (V₀ := (Y + Y) \ A) (card_pos.1 (Nat.cast_pos.1
      (pos_of_mul_pos_right ((pow_pos (hq.trans_le hqB) 2).trans_le hE) hR.le)))
    (fun e ↦ subset_of_mem_sumEdges hB) (fun e ↦ card_of_mem_sumEdges) hR hq hb hbm hbB
    (card_filter_subset_le_weight hR hq hE hqB (hb.trans_le hbm) hb hqb)
  refine ⟨f, fun J hJ I hJI hI ↦ ?_⟩
  obtain ⟨S, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -⟩ := hf (I \ A) J hJ
    ((card_le_card sdiff_subset).trans hI) fun e ↦ not_disjoint_and_subset_of_mem_sumEdges hJI
  rw [growConst_one_two, shrinkConst_one_two] at h₈
  rw [subset_inter_iff] at h₅
  exact ⟨S, h₁.trans sdiff_subset, h₂.trans hJ, by simpa using h₃, h₄, h₅.1,
    h₅.2.trans sdiff_subset, h₆, h₇, h₈⟩

/-- The family of containers obtained from a map `f` from fingerprints to containers: the pairs
`((f S).2, A ∪ (f S).1)` over the fingerprints `S`. -/
private lemma exists_family_of_fingerprint {b : ℕ} {x δ : ℝ} (hAV : Disjoint A V)
    (f : Finset G × Finset G → Finset G × Finset G)
    (hf : ∀ J ⊆ B, ∀ I : Finset G, J + J ⊆ I → #I ≤ m →
      ∃ S : Finset G × Finset G, S.1 ⊆ V ∧ S.2 ⊆ B ∧ #S.1 ≤ b ∧ #S.2 ≤ 2 * b ∧
        (f S).1 ⊆ V ∧ (f S).1 ⊆ I ∧ J ⊆ (f S).2 ∧ (f S).2 ⊆ B ∧
        (x ≤ #(f S).1 ∨ (#(f S).2 : ℝ) ≤ δ * #B)) :
    ∃ 𝒞 : Finset (Finset G × Finset G), #𝒞 ≤ (#V + 1) ^ b * (#B + 1) ^ (2 * b) ∧
      (∀ p ∈ 𝒞, p.1 ⊆ B ∧ A ⊆ p.2 ∧ p.2 ⊆ A ∪ V ∧ (#A + x ≤ #p.2 ∨ (#p.1 : ℝ) ≤ δ * #B)) ∧
      ∀ J ⊆ B, ∀ I : Finset G, A ⊆ I → J + J ⊆ I → #I ≤ m → ∃ p ∈ 𝒞, p.2 ⊆ I ∧ J ⊆ p.1 := by
  refine ⟨{S ∈ {s ∈ V.powerset | #s ≤ b} ×ˢ {s ∈ B.powerset | #s ≤ 2 * b} | (f S).1 ⊆ V ∧
    (f S).2 ⊆ B ∧ (x ≤ #(f S).1 ∨ (#(f S).2 : ℝ) ≤ δ * #B)}.image
      fun S ↦ ((f S).2, A ∪ (f S).1), ?_, fun p hp ↦ ?_, fun J hJ I hAI hJI hI ↦ ?_⟩
  · exact card_image_le.trans ((card_filter_le _ _).trans
      (card_product_filter_card_le_powerset V B b (2 * b)))
  · obtain ⟨S, hS, rfl⟩ := mem_image.1 hp
    obtain ⟨-, hV, hB, h⟩ := mem_filter.1 hS
    refine ⟨hB, subset_union_left, union_subset_union_right hV, h.imp_left fun h ↦ ?_⟩
    rw [card_union_of_disjoint (hAV.mono_right hV), Nat.cast_add]
    linarith
  · obtain ⟨S, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := hf J hJ I hJI hI
    exact ⟨_, mem_image_of_mem _ (by simp [*]), union_subset hAI h₆, h₇⟩

private lemma card_family_le (hY : 2 ≤ #Y) (hB : B ⊆ Y) (b : ℕ) :
    (#((Y + Y) \ A) + 1) ^ b * (#B + 1) ^ (2 * b) ≤ (#Y ^ 7) ^ b := by
  have h₀ : #((Y + Y) \ A) ≤ #Y * #Y := (card_le_card sdiff_subset).trans card_add_le
  have h₁ := card_le_card hB
  rw [pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left ((Nat.mul_le_mul (by nlinarith : _ ≤ #Y ^ 3)
    (Nat.pow_le_pow_left (by nlinarith : _ ≤ #Y ^ 2) 2)).trans_eq (by ring)) b

/-- One step of the iteration: the children of the pair `(B, A)`. -/
theorem exists_children {Y A B : Finset G} {m : ℕ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4)
    (hY : 2 ≤ #Y) (hm : 2 ^ 20 / ε ^ 2 * log #Y < m) (hA : A ⊆ Y + Y) (hB : B ⊆ Y)
    (hBm : (m : ℝ) < #B * log #Y)
    (hmiss : ε ^ 2 * (#B : ℝ) ^ 2 < #{p ∈ B ×ˢ B | p.1 + p.2 ∉ A}) :
    ∃ 𝒞 : Finset (Finset G × Finset G),
      #𝒞 ≤ (#Y ^ 7) ^ ⌈√(m / log #Y)⌉₊ ∧
      (∀ p ∈ 𝒞, p.1 ⊆ B ∧ A ⊆ p.2 ∧ p.2 ⊆ Y + Y ∧
        (#A + 2⁻¹ ^ 13 * ε ^ 2 * (m / log #Y) ≤ #p.2 ∨
          (#p.1 : ℝ) ≤ (1 - 2⁻¹ ^ 8 * ε ^ 2) * #B)) ∧
      ∀ J ⊆ B, ∀ I : Finset G, A ⊆ I → J + J ⊆ I → #I ≤ m → ∃ p ∈ 𝒞, p.2 ⊆ I ∧ J ⊆ p.1 := by
  obtain ⟨f, hf⟩ := exists_fingerprint hε hε' hY hm hB hBm hmiss
  obtain ⟨𝒞, h𝒞, h₁, h₂⟩ := exists_family_of_fingerprint (A := A) disjoint_sdiff f hf
  refine ⟨𝒞, h𝒞.trans (card_family_le hY hB _), fun p hp ↦ ?_, h₂⟩
  obtain ⟨h₃, h₄, h₅, h₆⟩ := h₁ p hp
  exact ⟨h₃, h₄, h₅.trans (union_subset hA sdiff_subset), h₆⟩

end SumsetContainers
