/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ContainersForSumsets.PopularSums.MissingSums
import ContainersForSumsets.Sumset.Containers
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity.Finset

/-!
# Covering the sets with small sumset by containers

The first step of the proof of Theorem 4.1 of Campos, *On the number of sets with a given
doubling constant*. Let $Y$ be a finite subset of an abelian group with $2 \le \log |Y|$, let $T$
be a real number and $0 < \varepsilon < 1/4$ with $2 \le \varepsilon T$, and let $\beta$ bound the
size of every finite subgroup with at most $(1 + 4 \varepsilon) T$ elements. The number of sets
$J \subseteq Y$ with $|J| = s$ and $|J + J| \le T$ is at most
$$\exp\big(2^{16} \varepsilon^{-2} \sqrt{\lfloor T \rfloor} (\log |Y|)^{3/2}\big)
\binom{\lfloor (1/2 + \varepsilon)(T + \beta) \rfloor}{s}.$$

Every such $J$ lies in the first component of a pair of the container theorem with
$m = \lfloor T \rfloor$, and the supersaturation result for sums outside a set shows that this
component has at most $(1/2 + \varepsilon)(T + \beta)$ elements.
-/

public section

open Finset Real
open scoped Pointwise

namespace GivenDoubling

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- If every $J \subseteq Y$ with $|J + J| \le m$ lies in the first component of a pair in `𝒜`,
and these components have at most $M$ elements, then at most $|𝒜| \binom{M}{s}$ sets
$J \subseteq Y$ have $|J| = s$ and $|J + J| \le m$. -/
private lemma card_filter_le_card_mul_choose {m s M : ℕ} {Y : Finset G}
    {𝒜 : Finset (Finset G × Finset G)}
    (h𝒜 : ∀ J ⊆ Y, ∀ I : Finset G, J + J ⊆ I → #I ≤ m → ∃ X S, (X, S) ∈ 𝒜 ∧ S ⊆ I ∧ J ⊆ X)
    (hM : ∀ X S, (X, S) ∈ 𝒜 → #X ≤ M) :
    #{J ∈ Y.powersetCard s | #(J + J) ≤ m} ≤ #𝒜 * M.choose s := by
  have h : {J ∈ Y.powersetCard s | #(J + J) ≤ m} ⊆ 𝒜.biUnion fun (X, _) ↦ X.powersetCard s := by
    intro J
    simp only [mem_filter, mem_powersetCard, mem_biUnion]
    rintro ⟨⟨hJY, hJs⟩, hJm⟩
    obtain ⟨X, S, hp, -, hJX⟩ := h𝒜 J hJY (J + J) Subset.rfl hJm
    exact ⟨(X, S), hp, hJX, hJs⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  rintro ⟨X, S⟩ hp
  rw [card_powersetCard]
  exact Nat.choose_le_choose s (hM X S hp)

/-- A pair $(B, A)$ of the container theorem with $m \le T$ has
$|B| \le (1/2 + \varepsilon)(T + \beta)$. Here $L$ stands for $\log |Y|$. -/
private lemma card_le_half_add_mul {A B : Finset G} {m β : ℕ} {T ε L : ℝ} (hε : 0 < ε)
    (hε' : ε < 1 / 4) (hL : 2 ≤ L) (hm : m ≤ T) (hT : 2 ≤ ε * T)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite → (Nat.card H : ℝ) ≤ (1 + 4 * ε) * T →
      Nat.card H ≤ β)
    (hA : #A ≤ m)
    (h : #B * L ≤ m ∨ (#((B ×ˢ B).filter fun (a, b) ↦ a + b ∉ A) : ℝ) ≤ ε ^ 2 * #B ^ 2) :
    (#B : ℝ) ≤ (1 / 2 + ε) * (T + β) := by
  have hAT : (#A : ℝ) ≤ T := (Nat.cast_le.2 hA).trans hm
  have hhalf : T / 2 ≤ (1 / 2 + ε) * (T + β) := by
    grind [mul_nonneg hε.le (by grind : 0 ≤ T), mul_nonneg hε.le β.cast_nonneg,
      (β.cast_nonneg : (0 : ℝ) ≤ β)]
  obtain h | h := h
  · exact le_trans (by grind [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg #B)]) hhalf
  obtain hB | hB := lt_or_ge (ε * #B) 1
  · exact (le_of_mul_le_mul_left (by grind : ε * #B ≤ ε * (T / 2)) hε).trans hhalf
  refine (PopularSums.card_le_of_card_filter_add_notMem_le hε hε'.le hB ?_ h).trans (by gcongr)
  intro H hH hHA
  exact hβ H hH (hHA.trans (by gcongr))

/-- The number of sets $J \subseteq Y$ with $|J| = s$ and $|J + J| \le T$ is at most the number of
pairs of the container theorem times
$\binom{\lfloor (1 + 2 \varepsilon)(T + \beta) / 2 \rfloor}{s}$, where $\beta$ bounds the size of
the finite subgroups with at most $(1 + 4 \varepsilon) T$ elements. -/
lemma card_le_exp_mul_choose_floor_of_containers (Y : Finset G) (s : ℕ) {β : ℕ} {T ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1 / 4) (hY : 2 ≤ log #Y) (hT : 2 ≤ ε * T)
    (hβ : ∀ H : AddSubgroup G, (H : Set G).Finite → (Nat.card H : ℝ) ≤ (1 + 4 * ε) * T →
      Nat.card H ≤ β) :
    (#{J ∈ Y.powersetCard s | (#(J + J) : ℝ) ≤ T} : ℝ) ≤
      exp (2 ^ 16 / ε ^ 2 * √⌊T⌋₊ * log #Y ^ (3 / 2 : ℝ)) *
        (⌊(1 + 2 * ε) * ((T + β) / 2)⌋₊.choose s : ℝ) := by
  have hT0 : 0 ≤ T := by nlinarith
  obtain ⟨𝒜, h𝒜, hsize, hcover⟩ :=
    SumsetContainers.exists_family_card_le_exp_forall_exists_subset ⌊T⌋₊ Y hε hε'
  have hM : ∀ X S, (X, S) ∈ 𝒜 → #X ≤ ⌊(1 + 2 * ε) * ((T + β) / 2)⌋₊ := by
    intro X S hp
    obtain ⟨-, -, hA, hB⟩ := hsize X S hp
    exact Nat.le_floor ((card_le_half_add_mul hε hε' hY (Nat.floor_le hT0) hT hβ hA hB).trans_eq
      (by ring))
  simp_rw [← Nat.le_floor_iff hT0]
  refine (Nat.cast_le.2 (card_filter_le_card_mul_choose hcover hM)).trans ?_
  rw [Nat.cast_mul]
  gcongr

end GivenDoubling
