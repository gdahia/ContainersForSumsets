/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.Hypergraph.Round
import ContainersForSumsets.Hypergraph.RoundAccounting
import ContainersForSumsets.Hypergraph.RoundBasic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Counting the edges removed in a round

Every edge of the original hypergraph is still available at the end of the round, or went
through a selected vertex and is counted by the link, or went through a rejected vertex, or
contains a pair that is heavy in the link. This gives the inequality behind Lemma A.4 of Campos,
*On the number of sets with a given doubling constant*: the hypergraph has few edges unless the
link has many edges or many vertices were rejected.
-/

public section

open Finset

namespace AsymmetricContainers

variable {γ κ : Type*} [DecidableEq γ] [DecidableEq κ] {b : ℕ} {τ : ℕ → ℕ → ℝ} {F : Finset γ}
  {G L : Multiset (Finset γ × Finset κ)}

/-- After $b$ selections each remaining vertex degree is at most a $b$-th of the size of the
link, since each selected vertex had maximum degree. -/
lemma mul_vdeg_run_avail_le (u : γ) :
    b * vdeg (run b τ F G).avail u ≤ (run b τ F G).link.card := by
  obtain h | h := card_run_sel_eq_or (b := b) (τ := τ) (F := F) (G := G) u
  · exact (Nat.mul_le_mul_right _ h.ge).trans (card_sel_mul_vdeg_run_le u)
  · simp [h]

private lemma mul_card_run_avail_le {U : Finset γ}
    (hcover : ∀ e₀ e₁, (e₀, e₁) ∈ G → ∃ u ∈ U, u ∈ e₀) :
    b * (run b τ F G).avail.card ≤ #U * (run b τ F G).link.card := by
  refine (Nat.mul_le_mul_left b
    (card_le_sum_countP (s := U) (p := fun u (e₀, _) ↦ u ∈ e₀) ?_)).trans ?_
  · rintro ⟨e₀, e₁⟩ he
    exact hcover e₀ e₁ (Multiset.mem_of_le run_avail_le he)
  · rw [mul_sum]
    exact (sum_le_card_nsmul _ _ _ fun u _ ↦ mul_vdeg_run_avail_le u).trans_eq (smul_eq_mul ..)

/-- If a set $U$ of at most $N$ vertices meets the active part of every edge of `G`, then the
number of available edges at the end of the round is at most $N / b$ times the size of the
link. -/
private lemma card_run_avail_le (hb : 0 < b) {N : ℝ} {U : Finset γ} (hU : (#U : ℝ) ≤ N)
    (hcover : ∀ e₀ e₁, (e₀, e₁) ∈ G → ∃ u ∈ U, u ∈ e₀) :
    ((run b τ F G).avail.card : ℝ) ≤ N / b * (run b τ F G).link.card := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.2 hb), mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg _))
  exact mod_cast mul_card_run_avail_le hcover

/-- The degrees in `G` of the pairs that are heavy in `L` are bounded by the degrees in `L`. -/
private lemma sum_deg_heavyPairs_le {c : ℝ} (hc : 0 ≤ c)
    (hdeg : ∀ T₀ T₁, (T₀, T₁) ≠ (∅, ∅) → (deg G (T₀, T₁) : ℝ) ≤ c * (2 * τ #T₀ #T₁)) :
    ∑ T ∈ heavyPairs τ G L, (deg G T : ℝ) ≤ 2 * c * ∑ T ∈ subpairs G, (deg L T : ℝ) := by
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (heavyPairs_subset_subpairs (τ := τ) (L := L))
    fun T _ _ ↦ by positivity)
  apply sum_le_sum
  rintro ⟨T₀, T₁⟩ hT
  obtain ⟨hT, -, hτ⟩ := mem_heavyPairs.1 hT
  obtain ⟨hne, -⟩ := mem_subpairs.1 hT
  linarith [hdeg T₀ T₁ hne, mul_le_mul_of_nonneg_left hτ hc]

/-- An edge $(e_0, e_1)$ contains fewer than $2^{|e_0| + |e_1|}$ pairs of `subpairs G`. -/
private lemma card_filter_subpairs_lt (G : Multiset (Finset γ × Finset κ)) (e₀ : Finset γ)
    (e₁ : Finset κ) :
    #((subpairs G).filter fun (T₀, T₁) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ e₁) < 2 ^ (#e₀ + #e₁) := by
  refine (card_le_card (t := (e₀.powerset ×ˢ e₁.powerset).erase (∅, ∅)) ?_).trans_lt ?_
  · rintro ⟨T₀, T₁⟩ hT
    grind [mem_subpairs]
  · rw [pow_add, ← card_powerset, ← card_powerset, ← card_product]
    exact card_erase_lt_of_mem (by simp)

/-- If every element of the multiset `M` is incident to fewer than $c$ elements of `s`, then
the number of incidences plus the size of `M` is at most $c |M|$. -/
private lemma sum_countP_add_card_le {α β : Type*} {s : Finset α} {M : Multiset β}
    {p : α → β → Prop} [∀ a e, Decidable (p a e)] {c : ℕ}
    (h : ∀ e ∈ M, #{a ∈ s | p a e} + 1 ≤ c) : ∑ a ∈ s, M.countP (p a) + M.card ≤ M.card * c := by
  rw [sum_countP_eq_sum_map_card]
  simpa [Multiset.sum_map_add, mul_comm] using Multiset.sum_map_le_sum_map _ _ h

/-- Double counting of the pairs contained in the edges of `L`. -/
private lemma sum_deg_subpairs_add_card_le {ia ip : ℕ}
    (hL : ∀ e₀ e₁, (e₀, e₁) ∈ L → #e₀ ≤ ia ∧ #e₁ ≤ ip) :
    ∑ T ∈ subpairs G, deg L T + L.card ≤ L.card * 2 ^ (ia + ip) := by
  refine sum_countP_add_card_le (s := subpairs G) (M := L)
    (p := fun (T₀, T₁) (e₀, e₁) ↦ T₀ ⊆ e₀ ∧ T₁ ⊆ e₁) ?_
  rintro ⟨e₀, e₁⟩ he
  obtain ⟨h₀, h₁⟩ := hL e₀ e₁ he
  exact (card_filter_subpairs_lt G e₀ e₁).trans_le
    (Nat.pow_le_pow_right two_pos (add_le_add h₀ h₁))

private lemma card_le_of_mem_run_link {ia ip : ℕ}
    (hG : ∀ e₀ e₁, (e₀, e₁) ∈ G → #e₀ ≤ ia + 1 ∧ #e₁ ≤ ip) {e₀ : Finset γ} {e₁ : Finset κ}
    (he : (e₀, e₁) ∈ (run b τ F G).link) : #e₀ ≤ ia ∧ #e₁ ≤ ip := by
  obtain ⟨A₀, hA, v, hv, -, rfl⟩ := exists_of_mem_run_link he
  grind [card_erase_of_mem]

/-- The link of a round on a hypergraph whose edges have at most $i_a + 1$ active and $i_p$
passive vertices contains at most $2^{i_a + i_p} - 1$ nonempty pairs per edge. -/
private lemma sum_deg_run_link_add_card_le {ia ip : ℕ}
    (hG : ∀ e₀ e₁, (e₀, e₁) ∈ G → #e₀ ≤ ia + 1 ∧ #e₁ ≤ ip) :
    ∑ T ∈ subpairs G, (deg (run b τ F G).link T : ℝ) + (run b τ F G).link.card ≤
      (run b τ F G).link.card * 2 ^ (ia + ip) :=
  mod_cast sum_deg_subpairs_add_card_le (G := G) fun _ _ he ↦ card_le_of_mem_run_link hG he

/-- The edge count of a round. Let $N \ge b$. Suppose that the edges of `G` have at most
$i_a + 1$ active and $i_p$ passive vertices, that the degree in `G` of a nonempty pair
$(T_0, T_1)$ is at most $2 (N / b) \tau(|T_0|, |T_1|)$, that some set $U$ of at most $N$
vertices meets the active part of every edge, and that the vertex degrees are at most $\Delta$.
Then $e(G) \le e(L) (N / b) 2^{i_a + i_p + 1} + |R| \Delta$, where $L$ is the link and $R$ is
the set of rejected vertices at the end of the round. -/
lemma card_le_card_run_link_add (hb : 0 < b) {N : ℝ} (hbN : (b : ℝ) ≤ N) {ia ip : ℕ}
    (hG : ∀ e₀ e₁, (e₀, e₁) ∈ G → #e₀ ≤ ia + 1 ∧ #e₁ ≤ ip)
    (hdeg : ∀ T₀ T₁, (T₀, T₁) ≠ (∅, ∅) → (deg G (T₀, T₁) : ℝ) ≤ N / b * (2 * τ #T₀ #T₁))
    {U : Finset γ} (hU : (#U : ℝ) ≤ N) (hcover : ∀ e₀ e₁, (e₀, e₁) ∈ G → ∃ u ∈ U, u ∈ e₀)
    {Δ : ℝ}
    (hΔ : ∀ v, (vdeg G v : ℝ) ≤ Δ) :
    (G.card : ℝ) ≤ (run b τ F G).link.card * (N / b) * 2 ^ (ia + ip + 1) +
      #(run b τ F G).rej * Δ := by
  have hc : 1 ≤ N / b := (one_le_div (Nat.cast_pos.2 hb)).2 hbN
  rw [pow_succ]
  linarith [card_le_card_run_avail_add (b := b) (τ := τ) (F := F) hΔ,
    sum_deg_heavyPairs_le (L := (run b τ F G).link) (zero_le_one.trans hc) hdeg,
    card_run_avail_le (τ := τ) (F := F) hb hU hcover,
    mul_le_mul_of_nonneg_left (sum_deg_run_link_add_card_le (b := b) (τ := τ) (F := F) hG)
      (zero_le_one.trans hc),
    mul_le_mul_of_nonneg_right hc ((run b τ F G).link.card.cast_nonneg (α := ℝ))]

end AsymmetricContainers
