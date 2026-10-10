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
import Mathlib.Tactic.Linarith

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

/-- After `b` selections each remaining vertex degree is at most a `b`-th of the size of the
link, since each selected vertex had maximum degree. -/
lemma mul_vdeg_run_avail_le (u : γ) :
    b * vdeg (run b τ F G).avail u ≤ (run b τ F G).link.card := by
  obtain h | h := card_run_sel_eq_or (b := b) (τ := τ) (F := F) (G := G) u
  · exact (Nat.mul_le_mul_right _ h.ge).trans (card_sel_mul_vdeg_run_le u)
  · simp [h]

private lemma mul_card_run_avail_le {U : Finset γ} (hcover : ∀ e ∈ G, ∃ u ∈ U, u ∈ e.1) :
    b * (run b τ F G).avail.card ≤ #U * (run b τ F G).link.card := by
  refine (Nat.mul_le_mul_left b (card_le_sum_countP (p := fun u e ↦ u ∈ e.1) fun e he ↦
    hcover e (Multiset.mem_of_le run_avail_le he))).trans ?_
  rw [mul_sum]
  exact (sum_le_card_nsmul _ _ _ fun u _ ↦ mul_vdeg_run_avail_le u).trans_eq (smul_eq_mul ..)

/-- If a set `U` of at most `N` vertices meets the active part of every edge of `G`, then the
number of available edges at the end of the round is at most `N / b` times the size of the
link. -/
private lemma card_run_avail_le (hb : 0 < b) {N : ℝ} {U : Finset γ} (hU : (#U : ℝ) ≤ N)
    (hcover : ∀ e ∈ G, ∃ u ∈ U, u ∈ e.1) :
    ((run b τ F G).avail.card : ℝ) ≤ N / b * (run b τ F G).link.card := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.2 hb), mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg _))
  exact mod_cast mul_card_run_avail_le hcover

/-- The degrees in `G` of the pairs that are heavy in `L` are bounded by the degrees in `L`. -/
private lemma sum_deg_heavyPairs_le {c : ℝ} (hc : 0 ≤ c)
    (hdeg : ∀ T : Finset γ × Finset κ, T ≠ (∅, ∅) → (deg G T : ℝ) ≤ c * (2 * τ #T.1 #T.2)) :
    ∑ T ∈ heavyPairs τ G L, (deg G T : ℝ) ≤ 2 * c * ∑ T ∈ subpairs G, (deg L T : ℝ) := by
  rw [mul_sum]
  refine (sum_le_sum fun T hT ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg
    (fun T hT ↦ (mem_heavyPairs.1 hT).1) fun T _ _ ↦ by positivity)
  obtain ⟨hT, -, hτ⟩ := mem_heavyPairs.1 hT
  linarith [hdeg T (mem_subpairs.1 hT).1, mul_le_mul_of_nonneg_left hτ hc]

private lemma card_filter_subpairs_lt (G : Multiset (Finset γ × Finset κ))
    (e : Finset γ × Finset κ) :
    #{T ∈ subpairs G | T.1 ⊆ e.1 ∧ T.2 ⊆ e.2} < 2 ^ (#e.1 + #e.2) := by
  refine (card_le_card (t := (e.1.powerset ×ˢ e.2.powerset).erase (∅, ∅)) fun T hT ↦ ?_).trans_lt
    ?_
  · grind [mem_subpairs]
  · rw [pow_add, ← card_powerset, ← card_powerset, ← card_product]
    exact card_erase_lt_of_mem (by simp)

/-- Double counting of the pairs contained in the edges of `L`. -/
private lemma sum_deg_subpairs_add_card_le {ia ip : ℕ} (hL : ∀ e ∈ L, #e.1 ≤ ia ∧ #e.2 ≤ ip) :
    ∑ T ∈ subpairs G, deg L T + L.card ≤ L.card * 2 ^ (ia + ip) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos (ia + ip)).ne'
  unfold deg
  rw [sum_countP_eq_sum_map_card, hk, Nat.mul_succ]
  refine Nat.add_le_add_right ((Multiset.sum_le_card_nsmul _ k ?_).trans_eq (by simp)) _
  simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine fun e he ↦ Nat.lt_succ_iff.1 (((card_filter_subpairs_lt G e).trans_le ?_).trans_eq hk)
  exact Nat.pow_le_pow_right two_pos (Nat.add_le_add (hL e he).1 (hL e he).2)

private lemma card_le_of_mem_run_link {ia ip : ℕ} (hG : ∀ e ∈ G, #e.1 ≤ ia + 1 ∧ #e.2 ≤ ip)
    {e : Finset γ × Finset κ} (he : e ∈ (run b τ F G).link) : #e.1 ≤ ia ∧ #e.2 ≤ ip := by
  obtain ⟨A, hA, v, hv, -, rfl⟩ := exists_of_mem_run_link he
  grind [card_erase_of_mem]

/-- The link of a round on a hypergraph whose edges have at most `ia + 1` active and `ip`
passive vertices contains at most `2 ^ (ia + ip) - 1` nonempty pairs per edge. -/
private lemma sum_deg_run_link_add_card_le {ia ip : ℕ}
    (hG : ∀ e ∈ G, #e.1 ≤ ia + 1 ∧ #e.2 ≤ ip) :
    ∑ T ∈ subpairs G, (deg (run b τ F G).link T : ℝ) + (run b τ F G).link.card ≤
      (run b τ F G).link.card * 2 ^ (ia + ip) :=
  mod_cast sum_deg_subpairs_add_card_le (G := G) fun _ he ↦ card_le_of_mem_run_link hG he

/-- The edge count of a round. Let `N ≥ b`. Suppose that the edges of `G` have at most `ia + 1`
active and `ip` passive vertices, that the degree in `G` of a nonempty pair is at most `N / b`
times twice its threshold, that some set `U` of at most `N` vertices meets the active part of
every edge, and that the vertex degrees are at most `Δ`. Then
`e(G) ≤ e(link) * (N / b) * 2 ^ (ia + ip + 1) + #rej * Δ`. -/
theorem card_le_card_run_link_add (hb : 0 < b) {N : ℝ} (hbN : (b : ℝ) ≤ N) {ia ip : ℕ}
    (hG : ∀ e ∈ G, #e.1 ≤ ia + 1 ∧ #e.2 ≤ ip)
    (hdeg : ∀ T : Finset γ × Finset κ, T ≠ (∅, ∅) → (deg G T : ℝ) ≤ N / b * (2 * τ #T.1 #T.2))
    {U : Finset γ} (hU : (#U : ℝ) ≤ N) (hcover : ∀ e ∈ G, ∃ u ∈ U, u ∈ e.1) {Δ : ℝ}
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
