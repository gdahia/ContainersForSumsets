/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.Convolution
public import Mathlib.SetTheory.Cardinal.Finite
import ContainersForSumsets.PopularSums.NearSubgroup.Coset
import ContainersForSumsets.PopularSums.NearSubgroup.Truncation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import ContainersForSumsets.PopularSums.Convolution
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Sets with few popular sums are close to cosets

Proposition 3.1 of Mazur, *A structure theorem for sets of small popular doubling*. Let $A$ and
$B$ be finite subsets of an abelian group with $|A| = |B| = N > 0$, let $t$ be a positive integer
and $\eta > 0$ with $\eta + t / N \le 1/2$. Write $r(x)$ for the number of pairs
$(a, b) \in A \times B$ with $a + b = x$. If $\sum_x \min(r(x), t) \le (1 + \eta) N t$, then there
are a finite subgroup $H$ with at most $(1 + \eta) N$ elements and cosets $x + H$ and $y + H$ such
that at most $t$ elements of $A$ and $B$ in total lie outside $x + H$ and $y + H$ respectively.
-/

public section

open Finset
open scoped Pointwise

namespace PopularSums

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A B A₁ A₃ B₁ B₂ B₃ U V : Finset G}
  {H : AddSubgroup G} {t : ℕ} {η : ℝ} {x y z : G}

/-- If $c |t| < |P|$ for a set $P$ of pairs in $s \times t$, then some $b \in t$ is the second
coordinate of more than $c$ pairs in $P$. -/
private lemma exists_lt_card_filter_right {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} {P : Finset (α × β)} {c : ℝ} (hP : P ⊆ s ×ˢ t)
    (h : c * #t < #P) : ∃ b ∈ t, c < #{a ∈ s | (a, b) ∈ P} := by
  refine exists_lt_of_sum_lt (s := t) ?_
  rw [sum_const, nsmul_eq_mul, mul_comm, ← Nat.cast_sum]
  simp_rw [card_filter, ← sum_product_right s t fun ab ↦ if ab ∈ P then 1 else 0, ← card_filter,
    filter_mem_eq_inter, inter_eq_right.2 hP]
  exact h

/-- If $c |s| < |P|$ for a set $P$ of pairs in $s \times t$, then some $a \in s$ is the first
coordinate of more than $c$ pairs in $P$. -/
private lemma exists_lt_card_filter_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} {P : Finset (α × β)} {c : ℝ} (hP : P ⊆ s ×ˢ t)
    (h : c * #s < #P) : ∃ a ∈ s, c < #{b ∈ t | (a, b) ∈ P} := by
  refine exists_lt_of_sum_lt (s := s) ?_
  rw [sum_const, nsmul_eq_mul, mul_comm, ← Nat.cast_sum]
  simp_rw [card_filter, ← sum_product s t fun ab ↦ if ab ∈ P then 1 else 0, ← card_filter,
    filter_mem_eq_inter, inter_eq_right.2 hP]
  exact h

/-- A sum in the coset $x + y + H$ has no representation with one summand in $x + H$ and the
other outside $y + H$. -/
private lemma addConvolution_eq_zero_of_sub_mem (hU : ∀ a ∈ U, a - x ∈ H)
    (hV : ∀ b ∈ V, b - y ∉ H) (hz : z - (x + y) ∈ H) : U.addConvolution V z = 0 := by
  rw [addConvolution_eq_zero]
  intro hz'
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hz'
  have h := H.sub_mem hz (hU a ha)
  rw [add_sub_add_comm, add_sub_cancel_left] at h
  exact hV b hb h

/-- A sum outside the coset $x + y + H$ has no representation with one summand in $x + H$ and
the other in $y + H$. -/
private lemma addConvolution_eq_zero_of_sub_notMem (hU : ∀ a ∈ U, a - x ∈ H)
    (hV : ∀ b ∈ V, b - y ∈ H) (hz : z - (x + y) ∉ H) : U.addConvolution V z = 0 := by
  rw [addConvolution_eq_zero]
  intro hz'
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hz'
  rw [add_sub_add_comm] at hz
  exact hz (H.add_mem (hU a ha) (hV b hb))

/-- Every sum has at most $t$ representations in
$A_1 \times B_2 \cup A_1 \times B_3 \cup A_3 \times B_1$, where $A_1$ and $B_1 \supseteq B_2$ lie
in the cosets $x + H$ and $y + H$, the sets $A_3$ and $B_3$ lie outside them, and $|B_2| \le t$
and $|B_3| + |A_3| \le t$. -/
private lemma card_filter_add_eq_le (hA₁ : ∀ a ∈ A₁, a - x ∈ H) (hB₁ : ∀ b ∈ B₁, b - y ∈ H)
    (hB₂ : ∀ b ∈ B₂, b - y ∈ H) (hA₃ : ∀ a ∈ A₃, a - x ∉ H) (hB₃ : ∀ b ∈ B₃, b - y ∉ H)
    (hB₂t : #B₂ ≤ t) (hBA : #B₃ + #A₃ ≤ t) (z : G) :
    #((A₁ ×ˢ B₂ ∪ A₁ ×ˢ B₃ ∪ A₃ ×ˢ B₁).filter fun (a, b) ↦ a + b = z) ≤ t := by
  rw [filter_union, filter_union]
  refine (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans ?_)
  rw [card_add_eq, card_add_eq, card_add_eq]
  by_cases hz : z - (x + y) ∈ H
  · rw [addConvolution_eq_zero_of_sub_mem hA₁ hB₃ hz, addConvolution_comm A₃,
      addConvolution_eq_zero_of_sub_mem hB₁ hA₃ (add_comm x y ▸ hz)]
    exact addConvolution_le_card_right.trans hB₂t
  · rw [addConvolution_eq_zero_of_sub_notMem hA₁ hB₂ hz, zero_add]
    exact (Nat.add_le_add addConvolution_le_card_right addConvolution_le_card_left).trans hBA

/-- The sets $A_1 \times B_2$, $A_1 \times B_3$ and $A_3 \times B_1$ are pairwise disjoint, so the
size of their union is the sum of their sizes. -/
private lemma card_product_union_product_union_product (hA₁ : ∀ a ∈ A₁, a - x ∈ H)
    (hB₂ : ∀ b ∈ B₂, b - y ∈ H) (hA₃ : ∀ a ∈ A₃, a - x ∉ H) (hB₃ : ∀ b ∈ B₃, b - y ∉ H) :
    #(A₁ ×ˢ B₂ ∪ A₁ ×ˢ B₃ ∪ A₃ ×ˢ B₁) = #A₁ * #B₂ + #A₁ * #B₃ + #A₃ * #B₁ := by
  have hA : Disjoint A₁ A₃ := disjoint_left.2 fun a ha ha' ↦ hA₃ a ha' (hA₁ a ha)
  have hB : Disjoint B₂ B₃ := disjoint_left.2 fun b hb hb' ↦ hB₃ b hb' (hB₂ b hb)
  rw [card_union_of_disjoint, card_union_of_disjoint, card_product, card_product, card_product]
  · exact disjoint_product.2 (.inr hB)
  · exact disjoint_union_left.2 ⟨disjoint_product.2 (.inl hA), disjoint_product.2 (.inl hA)⟩

variable [DecidablePred (· ∈ H)]

/-- Let $A_1$ and $B_1$ be the parts of $A$ and $B$ in the cosets $x + H$ and $y + H$. If
$B_2 \subseteq B_1$ has at most $t$ elements and $B_3 \subseteq B \setminus B_1$ and
$A_3 \subseteq A \setminus A_1$ have at most $t$ elements in total, then the sum truncated at $t$
is at least $|A_1| |B_2| + |A_1| |B_3| + |A_3| |B_1|$. -/
lemma card_mul_add_le_sum_min (hB₂ : B₂ ⊆ {b ∈ B | b - y ∈ H}) (hB₃ : B₃ ⊆ {b ∈ B | b - y ∉ H})
    (hA₃ : A₃ ⊆ {a ∈ A | a - x ∉ H}) (hB₂t : #B₂ ≤ t) (hBA : #B₃ + #A₃ ≤ t) :
    #{a ∈ A | a - x ∈ H} * #B₂ + #{a ∈ A | a - x ∈ H} * #B₃ + #A₃ * #{b ∈ B | b - y ∈ H} ≤
      ∑ z ∈ A + B, min (A.addConvolution B z) t := by
  have hB₂' : ∀ b ∈ B₂, b - y ∈ H := fun b hb ↦ by grind
  have hA₃' : ∀ a ∈ A₃, a - x ∉ H := fun a ha ↦ by grind
  have hB₃' : ∀ b ∈ B₃, b - y ∉ H := fun b hb ↦ by grind
  rw [← card_product_union_product_union_product (fun a ha ↦ by grind) hB₂' hA₃' hB₃']
  refine card_le_sum_min_addConvolution (union_subset (union_subset ?_ ?_) ?_)
    (card_filter_add_eq_le (fun a ha ↦ by grind) (fun b hb ↦ by grind) hB₂' hA₃' hB₃' hB₂t hBA)
  · exact product_subset_product (filter_subset _ _) (hB₂.trans (filter_subset _ _))
  · exact product_subset_product (filter_subset _ _) (hB₃.trans (filter_subset _ _))
  · exact product_subset_product (hA₃.trans (filter_subset _ _)) (filter_subset _ _)

private lemma two_mul_mul_lt {a b c t u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 < t)
    (huv : u + v = t) (ha : c < a) (hb : c < b) : 2 * c * t < a * t + a * u + v * b := by
  subst huv
  nlinarith [mul_pos (sub_pos.2 ha) ht, mul_nonneg (sub_nonneg.2 ha.le) hu,
    mul_nonneg hv (sub_nonneg.2 hb.le)]

/-- If more than $(1 + \eta) |A| / 2$ elements of $A$ lie in the coset $x + H$ and as many
elements of $B$ lie in $y + H$, then fewer than $t$ elements of $A$ and $B$ in total lie outside
these cosets. -/
lemma card_filter_add_card_filter_lt (ht : 0 < t) (hη : 0 < η) (hηt : η * #A + t ≤ #A / 2)
    (hM : ((∑ x ∈ A + B, min (A.addConvolution B x) t : ℕ) : ℝ) ≤ (1 + η) * #A * t)
    (hA₁ : (1 + η) / 2 * #A < #{a ∈ A | a - x ∈ H})
    (hB₁ : (1 + η) / 2 * #A < #{b ∈ B | b - y ∈ H}) :
    #{a ∈ A | a - x ∉ H} + #{b ∈ B | b - y ∉ H} < t := by
  by_contra! hc
  obtain ⟨u, v, hu, hv, huv⟩ : ∃ u v, u ≤ #{b ∈ B | b - y ∉ H} ∧ v ≤ #{a ∈ A | a - x ∉ H} ∧
    u + v = t := ⟨min #{b ∈ B | b - y ∉ H} t, t - min #{b ∈ B | b - y ∉ H} t, by grind⟩
  obtain ⟨B₃, hB₃, rfl⟩ := exists_subset_card_eq hu
  obtain ⟨A₃, hA₃, rfl⟩ := exists_subset_card_eq hv
  obtain ⟨B₂, hB₂, hB₂t⟩ := exists_subset_card_eq (n := t) (s := {b ∈ B | b - y ∈ H})
    ((Nat.cast_le (α := ℝ)).1 (by linarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) #A)]))
  have h := (Nat.cast_le (α := ℝ)).2 (card_mul_add_le_sum_min (x := x) hB₂ hB₃ hA₃ hB₂t.le huv.le)
  push_cast [hB₂t] at h hM
  linarith [two_mul_mul_lt (Nat.cast_nonneg #B₃) (Nat.cast_nonneg #A₃) (Nat.cast_pos.2 ht)
    (mod_cast huv) hA₁ hB₁]

/-- **Proposition 3.1 of Mazur**. If $|A| = |B|$, $\eta |A| + t \le |A| / 2$ and the sum over
$x$ of the minimum of $t$ and the number of representations $x = a + b$ is at most
$(1 + \eta) |A| t$, then there are a subgroup $H$ with at most $(1 + \eta) |A|$ elements and sets
$A' \subseteq A$ and $B' \subseteq B$ with $|A'| + |B'| \le t$ such that $A \setminus A'$ lies in
a coset $x + H$ and $B \setminus B'$ in a coset $y + H$. -/
lemma exists_addSubgroup_card_filter_add_le {A B : Finset G} {t : ℕ} {η : ℝ}
    (hA : A.Nonempty) (hAB : #A = #B) (ht : 0 < t) (hη : 0 < η) (hηt : η * #A + t ≤ #A / 2)
    (h : ((∑ x ∈ A + B, min (A.addConvolution B x) t : ℕ) : ℝ) ≤ (1 + η) * #A * t) :
    ∃ (H : AddSubgroup G) (x y : G), (H : Set G).Finite ∧ (Nat.card H : ℝ) ≤ (1 + η) * #A ∧
      ∃ A' ⊆ A, ∃ B' ⊆ B, #A' + #B' ≤ t ∧ (∀ a ∈ A \ A', a - x ∈ H) ∧ ∀ b ∈ B \ B', b - y ∈ H := by
  classical
  obtain ⟨H, x₀, hfin, hcard, P, hP, hPH, hPc⟩ := exists_addSubgroup_lt_card hA hAB ht hη hηt h
  have hPB : (1 + η) / 2 * #A * #B < (#P : ℝ) := by
    rw [← hAB]
    grind
  obtain ⟨b₀, -, hb₀⟩ := exists_lt_card_filter_right hP hPB
  obtain ⟨a₀, -, ha₀⟩ := exists_lt_card_filter_left hP (c := (1 + η) / 2 * #A) (by grind)
  refine ⟨H, x₀ - b₀, x₀ - a₀, hfin, hcard, {a ∈ A | a - (x₀ - b₀) ∉ H}, filter_subset _ _,
    {b ∈ B | b - (x₀ - a₀) ∉ H}, filter_subset _ _,
    (card_filter_add_card_filter_lt ht hη hηt h (hb₀.trans_le ?_) (ha₀.trans_le ?_)).le,
    by grind, by grind⟩
  · rw [Nat.cast_le]
    apply card_le_card
    apply monotone_filter_right
    intro a _ ha
    rw [sub_sub_eq_add_sub]
    exact hPH _ _ ha
  · rw [Nat.cast_le]
    apply card_le_card
    apply monotone_filter_right
    intro b _ hb
    rw [sub_sub_eq_add_sub, add_comm]
    exact hPH _ _ hb

end PopularSums
