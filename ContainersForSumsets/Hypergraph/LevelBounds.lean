/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ContainersForSumsets.Hypergraph.Levels
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# Algebra of the degree thresholds

The bounds `Params.degBound` and `Params.edgeBound` change from round $s$ to round $s + 1$ by the
factor `b / side s`, up to powers of two. This file proves the resulting identities and
inequalities. It deduces the lower bounds on the number of rejected vertices from the inequality
`edgeBound s / 2 ≤ n * degBound s ℓ₀ ℓ₁` for a pair with one vertex.
-/

public section

namespace AsymmetricContainers

namespace Params

variable (P : Params) {s ℓ₀ ℓ₁ : ℕ}

lemma side_of_lt (hs : s < P.r₁) : P.side s = P.v₁ :=
  ite_eq_left hs

lemma side_of_le (hs : P.r₁ ≤ s) : P.side s = P.m :=
  ite_eq_right hs.not_gt

lemma side_pos (hm : 0 < P.m) (hv : 0 < P.v₁) (s : ℕ) : 0 < P.side s := by
  unfold side
  positivity

@[simp]
lemma ratio_zero : P.ratio 0 = 1 := by
  simp [ratio]

lemma ratio_succ (s : ℕ) : P.ratio (s + 1) = P.ratio s * (P.b / P.side s) := by
  obtain hs | hs := lt_or_ge s P.r₁
  · rw [ratio, ratio, side_of_lt _ hs, min_eq_left hs.le, min_eq_left hs,
      (by grind : s + 1 - P.r₁ = s - P.r₁)]
    ring
  · rw [ratio, ratio, side_of_le _ hs, min_eq_right (by grind), min_eq_right hs,
      (by grind : s + 1 - P.r₁ = s - P.r₁ + 1)]
    ring

lemma ratio_nonneg (s : ℕ) : 0 ≤ P.ratio s := by
  unfold ratio
  positivity

lemma ratio_pos (hb : 0 < P.b) (hm : 0 < P.m) (hv : 0 < P.v₁) (s : ℕ) : 0 < P.ratio s := by
  unfold ratio
  positivity

lemma initDegBound_nonneg (hR : 0 ≤ P.R) (hq : 0 ≤ P.q) (ℓ₀ ℓ₁ : ℕ) :
    0 ≤ P.initDegBound ℓ₀ ℓ₁ := by
  unfold initDegBound
  positivity

lemma initDegBound_zero_one : P.initDegBound 0 1 = P.R * P.e / P.v₁ := by
  simp [initDegBound, div_mul_eq_mul_div]

lemma initDegBound_one_zero (hm : 0 < P.m) : P.initDegBound 1 0 = P.R * P.e / P.q := by
  simp [initDegBound]
  field_simp

lemma initDegBound_succ_right (h : 1 ≤ ℓ₀ + ℓ₁) :
    P.initDegBound ℓ₀ (ℓ₁ + 1) = P.initDegBound ℓ₀ ℓ₁ * (P.b / P.v₁) := by
  rw [initDegBound, initDegBound, (by grind : ℓ₀ + (ℓ₁ + 1) - 1 = ℓ₀ + ℓ₁ - 1 + 1)]
  ring

lemma initDegBound_succ_left (h : 1 ≤ ℓ₀) :
    P.initDegBound (ℓ₀ + 1) 0 = P.initDegBound ℓ₀ 0 * (P.b / P.m) := by
  rw [initDegBound, initDegBound, ite_eq_left (by grind), ite_eq_left (by grind),
    (by grind : ℓ₀ + 1 + 0 - 1 = ℓ₀ + 0 - 1 + 1)]
  ring

@[simp]
lemma degBound_zero (ℓ₀ ℓ₁ : ℕ) : P.degBound 0 ℓ₀ ℓ₁ = P.initDegBound ℓ₀ ℓ₁ := by
  simp [degBound]

lemma degBound_nonneg (hR : 0 ≤ P.R) (hq : 0 ≤ P.q) (s ℓ₀ ℓ₁ : ℕ) : 0 ≤ P.degBound s ℓ₀ ℓ₁ :=
  mul_nonneg (mul_nonneg (by positivity) (P.ratio_nonneg s)) (P.initDegBound_nonneg hR hq ℓ₀ ℓ₁)

lemma degBound_succ (s ℓ₀ ℓ₁ : ℕ) :
    P.degBound (s + 1) ℓ₀ ℓ₁ = 2 * (P.b / P.side s) * P.degBound s ℓ₀ ℓ₁ := by
  rw [degBound, degBound, ratio_succ]
  ring

lemma degBound_succ_right (hs : s < P.r₁) (h : 1 ≤ ℓ₀ + ℓ₁) :
    P.degBound s ℓ₀ (ℓ₁ + 1) = P.degBound (s + 1) ℓ₀ ℓ₁ / 2 := by
  rw [degBound_succ, degBound, degBound, P.initDegBound_succ_right h, P.side_of_lt hs]
  ring

lemma degBound_succ_left (hs : P.r₁ ≤ s) (h : 1 ≤ ℓ₀) :
    P.degBound s (ℓ₀ + 1) 0 = P.degBound (s + 1) ℓ₀ 0 / 2 := by
  rw [degBound_succ, degBound, degBound, P.initDegBound_succ_left h, P.side_of_le hs]
  ring

/-- The degree bound before round $s$ is at most `side s / b` times twice the threshold of
round $s$. -/
lemma degBound_le_side_div_mul (hb : 0 < P.b) (hm : 0 < P.m) (hv : 0 < P.v₁) (hR : 0 ≤ P.R)
    (hq : 0 ≤ P.q) (s ℓ₀ ℓ₁ : ℕ) :
    P.degBound s ℓ₀ ℓ₁ ≤ P.side s / P.b * (2 * (P.degBound (s + 1) ℓ₀ ℓ₁ / 2)) := by
  have := P.side_pos hm hv s
  rw [mul_div_cancel₀ _ two_ne_zero, degBound_succ]
  field_simp
  linarith [P.degBound_nonneg hR hq s ℓ₀ ℓ₁]

@[simp]
lemma edgeBound_zero : P.edgeBound 0 = P.e := by
  simp [edgeBound]

lemma edgeBound_pos (hb : 0 < P.b) (hm : 0 < P.m) (hv : 0 < P.v₁) (he : 0 < P.e) (s : ℕ) :
    0 < P.edgeBound s :=
  mul_pos (mul_pos (by positivity) (P.ratio_pos hb hm hv s)) (by positivity)

lemma edgeBound_succ_mul (hb : 0 < P.b) (hm : 0 < P.m) (hv : 0 < P.v₁)
    (hs : s < P.r₀ + P.r₁) :
    P.edgeBound (s + 1) * (P.side s / P.b) * 2 ^ (P.r₀ + P.r₁ - s) =
      P.edgeBound s * 2⁻¹ ^ (s + 1) := by
  have := P.side_pos hm hv s
  rw [edgeBound, edgeBound, ratio_succ, (by grind : (s + 1) * (P.r₀ + P.r₁ + 1) =
    s * (P.r₀ + P.r₁ + 1) + (s + 1) + (P.r₀ + P.r₁ - s)), pow_add, pow_add,
    inv_pow _ (_ - _)]
  field_simp

lemma edgeBound_succ_mul_le (hb : 0 < P.b) (hm : 0 < P.m) (hv : 0 < P.v₁) (he : 0 < P.e)
    (hs : s < P.r₀ + P.r₁) :
    P.edgeBound (s + 1) * (P.side s / P.b) * 2 ^ (P.r₀ + P.r₁ - s) ≤ P.edgeBound s / 2 := by
  rw [P.edgeBound_succ_mul hb hm hv hs, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (pow_le_of_le_one (by positivity) (by norm_num) (by grind)) (P.edgeBound_pos hb hm hv he s).le

/-- Suppose the hypergraph before round $s$ has $c$ edges with `edgeBound s ≤ c`, the next one
has $c'$ edges with `c' < edgeBound (s + 1)`, and `c ≤ c' * (side s / b) * 2 ^ (r₀ + r₁ - s) + x`.
Then `edgeBound s / 2 ≤ x`. -/
lemma half_edgeBound_le (hb : 0 < P.b) (hm : 0 < P.m) (hv : 0 < P.v₁) (he : 0 < P.e)
    (hs : s < P.r₀ + P.r₁) {c c' x : ℝ} (hc : P.edgeBound s ≤ c)
    (hc' : c' < P.edgeBound (s + 1))
    (h : c ≤ c' * (P.side s / P.b) * 2 ^ (P.r₀ + P.r₁ - s) + x) : P.edgeBound s / 2 ≤ x := by
  have := P.side_pos hm hv s
  have : c' * (P.side s / P.b) * 2 ^ (P.r₀ + P.r₁ - s) ≤
      P.edgeBound (s + 1) * (P.side s / P.b) * 2 ^ (P.r₀ + P.r₁ - s) := by gcongr
  linarith [P.edgeBound_succ_mul_le hb hm hv he hs]

private lemma inv_two_pow_div_mul_le (hb : 0 < P.b) (hm : 0 < P.m) (hv : 0 < P.v₁)
    (he : 0 < P.e) (hR : 0 < P.R) {n c : ℝ} (hc : 0 < c)
    (h : P.edgeBound s / 2 ≤ n * (2 ^ s * P.ratio s * (P.R * P.e / c))) :
    2⁻¹ ^ (s * (P.r₀ + P.r₁ + 2) + 1) / P.R * c ≤ n := by
  have := P.ratio_pos hb hm hv s
  refine le_of_mul_le_mul_right (h.trans_eq' ?_)
    (by positivity : 0 < 2 ^ s * P.ratio s * (P.R * P.e / c))
  rw [edgeBound, (by grind : s * (P.r₀ + P.r₁ + 2) + 1 = s * (P.r₀ + P.r₁ + 1) + s + 1),
    pow_add, pow_add, inv_pow _ s]
  field_simp

private lemma inv_two_pow_div_anti (hR : 0 < P.R) {t : ℕ} (hst : s ≤ t) :
    2⁻¹ ^ (t * (P.r₀ + P.r₁ + 2) + 1) / P.R ≤ 2⁻¹ ^ (s * (P.r₀ + P.r₁ + 2) + 1) / P.R := by
  gcongr ?_ / _
  exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by gcongr)

/-- If `edgeBound s / 2 ≤ n * degBound s 0 1` for some $s < r_1$, then
$n \ge \delta_1 |V_1|$, where $\delta_1$ is `delta₁`. -/
lemma delta₁_mul_le (hb : 0 < P.b) (hm : 0 < P.m) (hv : 0 < P.v₁) (he : 0 < P.e)
    (hR : 0 < P.R) (hs : s < P.r₁) {n : ℝ} (h : P.edgeBound s / 2 ≤ n * P.degBound s 0 1) :
    delta₁ P.r₀ P.r₁ P.R * P.v₁ ≤ n := by
  rw [degBound, initDegBound_zero_one] at h
  exact (mul_le_mul_of_nonneg_right (P.inv_two_pow_div_anti hR (by grind)) (by positivity)).trans
    (P.inv_two_pow_div_mul_le hb hm hv he hR (by positivity) h)

/-- If `edgeBound s / 2 ≤ n * degBound s 1 0` for some $s < r_0 + r_1$, then $n \ge \delta_0 q$,
where $\delta_0$ is `delta₀`. -/
lemma delta₀_mul_le (hb : 0 < P.b) (hm : 0 < P.m) (hv : 0 < P.v₁) (he : 0 < P.e)
    (hR : 0 < P.R) (hq : 0 < P.q) (hs : s < P.r₀ + P.r₁) {n : ℝ}
    (h : P.edgeBound s / 2 ≤ n * P.degBound s 1 0) : delta₀ P.r₀ P.r₁ P.R * P.q ≤ n := by
  rw [degBound, P.initDegBound_one_zero hm] at h
  exact (mul_le_mul_of_nonneg_right (P.inv_two_pow_div_anti hR (by grind)) hq.le).trans
    (P.inv_two_pow_div_mul_le hb hm hv he hR hq h)

end Params

end AsymmetricContainers
