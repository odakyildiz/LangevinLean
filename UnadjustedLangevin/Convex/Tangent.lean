import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Tangent dissipation for a convex Euler block -/

noncomputable section

open scoped BigOperators

namespace ULA.Convex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One positive Hessian Euler step dissipates its directional curvature. -/
theorem tangent_euler_step_dissipation (A : E →ₗ[ℝ] E) (v : E) {h L : ℝ}
    (hh : 0 ≤ h) (hhL : h * L ≤ 1) (hpos : 0 ≤ inner ℝ v (A v))
    (hsq : ‖A v‖ ^ 2 ≤ L * inner ℝ v (A v)) :
    h * inner ℝ v (A v) ≤ ‖v‖ ^ 2 - ‖v - h • A v‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh,
    mul_pow]
  have hsq' := mul_le_mul_of_nonneg_left hsq (sq_nonneg h)
  have hstep := mul_le_mul_of_nonneg_right hhL (mul_nonneg hh hpos)
  nlinarith only [hsq', hstep]

/-- Along an Euler tangent trajectory, the curvature losses telescope. -/
theorem tangent_euler_block_dissipation (A : ℕ → E →ₗ[ℝ] E) (v : ℕ → E) {h L : ℝ}
    (hh : 0 ≤ h) (hhL : h * L ≤ 1) (m : ℕ)
    (hstep : ∀ i < m, v (i + 1) = v i - h • A i (v i))
    (hpos : ∀ i < m, 0 ≤ inner ℝ (v i) (A i (v i)))
    (hsq : ∀ i < m, ‖A i (v i)‖ ^ 2 ≤ L * inner ℝ (v i) (A i (v i))) :
    h * (∑ i ∈ Finset.range m, inner ℝ (v i) (A i (v i))) ≤ ‖v 0‖ ^ 2 - ‖v m‖ ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprefix := ih (fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hpos i (Nat.lt_succ_of_lt hi)) (fun i hi ↦ hsq i (Nat.lt_succ_of_lt hi))
    have hlast := tangent_euler_step_dissipation (A m) (v m) hh hhL
      (hpos m (Nat.lt_succ_self m)) (hsq m (Nat.lt_succ_self m))
    rw [← hstep m (Nat.lt_succ_self m)] at hlast
    rw [Finset.sum_range_succ, mul_add]
    linarith only [hprefix, hlast]

/-- The total curvature along the moving direction controls its displacement. -/
theorem tangent_euler_prefix_displacement (A : ℕ → E →ₗ[ℝ] E) (v : ℕ → E) {h L : ℝ}
    (hh : 0 ≤ h) (k : ℕ)
    (hstep : ∀ i < k, v (i + 1) = v i - h • A i (v i))
    (hsq : ∀ i < k, ‖A i (v i)‖ ^ 2 ≤ L * inner ℝ (v i) (A i (v i))) :
    ‖v k - v 0‖ ^ 2 ≤ L * (k * h) *
      (h * ∑ i ∈ Finset.range k, inner ℝ (v i) (A i (v i))) := by
  have htel : v k - v 0 = -h • (∑ i ∈ Finset.range k, A i (v i)) := by
    clear hsq
    induction k with
    | zero => simp
    | succ k ih =>
      have hprefix := ih (fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi))
      rw [hstep k (Nat.lt_succ_self k), Finset.sum_range_succ, smul_add, ← hprefix, neg_smul]
      abel
  have hnorm : ‖v k - v 0‖ ≤ h * ∑ i ∈ Finset.range k, ‖A i (v i)‖ := by
    simpa only [htel, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hh] using
      (mul_le_mul_of_nonneg_left (norm_sum_le (Finset.range k) (fun i ↦ A i (v i))) hh)
  have hsum : (∑ i ∈ Finset.range k, ‖A i (v i)‖ ^ 2) ≤
      L * ∑ i ∈ Finset.range k, inner ℝ (v i) (A i (v i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ hsq i (Finset.mem_range.mp hi)
  calc
    _ ≤ (h * ∑ i ∈ Finset.range k, ‖A i (v i)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm _
    _ = h ^ 2 * (∑ i ∈ Finset.range k, ‖A i (v i)‖) ^ 2 := mul_pow _ _ _
    _ ≤ h ^ 2 * (k * ∑ i ∈ Finset.range k, ‖A i (v i)‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg h)
      simpa only [Finset.card_range] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.range k) (f := fun i ↦ ‖A i (v i)‖))
    _ ≤ h ^ 2 * (k * (L * ∑ i ∈ Finset.range k, inner ℝ (v i) (A i (v i)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg k)) (sq_nonneg h)
    _ = _ := by ring

/-- Positivity of a quadratic form controls the form at the sum of two directions. -/
private theorem tangent_quadratic_add_le (A : E →ₗ[ℝ] E) (x y : E)
    (hpos : 0 ≤ inner ℝ (x - y) (A (x - y))) :
    inner ℝ (x + y) (A (x + y)) ≤ 2 * inner ℝ x (A x) + 2 * inner ℝ y (A y) := by
  simp only [map_add, inner_add_left, inner_add_right]
  simp only [map_sub, inner_sub_left, inner_sub_right] at hpos
  linarith only [hpos]

/-- Accumulated Hessian curvature in the initial direction is bounded by the
squared norm dissipated by its Euler tangent trajectory. The three quadratic
hypotheses hold for any positive self-adjoint Hessians bounded above by `L`. -/
theorem tangent_euler_initial_curvature_le (A : ℕ → E →ₗ[ℝ] E) (v : ℕ → E) {h L : ℝ}
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hhL : h * L ≤ 1) (m : ℕ)
    (hstep : ∀ i < m, v (i + 1) = v i - h • A i (v i))
    (hpos : ∀ i < m, ∀ x, 0 ≤ inner ℝ x (A i x))
    (hquad : ∀ i < m, ∀ x, inner ℝ x (A i x) ≤ L * ‖x‖ ^ 2)
    (hsq : ∀ i < m, ‖A i (v i)‖ ^ 2 ≤ L * inner ℝ (v i) (A i (v i))) :
    h * (∑ i ∈ Finset.range m, inner ℝ (v 0) (A i (v 0))) ≤
      (2 + 2 * L ^ 2 * (m * h) ^ 2) * (‖v 0‖ ^ 2 - ‖v m‖ ^ 2) := by
  let D := h * ∑ i ∈ Finset.range m, inner ℝ (v i) (A i (v i))
  have hdiff : D ≤ ‖v 0‖ ^ 2 - ‖v m‖ ^ 2 :=
    tangent_euler_block_dissipation A v hh hhL m hstep (fun i hi ↦ hpos i hi _) hsq
  have hdis (i : ℕ) (hi : i < m) : ‖v 0 - v i‖ ^ 2 ≤ L * (m * h) * D := by
    rw [norm_sub_rev]
    have hprefix := tangent_euler_prefix_displacement A v hh i
      (fun j hj ↦ hstep j (hj.trans hi)) (fun j hj ↦ hsq j (hj.trans hi))
    have hsum : (∑ j ∈ Finset.range i, inner ℝ (v j) (A j (v j))) ≤
        ∑ j ∈ Finset.range m, inner ℝ (v j) (A j (v j)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi.le)
        (fun j hj _ ↦ hpos j (Finset.mem_range.mp hj) _)
    have hprefix_le := mul_le_mul_of_nonneg_left hsum hh
    have hi' : (i : ℝ) ≤ m := Nat.cast_le.mpr hi.le
    refine hprefix.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi' hh) hL)
      hprefix_le (mul_nonneg hh (Finset.sum_nonneg fun j hj ↦
        hpos j ((Finset.mem_range.mp hj).trans hi) _)) (by positivity)
  have hterm (i : ℕ) (hi : i ∈ Finset.range m) : inner ℝ (v 0) (A i (v 0)) ≤
      2 * inner ℝ (v i) (A i (v i)) + 2 * L * (L * (m * h) * D) := by
    have hi' := Finset.mem_range.mp hi
    have hquad' := tangent_quadratic_add_le (A i) (v i) (v 0 - v i) (hpos i hi' _)
    rw [add_sub_cancel] at hquad'
    have hdev := (hquad i hi' _).trans (mul_le_mul_of_nonneg_left (hdis i hi') hL)
    linarith only [hquad', hdev]
  calc
    _ ≤ h * (∑ i ∈ Finset.range m,
        (2 * inner ℝ (v i) (A i (v i)) + 2 * L * (L * (m * h) * D))) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hh
    _ = (2 + 2 * L ^ 2 * (m * h) ^ 2) * D := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      dsimp only [D]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiff (by positivity)

private theorem tangent_quadratic_le_of_opNorm (A : E →L[ℝ] E) {L : ℝ} (hA : ‖A‖ ≤ L)
    (x : E) : inner ℝ x (A x) ≤ L * ‖x‖ ^ 2 := by
  calc
    _ ≤ ‖x‖ * ‖A x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (L * ‖x‖) := mul_le_mul_of_nonneg_left
      ((A.le_opNorm x).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg x))) (norm_nonneg x)
    _ = _ := by ring

private theorem tangent_sq_le_of_positive (A : E →L[ℝ] E) (hpos : A.IsPositive)
    {L : ℝ} (hA : ‖A‖ ≤ L) (x : E) : ‖A x‖ ^ 2 ≤ L * inner ℝ x (A x) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hA
  rcases hL.eq_or_lt with hzero | hL
  · have hn : ‖A x‖ ≤ 0 := by
      simpa [← hzero] using (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg x))
    rw [le_antisymm hn (norm_nonneg _), ← hzero]
    norm_num
  have hp := hpos.inner_nonneg_right (L • x - A x)
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right] at hp
  rw [← hpos.inner_left_eq_inner_right x (A x), real_inner_self_eq_norm_sq] at hp
  have hu := tangent_quadratic_le_of_opNorm A hA (A x)
  have hprod : 0 ≤ L * (L * inner ℝ x (A x) - ‖A x‖ ^ 2) := by
    nlinarith only [hp, hu]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hL)

/-- Bounded positive self-adjoint operators give the tangent curvature estimate. -/
theorem tangent_euler_initial_curvature_le_of_positive (A : ℕ → E →L[ℝ] E)
    (v : ℕ → E) {h L : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L) (hhL : h * L ≤ 1) (m : ℕ)
    (hstep : ∀ i < m, v (i + 1) = v i - h • A i (v i))
    (hpos : ∀ i < m, (A i).IsPositive) (hbound : ∀ i < m, ‖A i‖ ≤ L) :
    h * (∑ i ∈ Finset.range m, inner ℝ (v 0) (A i (v 0))) ≤
      (2 + 2 * L ^ 2 * (m * h) ^ 2) * (‖v 0‖ ^ 2 - ‖v m‖ ^ 2) :=
  tangent_euler_initial_curvature_le (fun i ↦ (A i).toLinearMap) v hh hL hhL m hstep
    (fun i hi ↦ (hpos i hi).inner_nonneg_right)
    (fun i hi ↦ tangent_quadratic_le_of_opNorm (A i) (hbound i hi))
    (fun i hi ↦ tangent_sq_le_of_positive (A i) (hpos i hi) (hbound i hi) (v i))

end ULA.Convex
