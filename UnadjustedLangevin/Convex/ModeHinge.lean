import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic

/-! # One-sided Huber potential used in the tapered product family -/

noncomputable section

namespace ULA.Convex

/-- A quadratic smoothing of the positive part with slope at most one. -/
def axialHinge (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then t ^ 2 / 2 else t - 1 / 2

lemma hinge_zero {x : ℝ} (hx : x ≤ 0) : axialHinge x = 0 := by simp [axialHinge, hx]

lemma hinge_linear {x : ℝ} (hx : 1 ≤ x) : axialHinge x = x - 1/2 := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · norm_num [axialHinge]
  · simp [axialHinge, not_le.mpr hx, not_le.mpr (by linarith : 0 < x)]

lemma hinge_lower (x : ℝ) : x - 1/2 ≤ axialHinge x := by
  unfold axialHinge
  split_ifs <;> nlinarith [sq_nonneg (x - 1)]

lemma hinge_nonneg (x : ℝ) : 0 ≤ axialHinge x := by
  unfold axialHinge
  split_ifs <;> nlinarith [sq_nonneg x]

lemma hinge_upper {x : ℝ} (h : 0 ≤ x) : axialHinge x ≤ x := by
  unfold axialHinge
  split_ifs with h₀ h₁
  · linarith
  · nlinarith [mul_nonneg h (sub_nonneg.mpr h₁)]
  · linarith

@[fun_prop] lemma hinge_measurable : Measurable axialHinge := by
  unfold axialHinge
  exact Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop))

end ULA.Convex
