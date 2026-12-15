import UnadjustedLangevin.Convex.DimensionDrift

set_option linter.style.header false

/-! # Truncating the second moment using the exponential radial drift -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace ULA.Convex
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private lemma single_exp_tail_pointwise (x : E) (P w : ℝ) (hP : 10000 ≤ P) (hw : 1 ≤ w) :
    max (‖x‖ ^ 2 - (P ^ 2 * w) ^ 2) 0 ≤
      (P ^ 4 * Real.exp (-60 * w)) * harrisLyapunov (convexUlaRadialExponent P⁻¹) x ^ 2 := by
  have hP₀ : 0 < P := by linarith
  have hw₀ : 0 < w := by linarith
  let a := convexUlaRadialExponent P⁻¹
  let t := a * harrisRadius x
  have ha : 0 < a := by unfold a convexUlaRadialExponent; positivity
  apply max_le _ (by positivity)
  by_cases hx : ‖x‖ ≤ P ^ 2 * w
  · exact (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hx 2)).trans (by positivity)
  have ht : 60 * w ≤ t := by
    calc
      _ ≤ P * w / 128 := by nlinarith only [mul_le_mul_of_nonneg_right hP hw₀.le, hw]
      _ = a * (P ^ 2 * w) := by unfold a convexUlaRadialExponent; field_simp
      _ ≤ t := mul_le_mul_of_nonneg_left ((not_le.mp hx).le.trans (norm_le_harrisRadius x)) ha.le
  have hr : ‖x‖ ≤ P ^ 2 * Real.exp (t / 2) := by
    calc
      _ ≤ harrisRadius x := norm_le_harrisRadius x
      _ = (256 * P) * (t / 2) := by unfold t a convexUlaRadialExponent; field_simp; ring
      _ ≤ P ^ 2 * Real.exp (t / 2) := by
        apply mul_le_mul _ _ (by linarith only [hw, ht]) (by positivity)
        · nlinarith
        · linarith only [Real.add_one_le_exp (t / 2)]
  calc
    _ ≤ ‖x‖ ^ 2 := sub_le_self _ (sq_nonneg _)
    _ ≤ (P ^ 2 * Real.exp (t / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
    _ = P ^ 4 * Real.exp t := by
      rw [mul_pow, ← pow_mul, sq (Real.exp _), ← Real.exp_add, add_halves]
    _ ≤ (P ^ 4 * Real.exp (-60 * w)) * Real.exp t ^ 2 := by
      rw [mul_assoc, sq (Real.exp t), ← Real.exp_add, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ht])) (by positivity)
    _ = _ := rfl

/-- Outside the truncation ball, one radial weight absorbs the squared norm.
The remaining exponential gives a tail cost small enough for repeated smoothing. -/
theorem single_exp_tail (μ : Measure E) (c : E) (P w : ℝ)
    (hP : 10000 ≤ P) (hw : 1 ≤ w) (hpw : P ≤ Real.exp w)
    (hm : (∫⁻ x, ENNReal.ofReal (harrisLyapunov (convexUlaRadialExponent P⁻¹) (x - c) ^ 2) ∂μ)
      ≤ ENNReal.ofReal (P ^ 16)) :
    (∫⁻ x, ENNReal.ofReal (max (‖x - c‖ ^ 2 - (P ^ 2 * w) ^ 2) 0) ∂μ) ≤
      ENNReal.ofReal (Real.exp (-40 * w)) := by
  let C := P ^ 4 * Real.exp (-60 * w)
  let V : E → ℝ := harrisLyapunov (convexUlaRadialExponent P⁻¹)
  have hP₀ : 0 < P := by linarith
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal C * ENNReal.ofReal (V (x - c) ^ 2) ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (single_exp_tail_pointwise (x - c) P w hP hw)
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (P ^ 16) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right hm _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul hC]
      apply ENNReal.ofReal_le_ofReal
      calc
        C * P ^ 16 = P ^ 20 * Real.exp (-60 * w) := by unfold C; ring
        _ ≤ Real.exp w ^ 20 * Real.exp (-60 * w) := by gcongr
        _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring

end ULA.Convex
