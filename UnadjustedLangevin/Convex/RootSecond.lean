import UnadjustedLangevin.Convex.BlockMoments

set_option linter.style.header false

/-! # Centered second moments from the exponential weight -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The exponential tangent at 2 gives the constant 4/a² when the squared
radial weight has mean at most exp 4. -/
theorem root_second_moment (μ : Measure E) [IsProbabilityMeasure μ] (c : E)
    (a M : ℝ) (ha : 0 < a) (hM : 0 ≤ M)
    (hm : (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - c) ^ 2) ∂μ) ≤ ENNReal.ofReal M) :
    (∫ x, ‖x - c‖ ^ 2 ∂μ) ≤ (2 + 2 * Real.exp (-4) * M) / a ^ 2 := by
  let V (x : E) := harrisLyapunov a (x - c) ^ 2
  have hV : Continuous V := by unfold V harrisLyapunov harrisRadius; fun_prop
  have hV₀ (x : E) : 0 ≤ V x := sq_nonneg _
  have hi : Integrable V μ := ⟨hV.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hV₀)).mpr (hm.trans_lt ENNReal.ofReal_lt_top)⟩
  have hb : (∫ x, V x ∂μ) ≤ M := by
    apply (ENNReal.ofReal_le_ofReal_iff hM).mp
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hV₀)]
    exact hm
  have hbound (x : E) : ‖x - c‖ ^ 2 ≤ (2 + 2 * Real.exp (-4) * V x) / a ^ 2 := by
    let t := a * harrisRadius (x - c)
    have ht : ‖x - c‖ * a ≤ 1 + Real.exp (t - 2) := by
      have hr : ‖x - c‖ * a ≤ t := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (norm_le_harrisRadius _) ha.le
      linarith only [hr, Real.add_one_le_exp (t - 2)]
    have he : Real.exp (t - 2) ^ 2 = Real.exp (-4) * V x := by
      change _ = Real.exp (-4) * Real.exp t ^ 2
      rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    apply (le_div_iff₀ (by positivity : 0 < a ^ 2)).mpr
    rw [← mul_pow, mul_assoc 2, ← he]
    linarith only [pow_le_pow_left₀ (by positivity) ht 2, sq_nonneg (Real.exp (t - 2) - 1)]
  have hr : Integrable (fun x ↦ (2 + 2 * Real.exp (-4) * V x) / a ^ 2) μ :=
    ((integrable_const (2 : ℝ)).add (hi.const_mul (2 * Real.exp (-4)))).div_const _
  have hq : Integrable (fun x ↦ ‖x - c‖ ^ 2) μ :=
    hr.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg ‖x - c‖)]
      exact hbound x)
  have h := integral_mono hq hr hbound
  rw [integral_div, integral_add (integrable_const _) (hi.const_mul _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h
  exact h.trans (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity))) (sq_nonneg _))

end ULA.Convex
