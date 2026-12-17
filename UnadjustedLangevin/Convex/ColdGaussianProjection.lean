import Mathlib.Probability.Distributions.Gaussian.Multivariate

set_option linter.style.header false

/-! # Coordinate projections of the standard Gaussian -/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]

/-- Projection onto one Euclidean coordinate has operator norm at most one. -/
theorem cold_coordinate_opNorm_le_one (i : ι) :
    ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖x i‖ ≤ 1 * ‖x‖
  simpa only [one_mul] using PiLp.norm_apply_le x i

/-- Each coordinate of a standard Gaussian vector has the scalar standard
Gaussian law, for an arbitrary finite coordinate index. -/
theorem cold_coordinate_stdGaussian (i : ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (EuclideanSpace.proj (𝕜 := ℝ) i) = stdGaussian ℝ := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable (by fun_prop)]
  change (Measure.pi (fun _ : ι ↦ gaussianReal 0 1)).map (Function.eval i) = stdGaussian ℝ
  rw [(measurePreserving_eval (μ := fun _ : ι ↦ gaussianReal 0 1) i).map_eq]
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_gaussianReal, charFun_stdGaussian, Real.norm_eq_abs]
  simp [← Complex.ofReal_pow, sq_abs, neg_div]

/-- In positive dimension, the accuracy range `ε ≤ 1` preserves one half of
the flat coordinate's target radius `2^d`. -/
theorem cold_two_pow_lower (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : ε ≤ 1) :
    (4 : ℝ) ^ d / 16 ≤ max ((2 : ℝ) ^ d - ε) 0 ^ 2 / 4 := by
  have hpow : (2 : ℝ) ≤ 2 ^ d := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd
  have hhalf : (2 : ℝ) ^ d / 2 ≤ max (2 ^ d - ε) 0 :=
    (show (2 : ℝ) ^ d / 2 ≤ 2 ^ d - ε by linarith only [hpow, hε]).trans (le_max_left _ _)
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 ^ d / 2) hhalf 2
  rw [show (4 : ℝ) ^ d = (2 ^ d)^2 by rw [sq, ← mul_pow]; norm_num]
  linarith only [hsq]

end ULA.Convex
