import UnadjustedLangevin.Convex.BlockMoments
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Complex.ExponentialBounds

set_option linter.style.header false

/-! # Smaller exponential weights from a single radial moment

Use the power 2/K on the moment estimate and 1/K on the drift estimate.
The resulting constants are independent of the original moment budget.
-/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem radial_jensen (μ : Measure E) [IsProbabilityMeasure μ]
    (c : E) (u p M : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hM : 0 < M)
    (hm : (∫⁻ z, ENNReal.ofReal (harrisLyapunov u (z - c)) ∂μ) ≤ ENNReal.ofReal M) :
    Integrable (fun z ↦ harrisLyapunov (u * p) (z - c)) μ ∧
      (∫ z, harrisLyapunov (u * p) (z - c) ∂μ) ≤ M ^ p := by
  let V := fun z : E ↦ harrisLyapunov u (z - c)
  have hv : Continuous V := by unfold V harrisLyapunov harrisRadius; fun_prop
  have h₀ (z : E) : 0 ≤ V z := Real.exp_nonneg _
  have hi : Integrable V μ :=
    ⟨hv.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ h₀)).2
      (hm.trans_lt ENNReal.ofReal_lt_top)⟩
  have hbound : (∫ z, V z ∂μ) ≤ M := by
    apply (ENNReal.ofReal_le_ofReal_iff hM.le).mp
    rwa [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h₀)]
  have hpow : Integrable (fun z ↦ V z ^ p) μ := by
    apply (hi.add (integrable_const (1 : ℝ))).mono'
      ((Real.continuous_rpow_const hp).comp hv).aestronglyMeasurable
    refine ae_of_all _ fun z ↦ ?_
    change ‖V z ^ p‖ ≤ V z + 1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (h₀ z) _)]
    rcases le_total (V z) 1 with h | h
    · exact (Real.rpow_le_one (h₀ z) h hp).trans (le_add_of_nonneg_left (h₀ z))
    · exact (Real.rpow_le_self_of_one_le h hp₁).trans (le_add_of_nonneg_right zero_le_one)
  have heq (z : E) : harrisLyapunov (u * p) (z - c) = V z ^ p := by
    unfold V harrisLyapunov
    rw [← Real.exp_mul, mul_right_comm u]
  simp_rw [heq]
  refine ⟨hpow, ?_⟩
  exact ((Real.concaveOn_rpow hp hp₁).le_map_integral
    (Real.continuous_rpow_const hp).continuousOn isClosed_Ici (ae_of_all _ h₀) hi hpow).trans
      (Real.rpow_le_rpow (integral_nonneg h₀) hbound hp)

/-- A single exponential moment with logarithm at most 2K gives a constant
squared moment for the weight at exponent u/K. -/
theorem ula_root_moment (μ : Measure E) [IsProbabilityMeasure μ] (c : E) (u K M : ℝ)
    (hK : 2 ≤ K) (hM : 0 < M) (hlog : M ≤ Real.exp (2 * K))
    (hm : (∫⁻ z, ENNReal.ofReal (harrisLyapunov u (z - c)) ∂μ) ≤ ENNReal.ofReal M) :
    (∫⁻ z, ENNReal.ofReal (harrisLyapunov (u / K) (z - c) ^ 2) ∂μ) ≤
      ENNReal.ofReal (Real.exp 4) := by
  have hK₀ : 0 < K := by linarith
  have hp : 0 ≤ 2 / K := by positivity
  obtain ⟨hi, hl⟩ := radial_jensen μ c u (2 / K) M hp ((div_le_one hK₀).mpr hK) hM hm
  simp_rw [harrisLyapunov_sq, show 2 * (u / K) = u * (2 / K) by ring]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply (hl.trans (Real.rpow_le_rpow hM.le hlog hp)).trans_eq
  rw [← Real.exp_mul, show 2 * K * (2 / K) = 4 by field_simp; ring]

/-- A radial drift over time at least 4K/k contracts the new weight by 1/48
with additive constant 15/2, independently of the original budget M. -/
theorem ula_root_drift (μ : Measure E) [IsProbabilityMeasure μ] (c : E) (u K M : ℝ)
    (hK : 2 ≤ K) (hM : 0 < M) (hlog : M ≤ Real.exp (2 * K))
    (k t : ℝ) (ht : 4 * K ≤ k * t) (x : E)
    (hm : (∫⁻ z, ENNReal.ofReal (harrisLyapunov u (z - c)) ∂μ) ≤
      ENNReal.ofReal (Real.exp (-k * t) * harrisLyapunov u (x - c) + M)) :
    Integrable (fun z ↦ harrisLyapunov (u / K) (z - c)) μ ∧
      (∫ z, harrisLyapunov (u / K) (z - c) ∂μ) ≤
        harrisLyapunov (u / K) (x - c) / 48 + 15 / 2 := by
  have hK₀ : 0 < K := by linarith
  have hp : 0 ≤ K⁻¹ := by positivity
  have hp₁ : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hv : 0 < harrisLyapunov u (x - c) := Real.exp_pos _
  obtain ⟨hi, hl⟩ := radial_jensen μ c u K⁻¹ _ hp hp₁
    (add_pos (mul_pos (Real.exp_pos _) hv) hM) hm
  rw [div_eq_mul_inv u K]
  refine ⟨hi, hl.trans ((Real.rpow_add_le_add_rpow
    (mul_pos (Real.exp_pos _) hv).le hM.le hp hp₁).trans (add_le_add ?_ ?_))⟩
  · have he : Real.exp (-k * t) ^ K⁻¹ ≤ 1 / 48 := by
      rw [← Real.exp_mul, neg_mul, neg_mul, Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      have hb : (4 : ℝ) ≤ k * t * K⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hK₀]
        exact ht
      apply le_trans _ (Real.exp_le_exp.mpr hb)
      rw [show (4 : ℝ) = (↑(4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have he₁ : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he₁ 4)
    rw [Real.mul_rpow (Real.exp_nonneg _) hv.le]
    apply (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hv.le _)).trans_eq
    unfold harrisLyapunov
    rw [← Real.exp_mul, mul_right_comm u]
    ring
  · apply (Real.rpow_le_rpow hM.le hlog hp).trans
    rw [← Real.exp_mul, mul_inv_cancel_right₀ hK₀.ne', show (2 : ℝ) = 1 + 1 by norm_num,
      Real.exp_add]
    nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1]

end ULA.Convex
