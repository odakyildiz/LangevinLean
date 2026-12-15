import UnadjustedLangevin.Convex.Coercivity
import UnadjustedLangevin.Convex.UniformBound
import ProximalLangevin.MeanFieldDrift

set_option linter.style.header false

/-! # A lower bound on elapsed ULA time from directional drift and mean displacement -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

private theorem ulaLawStep_directional_mean_le (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) {h b : ℝ} (hh : 0 ≤ h)
    (μ : Measure H) [IsProbabilityMeasure μ] (hμ : MemLp (fun x : H ↦ x) 2 μ)
    (v : H) (hb : ∀ x, -b ≤ ⟪v, gradient U x⟫) :
    (∫ x, ⟪v, x⟫ ∂ulaLawStep U h μ) ≤ (∫ x, ⟪v, x⟫ ∂μ) + h * b := by
  let φ := innerSL ℝ v
  let Q := stdGaussian H
  let F (p : H × H) := malaProposal U h p.1 p.2
  have hF : Measurable F := malaProposal_measurable U h L hLip
  have hφμ : Integrable φ μ := φ.integrable_comp (hμ.integrable (by norm_num))
  have hφQ : Integrable φ Q := φ.integrable_comp (IsGaussian.integrable_id (μ := Q))
  have : IsProbabilityMeasure (ulaLawStep U h μ) := by
    simpa using ulaLawStep_iterate_isProbability U L hLip h μ 1
  have hφF : Integrable (φ ∘ F) (μ.prod Q) := by
    apply Integrable.comp_measurable _ hF
    exact φ.integrable_comp ((ulaLawStep_memLp_two U L hLip h μ hμ).integrable (by norm_num))
  have hx : Integrable (fun p : H × H ↦ φ p.1 + h * b) (μ.prod Q) :=
    (hφμ.comp_fst Q).add (integrable_const _)
  have hz : Integrable (fun p : H × H ↦ Real.sqrt (2 * h) * φ p.2) (μ.prod Q) :=
    (hφQ.comp_snd μ).const_mul _
  change (∫ x, φ x ∂(μ.prod Q).map F) ≤ (∫ x, φ x ∂μ) + h * b
  rw [integral_map hF.aemeasurable φ.continuous.aestronglyMeasurable]
  calc
    _ ≤ ∫ p : H × H, (φ p.1 + h * b) + Real.sqrt (2 * h) * φ p.2 ∂μ.prod Q := by
      apply integral_mono hφF (hx.add hz)
      intro p
      change ⟪v, malaProposal U h p.1 p.2⟫ ≤ ⟪v, p.1⟫ + h * b + Real.sqrt (2 * h) * ⟪v, p.2⟫
      simp only [malaProposal, inner_add_right, inner_sub_right, real_inner_smul_right]
      nlinarith only [mul_le_mul_of_nonneg_left (hb p.1) hh]
    _ = _ := by
      have hmean : (∫ z, φ z ∂Q) = 0 := integral_strongDual_stdGaussian φ
      rw [integral_add hx hz, integral_add (hφμ.comp_fst Q) (integrable_const _),
        integral_const_mul (Real.sqrt (2 * h)), integral_fun_fst (μ := μ) (ν := Q) φ,
        integral_fun_snd (μ := μ) (ν := Q) φ, hmean]
      simp

/-- Along a direction with `⟪v, ∇U⟫ ≥ -b`, the ordinary Gaussian ULA
started at the origin has directional mean at most `b n h`, for every nonnegative step. -/
theorem ula_dirac_directional_mean_le (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) {h b : ℝ} (hh : 0 ≤ h)
    (v : H) (hb : ∀ x, -b ≤ ⟪v, gradient U x⟫) (n : ℕ) :
    MemLp (fun x : H ↦ x) 2 ((ulaLawStep U h)^[n] (Measure.dirac 0)) ∧
    (∫ x, ⟪v, x⟫ ∂((ulaLawStep U h)^[n] (Measure.dirac 0))) ≤ b * n * h := by
  induction n with
  | zero =>
    constructor
    · apply (integrable_norm_rpow_iff (p := 2) (by fun_prop) (by norm_num) (by norm_num)).mp
      exact integrable_dirac (by simp)
    · simp
  | succ n ih =>
    have := ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac 0) n
    rw [Function.iterate_succ_apply']
    constructor
    · exact ulaLawStep_memLp_two U L hLip h _ ih.1
    · apply (ulaLawStep_directional_mean_le U L hLip hh _ ih.1 v hb).trans
      calc
        _ ≤ b * n * h + h * b := add_le_add ih.2 le_rfl
        _ = _ := by push_cast; ring

/-- To achieve absolute Wasserstein accuracy from the origin, ULA must move its
directional mean to within the same accuracy of the target. This bound uses only
a lower bound on the directional gradient and the target's finite second moment. -/
theorem ula_time_lower_of_directional_mean (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) {h b ε : ℝ} (hh : 0 ≤ h)
    (v : H) (hv : ‖v‖ = 1) (hb : ∀ x, -b ≤ ⟪v, gradient U x⟫)
    (π : Measure H) [IsProbabilityMeasure π] (hπ : MemLp (fun x : H ↦ x) 2 π)
    (n : ℕ) (hAcc : wasserstein2Real ((ulaLawStep U h)^[n] (Measure.dirac 0)) π ≤ ε) :
    (∫ x, ⟪v, x⟫ ∂π) - ε ≤ b * n * h := by
  let μ := (ulaLawStep U h)^[n] (Measure.dirac (0 : H))
  have : IsProbabilityMeasure μ := ulaLawStep_iterate_isProbability U L hLip h _ n
  obtain ⟨hμ, hm⟩ := ula_dirac_directional_mean_le U L hLip hh v hb n
  have hφ : LipschitzWith 1 (fun x : H ↦ ⟪v, x⟫) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, ← inner_sub_right, dist_eq_norm, Real.norm_eq_abs, hv,
      NNReal.coe_one, one_mul] using
      abs_real_inner_le_norm v (x - y)
  have hW := ProximalLangevin.integral_lipschitz_wasserstein2 μ π hμ hπ hφ
  rw [Real.norm_eq_abs, NNReal.coe_one, one_mul] at hW
  have ht := (abs_le.mp (hW.trans hAcc)).1
  change -ε ≤ (∫ x, ⟪v, x⟫ ∂((ulaLawStep U h)^[n] (Measure.dirac 0))) - ∫ x, ⟪v, x⟫ ∂π at ht
  linarith only [ht, hm]

end ULA.Convex
