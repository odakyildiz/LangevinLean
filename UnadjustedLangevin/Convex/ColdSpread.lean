import UnadjustedLangevin.Convex.ColdStay
import UnadjustedLangevin.Convex.LowerBias
import UnadjustedLangevin.GibbsScore
import UnadjustedLangevin.Projection
import Mathlib.Analysis.Convex.Integral

set_option linter.style.header false

/-! # Minimum elapsed time to build up the variance of a cold chain

The centered Gibbs score and the dilation identity give a lower bound on
the second moment around every point, including the noiseless Euler iterate.
From a deterministic start, each step contributes at most 2hd to the
second moment about that iterate. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem cold_center_of_mgf {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} {C : ℝ≥0}
    (h : HasSubgaussianMGF f C μ) : (∫ z, f z ∂μ) = 0 := by
  let m := ∫ z, f z ∂μ
  let t := m / ((C : ℝ) + 1)
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (ae_of_all μ fun _ ↦ mem_univ _) (h.integrable.const_mul t)
    (h.integrable_exp_mul t)
  have hb := Real.exp_le_exp.mp (hj.trans (h.mgf_le t))
  rw [integral_const_mul] at hb
  change t * m ≤ (C : ℝ) * t ^ 2 / 2 at hb
  have ht : t * ((C : ℝ) + 1) = m := div_mul_cancel₀ _ (by positivity)
  have hz : t = 0 := by
    rw [← ht] at hb
    nlinarith only [hb, mul_nonneg C.coe_nonneg (sq_nonneg t), sq_nonneg t]
  exact ht.symm.trans (by rw [hz, zero_mul])

/-- Every center has Gibbs mean squared distance at least d/L. -/
theorem convex_gibbs_spread (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (y : E) :
    (Module.finrank ℝ E : ℝ) / (L : ℝ) ≤ (∫ z, ‖z - y‖ ^ 2 ∂gibbsMeasure U) := by
  let π := gibbsMeasure U
  have : IsProbabilityMeasure π := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  obtain ⟨c, hmin⟩ := convex_gibbs_exists_minimizer U hU.continuous hconv hZ
  have hm : IsMinOn U univ c := fun z _ ↦ hmin z
  have hcrit : gradient U c = 0 := by
    rw [gradient, hm.isLocalMin Filter.univ_mem |>.fderiv_eq_zero, map_zero]
  have hg : MemLp (gradient U) 2 π := memLp_gradient_gibbsMeasure U L hU hLip hZ
  have hs (a : E) : MemLp (fun z ↦ z - a) 2 π :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (convex_gibbs_integrable_norm_pow U hU.continuous hconv hZ a 2)
  have hi (a : E) : Integrable (fun z ↦ ⟪gradient U z, z - a⟫) π := by
    have hc : Continuous (fun z ↦ ⟪gradient U z, z - a⟫) :=
      hLip.continuous.inner (continuous_id.sub continuous_const)
    refine (hg.norm.integrable_mul (hs a).norm).mono' hc.aestronglyMeasurable ?_
    exact ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm ..
  have he : (∫ z, ⟪gradient U z, z - y⟫ ∂π) = (Module.finrank ℝ E : ℝ) := by
    have hc := gibbs_score_subgaussian U L hU hLip hZ (c - y)
    have hz := cold_center_of_mgf (μ := π) hc
    rw [← convex_gibbs_integral_radial_score U L hconv hU hLip hZ c hcrit]
    change _ = (∫ z, ⟪gradient U z, z - c⟫ ∂π)
    rw [← add_zero (∫ z, ⟪gradient U z, z - c⟫ ∂π), ← hz,
      ← integral_add (hi c) hc.integrable]
    apply integral_congr_ae
    exact ae_of_all _ fun z ↦ by dsimp; rw [← inner_add_right, sub_add_sub_cancel]
  have hsq := hg.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hy := (hs y).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hp (z : E) : 2 * (L : ℝ) * ⟪gradient U z, z - y⟫ ≤
      ‖gradient U z‖ ^ 2 + (L : ℝ) ^ 2 * ‖z - y‖ ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (real_inner_le_norm (gradient U z) (z-y)) hL.le,
      sq_nonneg (‖gradient U z‖ - (L : ℝ) * ‖z - y‖)]
  have hj := integral_mono ((hi y).const_mul _) (hsq.add (hy.const_mul _)) hp
  simp only [Pi.add_apply, integral_const_mul, he, integral_add hsq (hy.const_mul _)] at hj
  have hg2 := integral_norm_sq_gradient_gibbs_le U L hU hLip hZ
  change (∫ z, ‖gradient U z‖ ^ 2 ∂π) ≤ _ at hg2
  apply (div_le_iff₀ hL).mpr
  apply (mul_le_mul_iff_right₀ hL).mp
  change _ ≤ (L : ℝ) * ((∫ z, ‖z - y‖ ^ 2 ∂π) * (L : ℝ))
  linarith only [hj, hg2]

/-- An iterate within ε must already have spent enough time spreading
the point mass. No lower curvature bound or stationarity is used. -/
theorem convex_ula_cold_spread [Nonempty ι] (U : E → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (x : E)
    {h ε : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1) (hε : 0 < ε) (N : ℕ)
    (hacc : wasserstein2 ((ulaLawStep U h)^[N] (Measure.dirac x)) (gibbsMeasure U) ≤
      ENNReal.ofReal ε) :
    let d := (Module.finrank ℝ E : ℝ)
    ε ≤ Real.sqrt (d / (L : ℝ)) → (Real.sqrt (d / (L : ℝ)) - ε) ^ 2 / (2 * d) ≤ (N : ℝ) * h := by
  intro d hsmall
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  let μ := (ulaLawStep U h)^[N] (Measure.dirac x)
  let π := gibbsMeasure U
  let T := ContinuousLinearMap.id ℝ E
  obtain ⟨y, hm, _, hM⟩ := cold_tracking U L hconv hU hLip hh hstep x x N
  rw [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hM
  have hp : MemLp (fun z ↦ z - y) 2 π :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (convex_gibbs_integrable_norm_pow U hU.continuous hconv hZ y 2)
  have hw : wasserstein2 π μ ≤ ENNReal.ofReal ε := by
    rw [WassersteinMixing.wasserstein2_symm]
    exact hacc
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw
  have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top hw
  rw [ENNReal.toReal_ofReal hε.le] at hl
  let r := Real.sqrt (2 * (N * h) * d)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hc := Hilbert.projectedRMS_le_of_secondMoment μ T y r hr hm
    (hM.trans (Real.sq_sqrt (by positivity : 0 ≤ 2 * (N * h) * d)).ge)
  have hu := Hilbert.projectedRMSReal_le_wasserstein2Real_add T
    ContinuousLinearMap.norm_id_le y r hr hf hc
  rw [Hilbert.projectedRMSReal_eq_sqrt_integral π T y hp.eLpNorm_ne_top] at hu
  have hbound : Real.sqrt (d / (L : ℝ)) ≤ ε + r :=
    (Real.sqrt_le_sqrt (convex_gibbs_spread U L hL hconv hU hLip hZ y)).trans
      (hu.trans (add_le_add_left hl _))
  apply (div_le_iff₀ (by positivity)).mpr
  have ht : Real.sqrt (d / (L : ℝ)) - ε ≤ r := by linarith only [hbound]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hsmall) ht 2).trans_eq ?_
  unfold r
  rw [Real.sq_sqrt (by positivity)]
  ring

end ULA.Convex
