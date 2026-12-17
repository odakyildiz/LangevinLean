import UnadjustedLangevin.Convex.StationaryBlock
import UnadjustedLangevin.Convex.GradientFourthMoment
import UnadjustedLangevin.Convex.Invariant

set_option linter.style.header false

/-! # Propagating the stationary quadrature over a relative mixing time -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Unweighted one-block error per unit step, at most order √d at fixed L. -/
def convexUlaUnweightedBlockConstant (d : ℕ) (L : ℝ≥0) : ℝ :=
  (1 + 2 * (L : ℝ)) * (4 * convexUlaGradientGridCap d L * Real.sqrt 2)

/-- A block started at the target needs only the fourth gradient moment;
choosing the constant radial weight removes all Lyapunov parameters. -/
theorem convex_ula_gibbs_unweighted_block_defect
    (U : E → ℝ) (L : ℝ≥0) (hU : Differentiable ℝ U) (hconv : ConvexOn ℝ univ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (m : ℕ) {h : ℝ} (hh : 0 < h) (hOne : h ≤ 1) (hStep : (L : ℝ) * h ≤ 2)
    (hTime : (m : ℝ) * h ≤ 2) :
    wasserstein2 ((ulaLawStep U h)^[m] (gibbsMeasure U)) (gibbsMeasure U) ≤
      ENNReal.ofReal (convexUlaUnweightedBlockConstant (Fintype.card ι) L * h) := by
  have := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have := ulaLawStep_iterate_isProbability U L hLip h (gibbsMeasure U) m
  obtain ⟨γ, hγ⟩ := convex_ula_gibbs_weighted_block_defect U L hU hconv hLip hZ m
    hh hOne hStep hTime 0 0 0 1 le_rfl zero_le_one (by simp [harrisLyapunov])
    (by simp [harrisLyapunov])
  let G := stationaryBrownianDriftConstant U L (gibbsMeasure U)
  have hG : 0 ≤ G := stationaryBrownianDriftConstant_nonneg ..
  let C := (1 + 2 * (L : ℝ)) * (4 * G * Real.sqrt 2) * h
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hc : (∫⁻ p : E × E, ENNReal.ofReal (‖p.1-p.2‖^2) ∂γ.joint) ≤ ENNReal.ofReal (C^2) := by
    simpa [C, G] using hγ
  apply (wasserstein2_le_couplingCost γ).trans
  rw [couplingCost, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (by fun_prop)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hc
  apply (ENNReal.rpow_le_rpow hc (by norm_num : (0 : ℝ) ≤ 1/2)).trans
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hC]
  apply ENNReal.ofReal_le_ofReal
  dsimp [C, convexUlaUnweightedBlockConstant]
  gcongr
  exact stationaryBrownianDriftConstant_le_gradient_grid_cap U L hconv hU hLip hZ

/-- Halving the distance to the numerical invariant law from a Gibbs start
in J blocks suffices for a stationary bias at most 2 J times the block error.
The relative halving estimate is an explicit hypothesis. -/
theorem convex_ula_bias_of_relative_halving
    (U : E → ℝ) (L : ℝ≥0) (hU : Differentiable ℝ U) (hconv : ConvexOn ℝ univ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (m J : ℕ) {h : ℝ} (hh : 0 < h) (hOne : h ≤ 1) (hStep : (L : ℝ) * h ≤ 2)
    (hTime : (m : ℝ) * h ≤ 2) (ν : Measure E) [IsProbabilityMeasure ν]
    (hfinite : wasserstein2 (gibbsMeasure U) ν ≠ ⊤)
    (hhalf : wasserstein2 ((ulaLawStep U h)^[m * J] (gibbsMeasure U)) ν ≤
      wasserstein2 (gibbsMeasure U) ν / 2) :
    wasserstein2Real (gibbsMeasure U) ν ≤
      2 * J * convexUlaUnweightedBlockConstant (Fintype.card ι) L * h := by
  have := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  let π := gibbsMeasure U
  let ρ := (ulaLawStep U h)^[m * J] π
  have : IsProbabilityMeasure ρ := ulaLawStep_iterate_isProbability U L hLip h π _
  let C := convexUlaUnweightedBlockConstant (Fintype.card ι) L
  have hC : 0 ≤ C := by
    dsimp [C, convexUlaUnweightedBlockConstant, convexUlaGradientGridCap]
    positivity
  have hblock := convex_ula_gibbs_unweighted_block_defect U L hU hconv hLip hZ m hh hOne hStep hTime
  have hdist := convex_ula_block_defect U L hconv hU hLip hh.le hStep π m J _ hblock
  change wasserstein2 ρ π ≤ (J : ℝ≥0∞) * ENNReal.ofReal (C * h) at hdist
  have htri := WassersteinMixing.wasserstein2_triangle π ρ ν
  rw [WassersteinMixing.wasserstein2_symm π ρ] at htri
  have hall := htri.trans (add_le_add hdist hhalf)
  have hf : (J : ℝ≥0∞) * ENNReal.ofReal (C * h) ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by simp)
  have hf' : wasserstein2 π ν / 2 ≠ ⊤ := ENNReal.div_ne_top hfinite (by norm_num)
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf, hf'⟩) hall
  rw [ENNReal.toReal_add hf hf', ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (mul_nonneg hC hh.le), ENNReal.toReal_div, ENNReal.toReal_ofNat] at he
  change (wasserstein2 π ν).toReal ≤ 2 * J * C * h
  linarith

end ULA.Convex
