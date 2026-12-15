import UnadjustedLangevin.Convex.LocalMixing
import UnadjustedLangevin.Convex.ShiftSmoothing
import UnadjustedLangevin.Convex.RelativeBias
import UnadjustedLangevin.Convex.DimensionConstants

set_option linter.style.header false

/-! # Local total variation mixing and accumulation of the stationary defect

The two estimates below apply over the same number of ULA steps. The first
controls how far a chain started at the Gibbs law has moved, the second the
distance between two ULA laws whose radial moments stay bounded. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

local notation:max "E" d:max => EuclideanSpace ℝ (Fin d)

private theorem blockConstant_le_power (d : ℕ) (L : ℝ≥0) {P : ℝ} (hP : 10000 ≤ P)
    (hd : (d : ℝ) ≤ P) (hLP : (L : ℝ) ≤ P) :
    convexUlaUnweightedBlockConstant d L ≤ P ^ 10 := by
  have hp : 0 < P := by linarith
  have hs : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hG := convex_gradient_grid_cap_le d L (by linarith : 10 ≤ P) hd hLP
  have hG₀ : 0 ≤ convexUlaGradientGridCap d L := by
    unfold convexUlaGradientGridCap
    positivity
  unfold convexUlaUnweightedBlockConstant
  calc
    _ ≤ (3 * P) * (4 * P ^ 7 * 2) := by
      have hl : 1 + 2 * (L : ℝ) ≤ 3 * P := by linarith
      gcongr
    _ = 24 * P ^ 8 := by ring
    _ ≤ P ^ 2 * P ^ 8 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = P ^ 10 := by ring

/-- Accumulated error for N unit-time blocks, starting from the Gibbs target. -/
theorem single_exp_gibbs_error (d : ℕ) [NeZero d] (U : E d → ℝ) (L : ℝ≥0)
    (hU : Differentiable ℝ U) (hconv : ConvexOn ℝ univ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    {P h : ℝ} (hP : 10000 ≤ P) (hd : (d : ℝ) ≤ P) (hLP : (L : ℝ) ≤ P)
    (hh : 0 < h) (hh₁ : h ≤ 1 / 2) (hhL : h * (L : ℝ) ≤ 1 / 2) (N : ℕ) :
    wasserstein2 ((ulaLawStep U h)^[convexUlaBlockLength h * N] (gibbsMeasure U))
      (gibbsMeasure U) ≤ ENNReal.ofReal ((N : ℝ) * (P ^ 10 * h)) := by
  have := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hs : (L : ℝ) * h ≤ 2 := by linarith
  have hone : h ≤ 1 := by linarith
  obtain ⟨_, _, ht⟩ := convex_ula_block_length_bounds hh hone
  have hb := convex_ula_gibbs_unweighted_block_defect U L hU hconv hLip hZ _ hh hone hs ht
  rw [Fintype.card_fin] at hb
  have hbd := hb.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (blockConstant_le_power d L hP hd hLP) hh.le))
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
  exact convex_ula_block_defect U L hconv hU hLip hh.le hs (gibbsMeasure U) _ N _ hbd

/-- Quantitative mixing of two ULA laws over j blocks of n steps. A block
takes at least 16 R² units of physical time, however small the step. -/
theorem convex_ula_local_mixing (d : ℕ) (U : E d → ℝ) (L : ℝ≥0)
    (hU : Differentiable ℝ U) (hconv : ConvexOn ℝ univ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h)
    (hstep : h * (L : ℝ) ≤ 1) (n j : ℕ) (hn : 0 < n)
    (μ ν : Measure (E d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : E d) {R b : ℝ} (hR : 1 ≤ R) (hb : 0 ≤ b)
    (htime : 16 * R ^ 2 ≤ (n : ℝ) * h)
    (hμ : ∀ i, radialExcess ((ulaLawStep U h)^[i] μ) c R ≤ ENNReal.ofReal b)
    (hν : ∀ i, radialExcess ((ulaLawStep U h)^[i] ν) c R ≤ ENNReal.ofReal b) :
    wasserstein2 ((ulaLawStep U h)^[n * j] μ) ((ulaLawStep U h)^[n * j] ν) ≤
      ENNReal.ofReal (Real.sqrt (4 * (R ^ 2 * ((7 / 8) ^ j + 16 * b) + b))) := by
  apply ula_local_mixing U L hLip h n j μ ν c hR hb hμ hν
  intro A hA x y hxy
  apply convex_ula_shift_smoothing U L hU hconv hLip hh hstep n hn x y _ hA
  nlinarith only [htime, pow_le_pow_left₀ (norm_nonneg _) hxy 2]

end ULA.Convex
