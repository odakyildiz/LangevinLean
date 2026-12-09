import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Multivariate

set_option linter.style.header false

/-!
# Gaussian bridge residuals

Split a Gaussian walk into its independent past and future increments.
Their isotropic covariance determines the covariance of the centered
bridge residual and makes that residual independent of the endpoint.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace ULA.Convex

variable {Ω H : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

private theorem gaussian_split_covariance (A B : Ω → H)
    (hA : HasGaussianLaw A P) (hB : HasGaussianLaw B P) (hIndependent : IndepFun A B P)
    {s t : ℝ}
    (hCovA : ∀ x y : H, cov[fun ω ↦ ⟪x, A ω⟫, fun ω ↦ ⟪y, A ω⟫; P] = s * ⟪x, y⟫)
    (hCovB : ∀ x y : H, cov[fun ω ↦ ⟪x, B ω⟫, fun ω ↦ ⟪y, B ω⟫; P] = t * ⟪x, y⟫)
    (a b c d : ℝ) (x y : H) :
    cov[fun ω ↦ ⟪x, a • A ω + b • B ω⟫, fun ω ↦ ⟪y, c • A ω + d • B ω⟫; P] =
      (a * c * s + b * d * t) * ⟪x, y⟫ := by
  have hAx : MemLp (fun ω ↦ ⟪x, A ω⟫) 2 P := hA.memLp_two.const_inner x
  have hAy : MemLp (fun ω ↦ ⟪y, A ω⟫) 2 P := hA.memLp_two.const_inner y
  have hBx : MemLp (fun ω ↦ ⟪x, B ω⟫) 2 P := hB.memLp_two.const_inner x
  have hBy : MemLp (fun ω ↦ ⟪y, B ω⟫) 2 P := hB.memLp_two.const_inner y
  have hAB : cov[fun ω ↦ ⟪x, A ω⟫, fun ω ↦ ⟪y, B ω⟫; P] = 0 :=
    (hIndependent.comp (innerSL ℝ x).continuous.measurable
      (innerSL ℝ y).continuous.measurable).covariance_eq_zero hAx hBy
  have hBA : cov[fun ω ↦ ⟪x, B ω⟫, fun ω ↦ ⟪y, A ω⟫; P] = 0 :=
    (hIndependent.symm.comp (innerSL ℝ x).continuous.measurable
      (innerSL ℝ y).continuous.measurable).covariance_eq_zero hBx hAy
  simp only [inner_add_right, real_inner_smul_right]
  change cov[(a • fun ω ↦ ⟪x, A ω⟫) + (b • fun ω ↦ ⟪x, B ω⟫),
    (c • fun ω ↦ ⟪y, A ω⟫) + (d • fun ω ↦ ⟪y, B ω⟫); P] = _
  rw [covariance_add_left (hAx.const_smul a) (hBx.const_smul b)
      ((hAy.const_smul c).add (hBy.const_smul d)),
    covariance_add_right (hAx.const_smul a) (hAy.const_smul c) (hBy.const_smul d),
    covariance_add_right (hBx.const_smul b) (hAy.const_smul c) (hBy.const_smul d)]
  simp only [covariance_smul_left, covariance_smul_right, hCovA, hCovB, hAB, hBA,
    mul_zero, add_zero, zero_add]
  ring

/-- The centered bridge residual, expressed through independent increments
before and after the observation time. -/
def gaussianBridgeResidual (A B : Ω → H) (s t : ℝ) (ω : Ω) : H :=
  (t / (s + t)) • A ω - (s / (s + t)) • B ω

omit [MeasurableSpace Ω] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
/-- Subtracting the proportional part of the endpoint gives the same
residual as the two-increment bridge representation. -/
theorem gaussianBridgeResidual_eq (A B : Ω → H) {s t : ℝ}
    (hTotal : s + t ≠ 0) (ω : Ω) :
    gaussianBridgeResidual A B s t ω = A ω - (s / (s + t)) • (A ω + B ω) := by
  have hScale : t / (s + t) = 1 - s / (s + t) := by
    field_simp
    ring
  rw [gaussianBridgeResidual, hScale, sub_smul, one_smul, smul_add, sub_sub]

/-- The Gaussian bridge residual is independent of the full increment of
the walk. The two input blocks have covariance multiples \(s\) and \(t\)
of the identity, including degenerate zero-length blocks. -/
theorem gaussian_bridge_residual_independent (A B : Ω → H)
    (hA : HasGaussianLaw A P) (hB : HasGaussianLaw B P) (hIndependent : IndepFun A B P)
    {s t : ℝ}
    (hCovA : ∀ x y : H, cov[fun ω ↦ ⟪x, A ω⟫, fun ω ↦ ⟪y, A ω⟫; P] = s * ⟪x, y⟫)
    (hCovB : ∀ x y : H, cov[fun ω ↦ ⟪x, B ω⟫, fun ω ↦ ⟪y, B ω⟫; P] = t * ⟪x, y⟫) :
    IndepFun (gaussianBridgeResidual A B s t) (fun ω ↦ A ω + B ω) P := by
  let fst := ContinuousLinearMap.fst ℝ H H
  let snd := ContinuousLinearMap.snd ℝ H H
  let transform : H × H →L[ℝ] H × H :=
    ((t / (s + t)) • fst - (s / (s + t)) • snd).prod (fst + snd)
  have hJoint : HasGaussianLaw
      (fun ω ↦ (gaussianBridgeResidual A B s t ω, A ω + B ω)) P :=
    (hIndependent.hasGaussianLaw hA hB).map_fun transform
  apply hJoint.indepFun_of_covariance_inner
  intro x y
  have hCov := gaussian_split_covariance P A B hA hB hIndependent hCovA hCovB
    (t / (s + t)) (-(s / (s + t))) 1 1 x y
  have hZero : t / (s + t) * 1 * s + -(s / (s + t)) * 1 * t = 0 := by ring
  simpa only [gaussianBridgeResidual, neg_smul, ← sub_eq_add_neg, one_smul, hZero, zero_mul]
    using hCov

/-- The bridge residual is isotropic with variance \(s\,t/(s+t)\)
in each unit direction. -/
theorem gaussian_bridge_residual_covariance (A B : Ω → H)
    (hA : HasGaussianLaw A P) (hB : HasGaussianLaw B P) (hIndependent : IndepFun A B P)
    {s t : ℝ} (hTotal : s + t ≠ 0)
    (hCovA : ∀ x y : H, cov[fun ω ↦ ⟪x, A ω⟫, fun ω ↦ ⟪y, A ω⟫; P] = s * ⟪x, y⟫)
    (hCovB : ∀ x y : H, cov[fun ω ↦ ⟪x, B ω⟫, fun ω ↦ ⟪y, B ω⟫; P] = t * ⟪x, y⟫)
    (x y : H) :
    cov[fun ω ↦ ⟪x, gaussianBridgeResidual A B s t ω⟫,
      fun ω ↦ ⟪y, gaussianBridgeResidual A B s t ω⟫; P] = (s * t / (s + t)) * ⟪x, y⟫ := by
  have hCov := gaussian_split_covariance P A B hA hB hIndependent hCovA hCovB
    (t / (s + t)) (-(s / (s + t))) (t / (s + t)) (-(s / (s + t))) x y
  have hVariance :
      t / (s + t) * (t / (s + t)) * s +
        -(s / (s + t)) * -(s / (s + t)) * t = s * t / (s + t) := by
    field_simp
    ring
  simpa only [gaussianBridgeResidual, neg_smul, ← sub_eq_add_neg, hVariance] using hCov

/-- The squared norm of the residual has expectation equal to the
dimension times its coordinate variance. -/
theorem gaussian_bridge_residual_second_moment [FiniteDimensional ℝ H]
    (A B : Ω → H) (hA : HasGaussianLaw A P) (hB : HasGaussianLaw B P)
    (hIndependent : IndepFun A B P) {s t : ℝ} (hTotal : s + t ≠ 0)
    (hMeanA : (∫ ω, A ω ∂P) = 0) (hMeanB : (∫ ω, B ω ∂P) = 0)
    (hCovA : ∀ x y : H, cov[fun ω ↦ ⟪x, A ω⟫, fun ω ↦ ⟪y, A ω⟫; P] = s * ⟪x, y⟫)
    (hCovB : ∀ x y : H, cov[fun ω ↦ ⟪x, B ω⟫, fun ω ↦ ⟪y, B ω⟫; P] = t * ⟪x, y⟫) :
    (∫ ω, ‖gaussianBridgeResidual A B s t ω‖ ^ 2 ∂P) =
      (Module.finrank ℝ H : ℝ) * (s * t / (s + t)) := by
  let R := gaussianBridgeResidual A B s t
  let e := stdOrthonormalBasis ℝ H
  have hR : MemLp R 2 P :=
    (hA.memLp_two.const_smul _).sub (hB.memLp_two.const_smul _)
  have hMean : (∫ ω, R ω ∂P) = 0 := by
    change (∫ ω, ((t / (s + t)) • A - (s / (s + t)) • B) ω ∂P) = _
    rw [integral_sub' (hA.integrable.smul _) (hB.integrable.smul _)]
    simp only [Pi.smul_apply, integral_smul, hMeanA, hMeanB, smul_zero, sub_self]
  have hCoordinateMean (i : Fin (Module.finrank ℝ H)) : (∫ ω, ⟪e i, R ω⟫ ∂P) = 0 := by
    rw [integral_inner (𝕜 := ℝ) (hR.integrable (by norm_num)), hMean, inner_zero_right]
  have hCoordinate (i : Fin (Module.finrank ℝ H)) :
      (∫ ω, ⟪e i, R ω⟫ ^ 2 ∂P) = s * t / (s + t) := by
    have hVar := gaussian_bridge_residual_covariance P A B hA hB hIndependent
      hTotal hCovA hCovB (e i) (e i)
    change cov[fun ω ↦ ⟪e i, R ω⟫, fun ω ↦ ⟪e i, R ω⟫; P] = _ at hVar
    have hMem : MemLp (fun ω ↦ ⟪e i, R ω⟫) 2 P := hR.const_inner (e i)
    rw [covariance_self, variance_eq_integral hMem.aemeasurable,
      hCoordinateMean, real_inner_self_eq_norm_sq, e.orthonormal.1 i,
      one_pow, mul_one] at hVar
    · simpa only [sub_zero] using hVar
    · exact hMem.aemeasurable
  change (∫ ω, ‖R ω‖ ^ 2 ∂P) = _
  simp_rw [← e.sum_sq_inner_right]
  rw [integral_finsetSum _ (fun i _ ↦ (hR.const_inner (𝕜 := ℝ) (e i)).integrable_sq)]
  simp only [hCoordinate, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Substituting the variances of the past and future Brownian blocks
gives the usual bridge variance at a grid point. -/
theorem gaussian_bridge_time_grid_variance (i m h : ℝ) (hm : 0 < m) (hh : 0 < h) :
    (2 * i * h) * (2 * (m - i) * h) / (2 * i * h + 2 * (m - i) * h) =
      2 * i * h * (1 - i / m) := by
  rw [show 2 * i * h + 2 * (m - i) * h = 2 * m * h by ring]
  field_simp [hm.ne', hh.ne']

end ULA.Convex
