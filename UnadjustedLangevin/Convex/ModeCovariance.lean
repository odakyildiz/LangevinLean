import UnadjustedLangevin.Convex.ModeGaussianMoment
import Mathlib.Probability.Moments.Variance

set_option linter.style.header false

/-! # Covariance of the tapered Gibbs law

Coordinate reflections annihilate off-diagonal covariances. Conditional
second moments of the transverse coordinates depend quadratically on the
axial displacement divided by the dimension.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

private abbrev Coord (k : ℕ) := Option (Fin k ⊕ Fin k)
private abbrev μ (k : ℕ) := gibbsMeasure (modePotential k)

private def reflectCoord {k : ℕ} (j : Fin k ⊕ Fin k) : ModeSpace k ≃ₗᵢ[ℝ] ModeSpace k :=
  LinearIsometryEquiv.piLpCongrRight 2 fun (i : Coord k) ↦
    if i = some j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

private lemma reflectCoord_apply {k : ℕ} (j : Fin k ⊕ Fin k) (x : ModeSpace k) (i : Coord k) :
    reflectCoord j x i = if i = some j then -x i else x i := by
  by_cases hi : i = some j <;> simp [reflectCoord, LinearIsometryEquiv.piLpCongrRight_apply, hi]

private lemma modePotential_reflect {k : ℕ} (j : Fin k ⊕ Fin k) (x : ModeSpace k) :
    modePotential k (reflectCoord j x) = modePotential k x := by
  simp only [modePotential_apply, reflectCoord_apply, reduceCtorEq, ↓reduceIte,
    ← Finset.sum_add_distrib]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp [add_comm]
  · apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp

private lemma integral_reflect {k : ℕ} (j : Fin k ⊕ Fin k) (f : ModeSpace k → ℝ) :
    (∫ x, f (reflectCoord j x) ∂μ k) = ∫ x, f x ∂μ k := by
  rw [integral_gibbs_eq_weighted _ (modePotential_differentiable k),
    integral_gibbs_eq_weighted _ (modePotential_differentiable k)]
  congr 1
  have hh := (reflectCoord j).measurePreserving.integral_comp
    (reflectCoord j).toHomeomorph.measurableEmbedding
    (fun x : ModeSpace k ↦ exp (-modePotential k x) * f x)
  simpa only [modePotential_reflect] using hh

private lemma coord_cov_offdiag {k : ℕ} {i j : Coord k} (hij : i ≠ j) :
    covariance (fun x : ModeSpace k ↦ x i) (fun x ↦ x j) (μ k) = 0 := by
  have hone (a : Fin k ⊕ Fin k) (b : Coord k) (h : b ≠ some a) :
      covariance (fun x : ModeSpace k ↦ x (some a)) (fun x ↦ x b) (μ k) = 0 := by
    have hm := integral_reflect a (fun x ↦ x (some a))
    simp only [reflectCoord_apply, ite_true, integral_neg] at hm
    have hz : (∫ x : ModeSpace k, x (some a) ∂μ k) = 0 := by linarith
    rw [covariance, hz]
    simp only [sub_zero]
    have hh := integral_reflect a (fun x ↦ x (some a) * (x b - ∫ y : ModeSpace k, y b ∂μ k))
    simp only [reflectCoord_apply, ite_true, ite_eq_right h, neg_mul, integral_neg] at hh
    linarith
  cases i with
  | some a => exact hone a j hij.symm
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some a => rw [covariance_comm]; exact hone a none (by simp)

private theorem mode_coord_memLp (k : ℕ) (i : Coord k) :
    MemLp (fun x : ModeSpace k ↦ x i) 2 (μ k) :=
  (memLp_two_iff_integrable_sq ((EuclideanSpace.proj i).continuous.aestronglyMeasurable)).mpr
    (modePotential_coordinate_sq_integrable k i)

private lemma transverse_envelope (k : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    (1 + |t / k|)^2 + 2*(1 + |t / k|) + 2 ≤ 13 + 4 * (t - k)^2 := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hp : 0 < (k : ℝ) := by linarith
  have hab : |t/k| ≤ 1 + |t-k| := by
    rw [abs_div, abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    have hb := abs_sub_le t (k:ℝ) 0
    simp only [sub_zero, abs_of_nonneg hp.le] at hb
    nlinarith [mul_le_mul_of_nonneg_left hk' (abs_nonneg (t-k))]
  have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hab
  nlinarith only [hsq, hab, sq_nonneg (|t-k| - 1), sq_abs (t-k)]

private lemma mode_second_transverse {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (∫ x : ModeSpace k, x (some (.inl i)) ^ 2 ∂μ k) ≤ 13 + 4 * (2048 * exp 4) := by
  let P (t : ℝ) := 13 + 4 * (t - k) ^ 2
  have fac := modePotential_factorization k
  have hU := modePotential_differentiable k
  have : IsProbabilityMeasure (μ k) := isProbabilityMeasure_gibbs_of_finite_partition _
    hU.continuous (modePotential_partition_finite k)
  have hshift := (mode_coord_memLp k none).sub (memLp_const (p := 2) (k : ℝ))
  have hs : Integrable (fun x : ModeSpace k ↦ (x none - k) ^ 2) (μ k) :=
    memLp_two_iff_integrable_sq hshift.aestronglyMeasurable |>.mp hshift
  have hP : Integrable (fun x : ModeSpace k ↦ P (x none)) (μ k) :=
    (integrable_const 13).add (hs.const_mul 4)
  have hy := mode_coord_memLp k (some (.inl i))
  have hi : Integrable (fun x : ModeSpace k ↦ x (some (.inl i)) ^ 2) (μ k) :=
    (memLp_two_iff_integrable_sq hy.aestronglyMeasurable).mp hy
  have hb := integral_gibbs_tapered_test hk hU fac (fun x ↦ x (some (.inl i))^2)
    ((tapered_weighted_integrable_iff hk hU.continuous.measurable fac).mp hi)
  have hc := integral_gibbs_tapered_test hk hU fac (fun x ↦ P (x none))
    ((tapered_weighted_integrable_iff hk hU.continuous.measurable fac).mp hP)
  have hle : (∫ x : ModeSpace k, x (some (.inl i)) ^ 2 ∂μ k) ≤ ∫ x, P (x none) ∂μ k := by
    rw [hb.2, hc.2]
    apply div_le_div_of_nonneg_right _ (mul_pos (coordIntegralConst_pos k)
      (taperedAxialWeight_mass_pos hk)).le
    apply integral_mono hb.1 hc.1
    intro t
    simp only [axisCoordinates_none, axisCoordinates_some, integral_mul_const]
    have hm := (axialFibreDensity_mass_and_mean (t/k)).2.1
    have hh := integral_product_density_coordinate (taperedCoordinateDensity (k := k) (t/k))
      (.inl i) (exp (-axialHinge (-t) - axialHinge t / 16 - 2 * axialHinge (t-k)))
      (fun y ↦ y^2) hm.ne'
    change (∫ v, taperedSlice k t v * v (.inl i) ^ 2) = (∫ v, taperedSlice k t v) *
      ((∫ y, axialFibreDensity (t/k) y * y^2) / ∫ y, axialFibreDensity (t/k) y) at hh
    rw [hh]
    apply mul_le_mul_of_nonneg_left _ (integral_nonneg (taperedSlice_nonneg k t))
    simpa only [mul_comm (axialFibreDensity _ _) _] using
      (axialFibreDensity_secondMoment_le (t/k)).trans (transverse_envelope k hk t)
  have hax := (tapered_gibbs_axial_moments hk hU fac).2
  dsimp only [P] at hle
  rw [integral_add (integrable_const _) (hs.const_mul _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hle
  linarith

/-- A uniform covariance-operator bound for the joint tapered Gibbs law. -/
theorem modePotential_variance_inner_le {k : ℕ} (hk : 1 ≤ k) (v : ModeSpace k) :
    variance (fun x ↦ ⟪v, x⟫) (gibbsMeasure (modePotential k)) ≤
      (13 + 4 * (2048 * exp 4)) * ‖v‖ ^ 2 := by
  let K := 13 + 4 * (2048 * exp 4)
  let X (i : Coord k) (x : ModeSpace k) := x i
  let Y (i : Coord k) (x : ModeSpace k) := v i * X i x
  have hU := modePotential_differentiable k
  have : IsProbabilityMeasure (μ k) := isProbabilityMeasure_gibbs_of_finite_partition _
    hU.continuous (modePotential_partition_finite k)
  have hy (i) : MemLp (Y i) 2 (μ k) := (mode_coord_memLp k i).const_mul _
  have hdiag (i : Coord k) : variance (X i) (μ k) ≤ K := by
    cases i with
    | none =>
      have h0 := (mode_coord_memLp k none).aestronglyMeasurable
      have hh := variance_le_expectation_sq (h0.sub aestronglyMeasurable_const
        (g := fun _ : ModeSpace k ↦ (k : ℝ)))
      change variance (fun x : ModeSpace k ↦ x none - k) (μ k) ≤
        ∫ x : ModeSpace k, (x none - k)^2 ∂μ k at hh
      rw [variance_sub_const h0] at hh
      have ha := (tapered_gibbs_axial_moments hk hU (modePotential_factorization k)).2
      dsimp only [K, X]
      linarith [exp_pos (4 : ℝ)]
    | some j =>
      have hh := variance_le_expectation_sq (mode_coord_memLp k (some j)).aestronglyMeasurable
      cases j with
      | inl j => exact hh.trans (mode_second_transverse hk j)
      | inr j =>
        change _ ≤ ∫ x : ModeSpace k, x (some (.inr j)) ^ 2 ∂μ k at hh
        rw [modePotential_gaussian_coordinate_second_moment hk] at hh
        exact hh.trans (by dsimp [K]; linarith [exp_pos (4 : ℝ)])
  have hi : (fun x ↦ ⟪v, x⟫) = fun x ↦ ∑ i, Y i x := by
    ext x
    simp [Y, X, PiLp.inner_apply, mul_comm]
  rw [hi, variance_fun_sum hy]
  calc
    _ = ∑ i, variance (Y i) (μ k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · exact covariance_self (hy i).aemeasurable
      · intro j _ hj
        simp only [Y, covariance_const_mul_left, covariance_const_mul_right,
          X, coord_cov_offdiag hj.symm, mul_zero]
      · simp
    _ ≤ ∑ i, (v i)^2 * K := by
      apply Finset.sum_le_sum
      intro i _
      rw [show variance (Y i) (μ k) = (v i)^2 * variance (X i) (μ k) from
        variance_const_mul _ _ _]
      exact mul_le_mul_of_nonneg_left (hdiag i) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq, mul_comm]

end ULA.Convex
