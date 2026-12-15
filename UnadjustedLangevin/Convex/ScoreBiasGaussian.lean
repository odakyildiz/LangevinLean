import UnadjustedLangevin.Convex.ScoreBiasLimit
import UnadjustedLangevin.Convex.DiagonalPrecision

set_option linter.style.header false

/-! # Exact first variation coefficient for every Gaussian precision

The A1 lower bound evaluated at the center of a positive definite quadratic
agrees with the leading coefficient of the stationary Wasserstein bias.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter WassersteinMixing
open scoped Topology RealInnerProductSpace

namespace ULA.Convex

open Diagonal

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private lemma score_coordinate_variance (i : Fin d) :
    (∫ z : E, z i ^ 2 ∂stdGaussian E) = 1 := by
  let e : E := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by
    simpa only [norm_one] using PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) i (1 : ℝ)
  have hr : ⇑(innerSL ℝ e) = (fun z : E ↦ z i) := by
    funext z
    simp [e, EuclideanSpace.inner_single_left]
  have hv := variance_dual_stdGaussian (innerSL ℝ e)
  rw [variance_eq_integral (by fun_prop), integral_strongDual_stdGaussian,
    innerSL_apply_norm, he, hr] at hv
  simpa using hv

variable [NeZero d]

private lemma score_diagonal_energy {α : Fin d → ℝ} (ha : ∀ i, 0 < α i) (c : E) :
    scoreEnergy (potential α c) = ∑ i, α i := by
  obtain ⟨_, _, ⟨L, _, hl⟩, _⟩ := admissible ha c
  have hg : Measurable (fun x ↦ ‖gradient (potential α c) x‖ ^ 2) :=
    ((hl.continuous.norm).pow 2).measurable
  have hm : MemLp id 2 (stdGaussian E) := IsGaussian.memLp_two_id
  have he (z : E) : ‖gradient (potential α c) (affine c (targetScale α) z)‖ ^ 2 =
      ∑ i, α i * z i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [potential_gradient]
    change (α i * (c i + (Real.sqrt (α i))⁻¹ * z i - c i)) ^ 2 = _
    rw [add_sub_cancel_left, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (ha i).le]
    field_simp [(ha i).ne']
  unfold scoreEnergy
  rw [gibbs_eq ha, law, integral_map (measurable_affine _ _).aemeasurable
    hg.aestronglyMeasurable]
  simp_rw [he]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, score_coordinate_variance, mul_one]
  · exact fun i _ ↦ (memLp_piLp_iff.mp hm i).integrable_sq.const_mul _

omit [NeZero d] in
private lemma score_rotated_energy {U : E → ℝ} (hU : A1 U) (R : E ≃ₗᵢ[ℝ] E) :
    scoreEnergy (U ∘ R) = scoreEnergy U := by
  obtain ⟨_, _, ⟨L, _, hl⟩, _⟩ := rotate_a1 hU R
  obtain ⟨_, hd, _, _⟩ := hU
  have hm : Measurable (fun x ↦ ‖gradient (U ∘ R) x‖ ^ 2) :=
    ((hl.continuous.norm).pow 2).measurable
  have hg : (gibbsMeasure U).map R.symm = gibbsMeasure (U ∘ R) := gibbsMeasure_map_isometry _ U
  have he (z : E) : gradient (U ∘ R) z = R.symm (gradient U (R z)) :=
    gradient_comp_isometry R.symm U hd z
  unfold scoreEnergy
  rw [← hg, integral_map R.symm.continuous.measurable.aemeasurable hm.aestronglyMeasurable]
  simp only [he, LinearIsometryEquiv.norm_map, R.apply_symm_apply]

variable {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}

open Gaussian

/-- For any positive definite precision, the target gradient energy is its trace. -/
theorem scoreEnergy_quadratic (hs : H.IsSymmetric)
    (hp : ∀ z, z ≠ 0 → 0 < ⟪H z, z⟫) (c : E) :
    scoreEnergy (quadratic H c) = LinearMap.trace ℝ E H := by
  have ha := precision_pos hs hp
  rw [quadratic_eq hs, score_rotated_energy (admissible ha _), score_diagonal_energy ha]
  simpa [precision] using (hs.trace_eq_sum_eigenvalues finrank_euclideanSpace_fin).symm

private lemma score_quadratic_radial (hs : H.IsSymmetric)
    (hp : ∀ z, z ≠ 0 → 0 < ⟪H z, z⟫) (c y : E) :
    ⟪gradient (quadratic H c) y, y - c⟫ = 2 * (quadratic H c y - quadratic H c c) := by
  let R := axes hs
  let V := potential (precision hs) (R c)
  obtain ⟨_, hd, _, _⟩ := admissible (precision_pos hs hp) (R c)
  have hg : gradient (V ∘ R) y = R.symm (gradient V (R y)) :=
    gradient_comp_isometry R.symm V hd y
  rw [quadratic_eq hs]
  change ⟪gradient (V ∘ R) y, y - c⟫ = 2 * (V (R y) - V (R c))
  rw [hg, ← R.inner_map_map, R.apply_symm_apply, map_sub, PiLp.inner_apply]
  simp only [V, potential_gradient, PiLp.sub_apply, Real.inner_apply, potential, sub_self,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero,
    sub_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The general first variation lower coefficient equals the exact Gaussian constant. -/
theorem scoreFirstSlope_gaussian (hs : H.IsSymmetric)
    (hp : ∀ z, z ≠ 0 → 0 < ⟪H z, z⟫) (c : E) :
    scoreFirstSlope (quadratic H c) c = Real.sqrt (LinearMap.trace ℝ E H) / 4 := by
  rw [(quadratic_a1 hs hp c).scoreFirstSlope_quadratic c (score_quadratic_radial hs hp c),
    scoreEnergy_quadratic hs hp]

/-- Equality in the first variation bound for all positive definite Gaussians. -/
theorem scoreFirstSlope_attained (hs : H.IsSymmetric)
    (hp : ∀ z, z ≠ 0 → 0 < ⟪H z, z⟫) (c : E) :
    Tendsto (fun h : ℝ ↦ wasserstein2Real (stationary hs c h)
      (gibbsMeasure (quadratic H c)) / h) (𝓝[>] 0)
      (𝓝 (scoreFirstSlope (quadratic H c) c)) := by
  rw [scoreFirstSlope_gaussian hs hp]
  exact Gaussian.bias_limit hs hp c

end ULA.Convex
