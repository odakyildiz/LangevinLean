import UnadjustedLangevin.Convex.DiagonalData
import UnadjustedLangevin.Convex.ColdIsotropicUpper
import UnadjustedLangevin.MALAInvariance
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

set_option linter.style.header false

/-! # Gaussian pushforwards and diagonal targets -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace ULA.Convex.Diagonal

variable {d : ℕ} {α : Fin d → ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Coordinatewise scaling in Euclidean space. -/
def scale (a : Fin d → ℝ) : E →ₗ[ℝ] E where
  toFun z := WithLp.toLp 2 fun i ↦ a i * z i
  map_add' x y := by
    ext i
    exact mul_add _ _ _
  map_smul' t x := by
    ext i
    exact mul_left_comm _ _ _

@[simp] lemma scale_apply (a : Fin d → ℝ) (z : E) (i : Fin d) :
    scale a z i = a i * z i := rfl

lemma measurable_scale (a : Fin d → ℝ) : Measurable (scale a) :=
  (scale a).continuous_of_finiteDimensional.measurable

def affine (c : E) (a : Fin d → ℝ) (z : E) := c + scale a z

lemma measurable_affine (c : E) (a : Fin d → ℝ) : Measurable (affine c a) :=
  measurable_const.add (measurable_scale _)

/-- Gaussian law with independent coordinates, allowing zero standard deviations. -/
def law (c : E) (a : Fin d → ℝ) := (stdGaussian E).map (affine c a)

instance law_probability (c : E) (a : Fin d → ℝ) : IsProbabilityMeasure (law c a) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_affine c a).aemeasurable).mpr inferInstance

def targetScale (α : Fin d → ℝ) := fun i ↦ (Real.sqrt (α i))⁻¹

private lemma map_volume (ha : ∀ i, 0 < α i) (c : E) :
    ∃ t : ℝ≥0∞, (volume : Measure E).map (affine c (targetScale α)) = t • volume := by
  let D := scale (targetScale α)
  have hsurj : Function.Surjective D := by
    intro x
    refine ⟨WithLp.toLp 2 (fun i ↦ Real.sqrt (α i) * x i), ?_⟩
    ext i
    exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (ha i)).ne' (x i)
  obtain ⟨t, _, ht⟩ := D.exists_map_addHaar_eq_smul_addHaar volume volume hsurj
  have hm : Measurable D := measurable_scale _
  have hc : Measurable (fun z : E ↦ c + z) := by fun_prop
  refine ⟨t, ?_⟩
  change (volume : Measure E).map ((fun z ↦ c + z) ∘ D) = _
  rw [← Measure.map_map hc hm, ht, Measure.map_smul _ hc.aemeasurable, map_add_left_eq_self]

private lemma pullback_weight (ha : ∀ i, 0 < α i) (c : E) :
    gibbsWeight (displacedFlatPotential 1 (0 : E)) =
      gibbsWeight (potential α c) ∘ affine c (targetScale α) := by
  have he (z : E) : displacedFlatPotential 1 0 z =
      potential α c (affine c (targetScale α) z) := by
    unfold displacedFlatPotential potential
    rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change _ = α i / 2 * (c i + (Real.sqrt (α i))⁻¹ * z i - c i) ^ 2
    rw [add_sub_cancel_left, mul_pow, inv_pow, Real.sq_sqrt (ha i).le]
    have hp := ha i
    field_simp
  funext z
  simp only [Function.comp_apply, gibbsWeight, he]

/-- The target Gibbs law equals the diagonal image of the standard Gaussian. -/
theorem gibbs_eq [NeZero d] (ha : ∀ i, 0 < α i) (c : E) :
    gibbsMeasure (potential α c) = law c (targetScale α) := by
  let U := potential α c
  let V := displacedFlatPotential 1 (0 : E)
  let F := affine c (targetScale α)
  obtain ⟨_, hd, _, hZ⟩ := admissible ha c
  have h₀ : gibbsPartition U ≠ 0 := (gibbsPartition_pos U hd).ne'
  have hw : Measurable (gibbsWeight U) := by
    unfold gibbsWeight
    exact (Real.continuous_exp.comp hd.continuous.neg).measurable.ennreal_ofReal
  have hF : Measurable F := measurable_affine _ _
  have hG : gibbsMeasure V = stdGaussian E := by
    simpa using displaced_flat_gibbs (0 : E) (α := 1) zero_lt_one
  obtain ⟨t, ht⟩ := map_volume ha c
  let s := (gibbsPartition V)⁻¹ * t
  have he : law c (targetScale α) = s • volume.withDensity (gibbsWeight U) := by
    change (stdGaussian E).map F = _
    have hw' : gibbsWeight V = gibbsWeight U ∘ F := pullback_weight ha c
    change (volume : Measure E).map F = _ at ht
    rw [← hG, gibbsMeasure, Measure.map_smul _ hF.aemeasurable, hw',
      map_weighted_comp _ _ hF _ hw, ht, withDensity_smul_measure, smul_smul]
  have hmass := congrArg (fun μ : Measure E ↦ μ univ) he
  simp only [measure_univ, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hmass
  change 1 = s * gibbsPartition U at hmass
  have hs : (gibbsPartition U)⁻¹ = s := by
    calc
      _ = (s * gibbsPartition U) * (gibbsPartition U)⁻¹ := by rw [← hmass, one_mul]
      _ = s := by rw [mul_assoc, ENNReal.mul_inv_cancel h₀ hZ, mul_one]
  change gibbsMeasure U = _
  rw [he, gibbsMeasure, hs]

end ULA.Convex.Diagonal
