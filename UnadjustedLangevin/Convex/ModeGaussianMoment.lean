import UnadjustedLangevin.Convex.ModePotential
import UnadjustedLangevin.Convex.ModeMarginal
import UnadjustedLangevin.Convex.ModeFibreMoment

set_option linter.style.header false

/-! # Gaussian second moments in the tapered Gibbs target -/

noncomputable section

open MeasureTheory Set Real
open scoped NNReal ENNReal

namespace ULA.Convex

/-- A Gaussian coordinate of a slice has second moment one after normalization. -/
private theorem mode_slice_gaussian_sq (k : ℕ) (i : Fin k) (t : ℝ) :
    (∫ v, taperedSlice k t v * (v (.inr i))^2) = ∫ v, taperedSlice k t v := by
  have hp : 0 < ∫ y : ℝ, exp (-(1 / 2) * y^2) := by rw [integral_gaussian]; positivity
  have h := integral_product_density_coordinate (taperedCoordinateDensity (k := k) (t/k))
    (.inr i) (exp (-axialHinge (-t) - axialHinge t / 16 - 2 * axialHinge (t-k)))
    (fun y ↦ y ^ 2) hp.ne'
  simpa only [taperedSlice, taperedCoordinateDensity, integral_gaussian_density_sq,
    div_self hp.ne', mul_one] using h

/-- All single-coordinate squares are integrable under the tapered Gibbs law. -/
theorem modePotential_coordinate_sq_integrable (k : ℕ) (j : Option (Fin k ⊕ Fin k)) :
    Integrable (fun x : ModeSpace k ↦ x j ^ 2) (gibbsMeasure (modePotential k)) := by
  have hlp : MemLp (fun x : ModeSpace k ↦ x) 2 (gibbsMeasure (modePotential k)) :=
    convex_gibbs_memLp_id (modePotential k) (modePotential_differentiable k).continuous
      (modePotential_convex k) (modePotential_partition_finite k) 2 (by norm_num)
  have hq : MemLp (fun x : ModeSpace k ↦ x j) 2 (gibbsMeasure (modePotential k)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hlp
  exact hq.integrable_sq

/-- Each Gaussian coordinate has second moment one under the actual Gibbs law. -/
theorem modePotential_gaussian_coordinate_second_moment {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (∫ x : ModeSpace k, x (some (.inr i)) ^ 2 ∂gibbsMeasure (modePotential k)) = 1 := by
  have hU := modePotential_differentiable k
  have hf := (tapered_weighted_integrable_iff hk hU.continuous.measurable
    (modePotential_factorization k)).mp (modePotential_coordinate_sq_integrable k (some (.inr i)))
  have h := (integral_gibbs_tapered_test hk hU (modePotential_factorization k) _ hf).2
  rw [h]
  simp only [axisCoordinates_some, mode_slice_gaussian_sq, taperedSlice_integral,
    integral_const_mul, div_self (mul_pos (coordIntegralConst_pos k)
      (taperedAxialWeight_mass_pos hk)).ne']

/-- The total Gaussian second moment of the actual Gibbs law is `k`. -/
theorem modePotential_gaussian_second_moment {k : ℕ} (hk : 1 ≤ k) :
    (∫ x, ∑ i : Fin k, (x : ModeSpace k) (some (.inr i)) ^ 2 ∂gibbsMeasure (modePotential k)) =
      (k : ℝ) := by
  rw [integral_finsetSum _ (fun i _ ↦ modePotential_coordinate_sq_integrable k (some (.inr i)))]
  simp only [modePotential_gaussian_coordinate_second_moment hk, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

end ULA.Convex
