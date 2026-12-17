import UnadjustedLangevin.Convex.ModePotential
import UnadjustedLangevin.Convex.ModeDistance
import UnadjustedLangevin.Convex.LowerBias
import UnadjustedLangevin.Generator
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Reduction of the tapered Gibbs integrals to their axial marginal -/

noncomputable section

open MeasureTheory Set Real

namespace ULA.Convex

/-- Density for one transverse or independent Gaussian coordinate. -/
def taperedCoordinateDensity {k : ℕ} (s : ℝ) : Fin k ⊕ Fin k → ℝ → ℝ
  | .inl _, y => exp (-axialHinge (y - s) - axialHinge (-y - s))
  | .inr _, z => exp (-(1/2) * z ^ 2)

private lemma transverse_integrable (s : ℝ) :
    Integrable (fun y => exp (-axialHinge (y - s) - axialHinge (-y - s))) := by
  have h : Integrable (fun y : ℝ => exp (-(|y| / 8))) := by
    simpa using axialEnvelope_integrable 0 0
  refine (h.const_mul (exp (s + 1/2))).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [norm_of_nonneg (exp_pos _).le, ← exp_add, exp_le_exp]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    linarith [hinge_lower (y-s), hinge_nonneg (-y-s)]
  · rw [abs_of_nonpos hy]
    linarith [hinge_nonneg (y-s), hinge_lower (-y-s)]

theorem transverse_integral (s : ℝ) :
    (∫ y : ℝ, exp (-axialHinge (y - s) - axialHinge (-y - s))) = 2 * axialHalfFibre s := by
  let f (y : ℝ) := exp (-axialHinge (y - s) - axialHinge (-y - s))
  have heven (y : ℝ) : f y = f |y| := by
    dsimp only [f]
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
    · rw [abs_of_nonpos hy, neg_neg]; congr 1; ring
  calc
    _ = ∫ y : ℝ, f |y| := integral_congr_ae (ae_of_all _ heven)
    _ = _ := integral_comp_abs

lemma coord_int (k : ℕ) (s : ℝ) (j : Fin k ⊕ Fin k) :
    Integrable (taperedCoordinateDensity s j) := by
  cases j
  · exact transverse_integrable s
  · exact integrable_exp_neg_mul_sq (by norm_num : 0 < (1:ℝ)/2)

def coordIntegralConst (k : ℕ) :=
  exp (-axialHinge k / 16) *
    (2 * (axialHalfFibre 0 + 1) * sqrt (π / (1/2))) ^ k

theorem coordIntegralConst_pos (k : ℕ) : 0 < coordIntegralConst k := by
  unfold coordIntegralConst
  have := axialHalfFibre_scale.1
  positivity

/-- The weight of a slice before its partition function is removed. -/
def taperedSlice (k : ℕ) (t : ℝ) (v : Fin k ⊕ Fin k → ℝ) : ℝ :=
  exp (-axialHinge (-t) - axialHinge t / 16 - 2 * axialHinge (t-k)) *
    ∏ j, taperedCoordinateDensity (t/k) j (v j)

lemma taperedSlice_nonneg (k : ℕ) (t : ℝ) (v : Fin k ⊕ Fin k → ℝ) :
    0 ≤ taperedSlice k t v := by
  unfold taperedSlice
  refine mul_nonneg (exp_pos _).le (Finset.prod_nonneg fun j _ => ?_)
  cases j <;> exact (exp_pos _).le

lemma taperedSlice_integrable (k : ℕ) (t : ℝ) : Integrable (taperedSlice k t) :=
  (Integrable.fintype_prod (μ := fun _ => volume) (coord_int k (t/k))).const_mul _

theorem taperedSlice_integral (k : ℕ) (t : ℝ) :
    (∫ v, taperedSlice k t v) = coordIntegralConst k * taperedAxialWeight k t := by
  unfold taperedSlice coordIntegralConst taperedAxialWeight axialRelativeDensity
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
    (fun j => taperedCoordinateDensity (t/k) j), Fintype.prod_sum_type]
  simp only [taperedCoordinateDensity, transverse_integral, integral_gaussian,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hc : axialHalfFibre 0 + 1 ≠ 0 := by linarith [axialHalfFibre_scale.1]
  simp only [mul_pow, div_pow]
  have he : exp (-axialHinge (-t) - axialHinge t / 16 - 2 * axialHinge (t-k)) =
      exp (-axialHinge k / 16) *
      exp (-axialHinge (-t) + (axialHinge k - axialHinge t) / 16 - 2 * axialHinge (t-k)) := by
    rw [← exp_add]; congr 1; ring
  rw [he]
  field_simp

/-- Pointwise product factorization under the coordinate expression of the potential. -/
theorem taperedSlice_eq_exp (k : ℕ) (t : ℝ) (v : Fin k ⊕ Fin k → ℝ) :
    taperedSlice k t v = exp (-(axialHinge (-t) + (1/16) * axialHinge t +
      2 * axialHinge (t-k) + ((∑ i : Fin k, axialHinge (v (.inl i) - (k:ℝ)⁻¹ * t)) +
      (∑ i : Fin k, axialHinge (-v (.inl i) - (k:ℝ)⁻¹ * t))) +
      ∑ i : Fin k, v (.inr i) ^ 2 / 2)) := by
  unfold taperedSlice
  rw [Fintype.prod_sum_type]
  simp only [taperedCoordinateDensity, ← exp_sum, ← exp_add, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, div_eq_inv_mul, neg_mul]
  congr 1
  ring

abbrev AxialEuclideanSpace (k : ℕ) := ModeSpace k

def axisCoordinates (k : ℕ) :
    ((Fin k ⊕ Fin k → ℝ) × ℝ) ≃ᵐ AxialEuclideanSpace k :=
  (MeasurableEquiv.piOptionEquivProd (fun _ => ℝ)).symm.trans (MeasurableEquiv.toLp 2 _)

@[simp] lemma axisCoordinates_preserving (k : ℕ) : MeasurePreserving (axisCoordinates k) := by
  have h : MeasurePreserving (MeasurableEquiv.piOptionEquivProd
      (fun _ : Option (Fin k ⊕ Fin k) => ℝ)).symm :=
    ⟨(MeasurableEquiv.piOptionEquivProd _).symm.measurable,
      Measure.pi_map_piOptionEquivProd (fun _ => volume)⟩
  exact (PiLp.volume_preserving_toLp _).comp h

@[simp] lemma axisCoordinates_none (k : ℕ) (p : ((Fin k ⊕ Fin k → ℝ) × ℝ)) :
    axisCoordinates k p none = p.2 := rfl

@[simp] lemma axisCoordinates_some (k : ℕ) (p : ((Fin k ⊕ Fin k → ℝ) × ℝ)) (j) :
    axisCoordinates k p (some j) = p.1 j := rfl

/-- Integrability and Fubini reduction for all measurable axial tests whose
absolute first moment exists in the one-dimensional marginal. -/
theorem integral_tapered_axial_test {k : ℕ} {U : AxialEuclideanSpace k → ℝ}
    (hU : Measurable U)
    (hfac : ∀ x, exp (-U x) = taperedSlice k (x none) (fun j => x (some j)))
    (f : ℝ → ℝ) (hf : Measurable f) (hfi : Integrable (fun t => f t * taperedAxialWeight k t)) :
    Integrable (fun x => exp (-U x) * f (x none)) ∧
    (∫ x, exp (-U x) * f (x none)) = coordIntegralConst k * ∫ t, f t * taperedAxialWeight k t := by
  let g (x : AxialEuclideanSpace k) := exp (-U x) * f (x none)
  let e := axisCoordinates k
  have hcoords (p) : g (e p) = f p.2 * taperedSlice k p.2 p.1 := by
    simp only [g, e, hfac, axisCoordinates_some, axisCoordinates_none, mul_comm]
  have hgm : Measurable g := by
    dsimp [g]; fun_prop
  have hgi : Integrable (g ∘ e) := by
    apply (integrable_prod_iff' (hgm.comp e.measurable).aestronglyMeasurable).mpr
    constructor
    · filter_upwards with t
      simpa only [Function.comp_apply, hcoords] using (taperedSlice_integrable k t).const_mul (f t)
    · have eq (t : ℝ) : (∫ v, ‖(g ∘ e) (v,t)‖) =
          coordIntegralConst k * |f t * taperedAxialWeight k t| := by
        simp only [Function.comp_apply, hcoords, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (taperedSlice_nonneg _ _ _), abs_of_nonneg (taperedAxialWeight_nonneg _ _),
          integral_const_mul, taperedSlice_integral]
        ring
      simp_rw [eq]
      exact hfi.abs.const_mul _
  have hi : Integrable g :=
    (axisCoordinates_preserving k).integrable_comp_emb e.measurableEmbedding |>.mp hgi
  refine ⟨hi, ?_⟩
  change (∫ x, g x) = _
  rw [← (axisCoordinates_preserving k).integral_comp' g]
  change (∫ x, (g ∘ e) x ∂volume.prod volume) = _
  rw [integral_prod_symm _ hgi]
  simp only [Function.comp_apply, hcoords, integral_const_mul, taperedSlice_integral]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

/-- The full partition function, including its positivity and finiteness. -/
theorem tapered_gibbsPartition {k : ℕ} (hk : 1 ≤ k) {U : AxialEuclideanSpace k → ℝ}
    (hU : Measurable U)
    (hfac : ∀ x, exp (-U x) = taperedSlice k (x none) (fun j => x (some j))) :
    gibbsPartition U = ENNReal.ofReal (coordIntegralConst k * ∫ t, taperedAxialWeight k t) := by
  have hw := taperedAxialWeight_integrable hk 0
  have h := integral_tapered_axial_test hU hfac (fun _ => 1) measurable_const (by simpa using hw)
  simp only [mul_one, one_mul] at h
  change (∫⁻ x, ENNReal.ofReal (exp (-U x))) = _
  rw [← ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ fun _ => (exp_pos _).le), h.2]

theorem tapered_weighted_integrable_iff {k : ℕ} (hk : 1 ≤ k)
    {U : AxialEuclideanSpace k → ℝ} (hU : Measurable U)
    (hfac : ∀ x, exp (-U x) = taperedSlice k (x none) (fun j => x (some j)))
    {f : AxialEuclideanSpace k → ℝ} :
    Integrable f (gibbsMeasure U) ↔ Integrable (fun x => exp (-U x) * f x) := by
  have hM := mul_pos (coordIntegralConst_pos k) (taperedAxialWeight_mass_pos hk)
  rw [gibbsMeasure, tapered_gibbsPartition hk hU hfac,
    integrable_smul_measure (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hM).ne')]
  have hW : Measurable (gibbsWeight U) := hU.neg.exp.ennreal_ofReal
  have h := integrable_withDensity_iff_integrable_smul' (f := gibbsWeight U) (g := f)
    (μ := volume) hW (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
  simpa only [gibbsWeight, ENNReal.toReal_ofReal (exp_nonneg _), smul_eq_mul] using h

/-- Fubini's theorem for a general Gibbs test. Its inner integral includes
the unnormalized transverse and Gaussian factors. -/
theorem integral_gibbs_tapered_test {k : ℕ} (hk : 1 ≤ k) {U : AxialEuclideanSpace k → ℝ}
    (hU : Differentiable ℝ U)
    (hfac : ∀ x, exp (-U x) = taperedSlice k (x none) (fun j => x (some j)))
    (f : AxialEuclideanSpace k → ℝ) (hfi : Integrable (fun x => exp (-U x) * f x)) :
    Integrable (fun t => ∫ v, taperedSlice k t v * f (axisCoordinates k (v,t))) ∧
    (∫ x, f x ∂gibbsMeasure U) =
      (∫ t, ∫ v, taperedSlice k t v * f (axisCoordinates k (v,t))) /
        (coordIntegralConst k * ∫ t, taperedAxialWeight k t) := by
  let g (x : AxialEuclideanSpace k) := exp (-U x) * f x
  let e := axisCoordinates k
  have hcoords (p) : (g ∘ e) p = taperedSlice k p.2 p.1 * f (axisCoordinates k p) := by
    simp only [Function.comp_apply, g, e, hfac, axisCoordinates_some, axisCoordinates_none]
  have hgi : Integrable (g ∘ e) (volume.prod volume) :=
    ((axisCoordinates_preserving k).integrable_comp_emb e.measurableEmbedding).mpr hfi
  constructor
  · simpa only [hcoords] using hgi.integral_prod_right
  · rw [ULA.integral_gibbs_eq_weighted U hU,
      tapered_gibbsPartition hk hU.continuous.measurable hfac,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal (mul_nonneg (coordIntegralConst_pos k).le
          (taperedAxialWeight_mass_pos hk).le), div_eq_inv_mul]
    congr 1
    rw [← (axisCoordinates_preserving k).integral_comp' g]
    change (∫ x, (g ∘ e) x ∂volume.prod volume) = _
    rw [integral_prod_symm _ hgi]
    simp only [hcoords]

theorem integral_gibbs_tapered_axial_test {k : ℕ} (hk : 1 ≤ k)
    {U : AxialEuclideanSpace k → ℝ} (hU : Differentiable ℝ U)
    (hfac : ∀ x, exp (-U x) = taperedSlice k (x none) (fun j => x (some j)))
    (f : ℝ → ℝ) (hf : Measurable f) (hfi : Integrable (fun t => f t * taperedAxialWeight k t)) :
    (∫ x, f (x none) ∂gibbsMeasure U) =
      (∫ t, f t * taperedAxialWeight k t) / (∫ t, taperedAxialWeight k t) := by
  have h := integral_tapered_axial_test hU.continuous.measurable hfac f hf hfi
  rw [ULA.integral_gibbs_eq_weighted U hU, h.2,
    tapered_gibbsPartition hk hU.continuous.measurable hfac, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (mul_nonneg (coordIntegralConst_pos k).le
      (taperedAxialWeight_mass_pos hk).le)]
  field_simp [(coordIntegralConst_pos k).ne', (taperedAxialWeight_mass_pos hk).ne']

/-- Mean displacement and the centered second moment under the full Gibbs law. -/
theorem tapered_gibbs_axial_moments {k : ℕ} (hk : 1 ≤ k) {U : AxialEuclideanSpace k → ℝ}
    (hU : Differentiable ℝ U)
    (hfac : ∀ x, exp (-U x) = taperedSlice k (x none) (fun j => x (some j))) :
    (k : ℝ) - 128 * exp 4 ≤ ∫ x, x none ∂gibbsMeasure U ∧
    (∫ x, (x none - k)^2 ∂gibbsMeasure U) ≤ 2048 * exp 4 := by
  have hw : Integrable (taperedAxialWeight k) := by simpa using taperedAxialWeight_integrable hk 0
  have h1 : Integrable (fun t => t * taperedAxialWeight k t) := by
    have hb := (taperedAxialWeight_integrable hk 1).add (hw.const_mul (k : ℝ))
    refine hb.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    simp only [Pi.add_apply, pow_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (taperedAxialWeight_nonneg k t)]
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (taperedAxialWeight_nonneg k t)
    simpa [abs_of_nonneg (show 0 ≤ (k : ℝ) by positivity)] using abs_sub_le t (k : ℝ) 0
  have h2 : Integrable (fun t => (t - k)^2 * taperedAxialWeight k t) := by
    simpa [sq_abs] using taperedAxialWeight_integrable hk 2
  rw [integral_gibbs_tapered_axial_test hk hU hfac (fun t => t) measurable_id h1,
    integral_gibbs_tapered_axial_test hk hU hfac (fun t => (t-k)^2) (by fun_prop) h2]
  exact taperedAxial_mean_and_secondMoment hk

/-- The Gibbs density of the explicit potential factors slice by slice. -/
theorem modePotential_factorization (k : ℕ) (x : ModeSpace k) :
    exp (-modePotential k x) = taperedSlice k (x none) (fun j => x (some j)) := by
  rw [modePotential_apply, taperedSlice_eq_exp]

/-- In dimension `2k+1`, the axial mean is within a constant of `k`, with
a bounded second moment about that point. -/
theorem modePotential_axial_moments {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) - 128 * exp 4 ≤ ∫ x, x none ∂gibbsMeasure (modePotential k) ∧
    (∫ x, (x none - k) ^ 2 ∂gibbsMeasure (modePotential k)) ≤ 2048 * exp 4 :=
  tapered_gibbs_axial_moments hk (modePotential_differentiable k) (modePotential_factorization k)

end ULA.Convex
