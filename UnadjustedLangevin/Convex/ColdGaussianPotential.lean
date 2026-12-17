import UnadjustedLangevin.Convex.ModeFibreMoment
import UnadjustedLangevin.Convex.Coercivity
import UnadjustedLangevin.Convex.QuantitativeCoercivity
import UnadjustedLangevin.Generator

set_option linter.style.header false

/-! # A shifted anisotropic Gaussian with one flat direction -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace ULA.Convex
private abbrev Idx (k : ℕ) := Fin (k + 2)
private abbrev V (k : ℕ) := EuclideanSpace ℝ (Fin (k + 2))

/-- Precision in the first coordinate of the anisotropic target. -/
def coldGaussianAlpha (k : ℕ) : ℝ := 1 / (4 : ℝ) ^ (k + 2)

theorem coldGaussianAlpha_pos (k : ℕ) : 0 < coldGaussianAlpha k := by
  unfold coldGaussianAlpha
  positivity

theorem coldGaussianAlpha_le_one (k : ℕ) : coldGaussianAlpha k ≤ 1 := by
  unfold coldGaussianAlpha
  apply (div_le_iff₀ (by positivity)).mpr
  simpa only [one_mul] using (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) : (1:ℝ) ≤ 4^(k+2))

private def weight (k : ℕ) (i : Idx k) : ℝ := if i = 0 then coldGaussianAlpha k else 1
private def shift (k : ℕ) (i : Idx k) : ℝ := if i = 1 then 1 else 0
private def center (k : ℕ) : V k := WithLp.toLp 2 (shift k)

private lemma wpos (k : ℕ) (i : Idx k) : 0 < weight k i := by
  unfold weight
  split_ifs <;> first | exact coldGaussianAlpha_pos _ | norm_num

private lemma wle (k : ℕ) (i : Idx k) : weight k i ≤ 1 := by
  unfold weight
  split_ifs <;> first | exact coldGaussianAlpha_le_one _ | rfl

private lemma wge (k : ℕ) (i : Idx k) : coldGaussianAlpha k ≤ weight k i := by
  unfold weight
  split_ifs <;> first | exact coldGaussianAlpha_le_one _ | rfl

/-- The first coordinate has precision `4⁻ᵈ`, the second has mean one,
and all the remaining coordinates are independent standard Gaussians. -/
def coldGaussianPotential (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 2))) : ℝ :=
  ∑ i, (weight k i / 2) * (x i - shift k i)^2

private lemma potentialDeriv (k : ℕ) (x : V k) : HasFDerivAt (coldGaussianPotential k)
    (∑ i : Idx k, (weight k i * (x i - shift k i)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  apply HasFDerivAt.fun_sum
  intro i _
  let p := EuclideanSpace.proj (𝕜 := ℝ) i
  have h : HasDerivAt (fun s : ℝ ↦ (weight k i / 2) * s^2)
      (weight k i * (x i-shift k i)) (x i-shift k i) := by
    convert ((hasDerivAt_pow 2 (x i-shift k i)).const_mul (weight k i/2)) using 1; ring
  have hh := h.comp_hasFDerivAt x (p.hasFDerivAt.sub_const (shift k i))
  exact hh

/-- The drift in each direction is the scalar Ornstein--Uhlenbeck drift. -/
theorem coldGaussianPotential_gradient (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 2)))
    (i : Fin (k + 2)) : gradient (coldGaussianPotential k) x i =
      (if i = 0 then coldGaussianAlpha k else 1) * (x i - if i = 1 then 1 else 0) := by
  have h := congrArg (fun f : V k →L[ℝ] ℝ ↦ f (EuclideanSpace.single i (1 : ℝ)))
    (potentialDeriv k x).fderiv
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right] at h
  simp only [sum_apply, smul_apply, smul_eq_mul] at h
  change _ = ∑ j, (weight k j * (x j-shift k j)) * ((EuclideanSpace.single i (1:ℝ)) j) at h
  simpa [EuclideanSpace.single, PiLp.single_apply, weight, shift] using h

private lemma potConvex (k : ℕ) : ConvexOn ℝ univ (coldGaussianPotential k) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [coldGaussianPotential, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  change (weight k i / 2) * (a*x i+b*y i-shift k i)^2 ≤ _
  have he : a*x i+b*y i-shift k i = a*(x i-shift k i)+b*(y i-shift k i) := by
    nlinarith only [congrArg (fun s : ℝ ↦ s * shift k i) hab]
  rw [he]
  have hj := (sq_convex a b ha hb hab (x i-shift k i) (y i-shift k i))
  nlinarith only [mul_le_mul_of_nonneg_left hj (half_pos (wpos k i)).le]
where
  sq_convex (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (u v : ℝ) :
      (a*u+b*v)^2 ≤ a*u^2+b*v^2 := by
    nlinarith only [congrArg (fun z : ℝ ↦ z * (a*u^2+b*v^2)) hab,
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u-v))]

private lemma potLipschitz (k : ℕ) : LipschitzWith 1 (gradient (coldGaussianPotential k)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  change (gradient (coldGaussianPotential k) x i - gradient (coldGaussianPotential k) y i)^2 ≤ _
  rw [coldGaussianPotential_gradient, coldGaussianPotential_gradient]
  change (weight k i * (x i-shift k i) - weight k i * (y i-shift k i))^2 ≤ (x i-y i)^2
  rw [← mul_sub, sub_sub_sub_cancel_right, mul_pow]
  have h := pow_le_pow_left₀ (wpos k i).le (wle k i) 2
  simpa using mul_le_mul_of_nonneg_right h (sq_nonneg (x i-y i))

private lemma potFinite (k : ℕ) : gibbsPartition (coldGaussianPotential k) ≠ ⊤ := by
  let a := coldGaussianAlpha k / 2
  have ha : 0 < a := half_pos (coldGaussianAlpha_pos k)
  have hi := (integrable_exp_neg_mul_norm_sq (H := V k) a ha).comp_sub_right (center k)
  have hdom (x : V k) : a * ‖x-center k‖^2 ≤ coldGaussianPotential k x := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (wge k i) (by norm_num))
      (sq_nonneg (x i-shift k i))
  have hdiff : Differentiable ℝ (coldGaussianPotential k) :=
    fun x ↦ (potentialDeriv k x).differentiableAt
  have hcont := hdiff.continuous
  have hI : Integrable (fun x : V k ↦ Real.exp (-coldGaussianPotential k x)) := by
    apply hi.mono' (Real.continuous_exp.comp hcont.neg).aestronglyMeasurable
    filter_upwards with x
    change ‖Real.exp (-coldGaussianPotential k x)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    simpa only [neg_mul] using Real.exp_le_exp.mpr (neg_le_neg (hdom x))
  exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mp
    hI.hasFiniteIntegral).ne

theorem coldGaussianPotential_data (k : ℕ) :
    Differentiable ℝ (coldGaussianPotential k) ∧
    LipschitzWith 1 (gradient (coldGaussianPotential k)) ∧
    ConvexOn ℝ univ (coldGaussianPotential k) ∧ gibbsPartition (coldGaussianPotential k) ≠ ⊤ :=
  ⟨fun x ↦ (potentialDeriv k x).differentiableAt,potLipschitz k,potConvex k,potFinite k⟩

private lemma gaussian_ratio (a m : ℝ) (ha : 0 < a) (f : ℝ → ℝ) :
    let D (y : ℝ) := Real.exp (-(a/2) * (y-m)^2)
    (∫ y, D y) ≠ 0 ∧ (∫ y, D y * f y) / (∫ y, D y) =
      ∫ y, f y ∂gaussianReal m ⟨1/a, by positivity⟩ := by
  intro D
  let v : ℝ≥0 := ⟨1/a, by positivity⟩
  have hv : v ≠ 0 := by
    intro h
    have h' := congrArg (fun z : ℝ≥0 ↦ (z:ℝ)) h
    change 1/a = 0 at h'
    exact (one_div_ne_zero ha.ne') h'
  let c := (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹
  have hpdf (y : ℝ) : gaussianPDFReal m v y = c * D y := by
    dsimp [gaussianPDFReal,c,D,v]
    congr 2
    change -((y-m)^2) / (2*(1/a)) = -(a/2)*(y-m)^2
    field_simp
  have hn := integral_gaussianPDFReal_eq_one m hv
  simp_rw [hpdf] at hn
  rw [integral_const_mul] at hn
  have h₀ : (∫ y, D y) ≠ 0 := by intro h; rw [h,mul_zero] at hn; norm_num at hn
  refine ⟨h₀,(div_eq_iff h₀).mpr ?_⟩
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [hpdf, smul_eq_mul, mul_assoc]
  rw [integral_const_mul, mul_right_comm,hn,one_mul]

private def factor (k : ℕ) (i : Idx k) (y : ℝ) : ℝ :=
  Real.exp (-(weight k i / 2) * (y-shift k i)^2)

private lemma factorization (k : ℕ) (x : Idx k → ℝ) :
    Real.exp (-coldGaussianPotential k (WithLp.toLp 2 x)) = ∏ i, factor k i (x i) := by
  dsimp [coldGaussianPotential,factor]
  rw [←Real.exp_sum,←Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [neg_mul]

private lemma coordinateIntegral (k : ℕ) (j : Idx k) (f : ℝ → ℝ) :
    (∫ x : V k, f (x j) ∂gibbsMeasure (coldGaussianPotential k)) =
      ∫ y, f y ∂gaussianReal (shift k j) ⟨1/weight k j, (one_div_pos.mpr (wpos k j)).le⟩ := by
  let U := coldGaussianPotential k
  let D := factor k
  have hU := (coldGaussianPotential_data k).1
  let := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous (potFinite k)
  have hg := factorization k
  have hr := gaussian_ratio (weight k j) (shift k j) (wpos k j) f
  have hi := integral_product_density_coordinate D j 1 f hr.1
  simp only [one_mul] at hi
  have he : (∫ x : V k, Real.exp (-U x) * f (x j)) =
      (∫ x : V k, Real.exp (-U x)) * (∫ y, f y ∂gaussianReal (shift k j) ⟨1/weight k j, (one_div_pos.mpr (wpos k j)).le⟩) := by
    rw [← (PiLp.volume_preserving_toLp (Idx k)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding (fun x : V k ↦ Real.exp (-U x) * f (x j)),
      ← (PiLp.volume_preserving_toLp (Idx k)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding (fun x : V k ↦ Real.exp (-U x))]
    change (∫ x : Idx k → ℝ, Real.exp (-U (WithLp.toLp 2 x)) * f (x j)) =
      (∫ x : Idx k → ℝ, Real.exp (-U (WithLp.toLp 2 x))) * _
    dsimp only [U]
    simp_rw [hg]
    exact hi.trans (congrArg _ hr.2)
  have h1 := integral_gibbs_eq_weighted U hU (fun _ ↦ (1:ℝ))
  simp only [integral_const,probReal_univ,one_smul,mul_one] at h1
  change (∫ x : V k, f (x j) ∂gibbsMeasure U) = _
  rw [integral_gibbs_eq_weighted U hU,he,←mul_assoc,←h1,one_mul]

private lemma coordinateMoment (k : ℕ) (j : Idx k) :
    (∫ x : V k, (x j - shift k j)^2 ∂gibbsMeasure (coldGaussianPotential k)) =
      1 / weight k j := by
  rw [coordinateIntegral k j (fun y ↦ (y-shift k j)^2)]
  have hv (m : ℝ) (v : ℝ≥0) :
      (∫ y : ℝ, (y-m)^2 ∂gaussianReal m v) = (v:ℝ) := by
    have h := variance_eq_integral (μ := gaussianReal m v) (X := id) measurable_id.aemeasurable
    simp only [variance_id_gaussianReal, id_eq, integral_id_gaussianReal] at h
    exact h.symm
  exact hv _ ⟨1/weight k j, (one_div_pos.mpr (wpos k j)).le⟩

/-- Mean of any coordinate of the target, including the unit displacement
from the origin. -/
theorem coldGaussianPotential_mean (k : ℕ) (i : Fin (k + 2)) :
    (∫ x : EuclideanSpace ℝ (Fin (k + 2)), x i ∂gibbsMeasure (coldGaussianPotential k)) =
      if i = 1 then 1 else 0 := by
  exact (coordinateIntegral k i (fun y ↦ y)).trans integral_id_gaussianReal

/-- Centered variances of the flat coordinate and the shifted unit coordinate
under the normalized Gibbs law of the actual potential. -/
theorem coldGaussianPotential_secondMoments (k : ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin (k + 2)), (x 0)^2 ∂gibbsMeasure (coldGaussianPotential k)) =
      1 / coldGaussianAlpha k ∧
    (∫ x : EuclideanSpace ℝ (Fin (k + 2)), (x 1 - 1)^2 ∂gibbsMeasure (coldGaussianPotential k)) =
      1 := by
  have h01 : (0 : Idx k) ≠ 1 := Fin.zero_ne_one
  exact ⟨by simpa [shift,weight,h01] using coordinateMoment k 0,
    by simpa [shift,weight,h01.symm] using coordinateMoment k 1⟩

/-- Exact real value of the partition function. Translation of the second
coordinate leaves its normalizing integral unchanged. -/
theorem coldGaussianPotential_partition (k : ℕ) :
    (gibbsPartition (coldGaussianPotential k)).toReal =
      Real.sqrt (2 * Real.pi / coldGaussianAlpha k) * Real.sqrt (2 * Real.pi) ^ (k + 1) := by
  let U := coldGaussianPotential k
  have hU := (coldGaussianPotential_data k).1.continuous
  have hZ : (gibbsPartition U).toReal = ∫ x, Real.exp (-U x) := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun x : V k ↦ Real.exp (-U x))
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      (Real.continuous_exp.comp hU.neg).aestronglyMeasurable]
    rfl
  have hh (i : Idx k) : (∫ y, factor k i y) = Real.sqrt (2 * Real.pi / weight k i) := by
    unfold factor
    rw [integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-(weight k i / 2)*y^2)) (shift k i),
      integral_gaussian]
    congr 1
    ring
  rw [hZ, ← (PiLp.volume_preserving_toLp (Idx k)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  change (∫ x : Idx k → ℝ, Real.exp (-coldGaussianPotential k (WithLp.toLp 2 x))) = _
  simp_rw [factorization,integral_fintype_prod_volume_eq_prod,hh]
  rw [Fin.prod_univ_succ]
  simp [weight]

/-- The displacement and the centered partition function per dimension stay
fixed along the anisotropic Gaussian family. -/
theorem coldGaussianPotential_scale (k : ℕ) :
    ∃ c : EuclideanSpace ℝ (Fin (k + 2)), IsMinOn (coldGaussianPotential k) univ c ∧
      ‖(0 : EuclideanSpace ℝ (Fin (k + 2))) - c‖ = 1 ∧
      convexNormalizedPartition (coldGaussianPotential k) c =
        (2 * Real.sqrt (2 * Real.pi)) ^ (k + 2) := by
  have hz : coldGaussianPotential k (center k) = 0 := by
    simp [coldGaussianPotential, center]
  refine ⟨center k, ?_, ?_, ?_⟩
  · intro y _
    rw [hz]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (half_pos (wpos k i)).le (sq_nonneg (y i - shift k i))
  · have he : center k = EuclideanSpace.single (1 : Idx k) (1 : ℝ) := by
      ext i
      simp [center, shift, EuclideanSpace.single, PiLp.single_apply]
    rw [zero_sub, norm_neg, he]
    simpa only [norm_one] using
      PiLp.norm_single 2 (fun _ : Idx k ↦ ℝ) (1 : Idx k) (1 : ℝ)
  · have hα : 2 * Real.pi / coldGaussianAlpha k =
        2 * Real.pi * ((2 : ℝ) ^ (k + 2)) ^ 2 := by
      rw [coldGaussianAlpha, div_eq_mul_inv, one_div, inv_inv,
        ← pow_mul, Nat.mul_comm (k + 2), pow_mul]
      norm_num
    rw [convexNormalizedPartition, hz, Real.exp_zero, one_mul,
      coldGaussianPotential_partition, hα, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), mul_pow, pow_succ (Real.sqrt (2 * Real.pi)) (k + 1)]
    ring

end ULA.Convex
