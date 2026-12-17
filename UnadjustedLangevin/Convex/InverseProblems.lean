import UnadjustedLangevin.Convex.Unconditional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.HaarToSphere

set_option linter.style.header false

/-! # ULA for linear inverse problems with a smooth radial prior -/

noncomputable section

open MeasureTheory Module Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

section Radius

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def liftedRadius (x : H) : WithLp 2 (ℝ × H) := WithLp.toLp 2 (1, x)

omit [InnerProductSpace ℝ H] in
private theorem norm_liftedRadius (x : H) : ‖liftedRadius x‖ = harrisRadius x := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [liftedRadius, harrisRadius]

private theorem convexOn_harrisRadius : ConvexOn ℝ univ (harrisRadius : H → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  have hAffine : liftedRadius (s • x + t • y) = s • liftedRadius x + t • liftedRadius y := by
    apply WithLp.ofLp_injective
    change (1, s • x + t • y) = (s * 1 + t * 1, s • x + t • y)
    exact Prod.ext (by simpa using hst.symm) rfl
  simp only [← norm_liftedRadius, hAffine]
  exact (norm_add_le _ _).trans_eq (by
    simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ht, smul_eq_mul])

omit [InnerProductSpace ℝ H] in
private theorem harrisRadius_sq (x : H) : harrisRadius x ^ 2 = 1 + ‖x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem radialScore_lipschitz :
    LipschitzWith 1 (fun x : H ↦ (harrisRadius x)⁻¹ • x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  let r := harrisRadius x
  let s := harrisRadius y
  have hr : 1 ≤ r := one_le_harrisRadius _
  have hs : 1 ≤ s := one_le_harrisRadius _
  have hr₀ : 0 < r := by linarith
  have hs₀ : 0 < s := by linarith
  have hrs : 1 ≤ r * s := one_le_mul_of_one_le_of_one_le hr hs
  have hNorm : r * s * ‖r⁻¹ • x - s⁻¹ • y‖ ^ 2 =
      ‖x - y‖ ^ 2 - (r - s) ^ 2 - (r - s) ^ 2 / (r * s) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hs₀.le)]
    have hx : ‖x‖ ^ 2 = r ^ 2 - 1 := by linarith [harrisRadius_sq x]
    have hy : ‖y‖ ^ 2 = s ^ 2 - 1 := by linarith [harrisRadius_sq y]
    rw [mul_pow, mul_pow, hx, hy]
    field_simp
    ring
  have hProduct : ‖r⁻¹ • x - s⁻¹ • y‖ ^ 2 ≤ r * s * ‖r⁻¹ • x - s⁻¹ • y‖ ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hrs (sq_nonneg ‖r⁻¹ • x - s⁻¹ • y‖)
  have hSquare : ‖r⁻¹ • x - s⁻¹ • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [hNorm] at hProduct
    linarith only [hProduct, sq_nonneg (r - s),
      div_nonneg (sq_nonneg (r - s)) (mul_nonneg hr₀.le hs₀.le)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSquare

variable [CompleteSpace H]

private theorem hasGradientAt_harrisRadius (x : H) :
    HasGradientAt harrisRadius ((harrisRadius x)⁻¹ • x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have h' := h.sqrt (show 1 + ‖x‖ ^ 2 ≠ 0 by positivity)
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt (fun z : H ↦ Real.sqrt (1 + ‖z‖ ^ 2))
    (InnerProductSpace.toDual ℝ H ((harrisRadius x)⁻¹ • x)) x
  convert h' using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]
  change ⟪(harrisRadius x)⁻¹ • x, v⟫ =
    ((1 / (2 * harrisRadius x)) * (2 * ⟪x, v⟫))
  rw [real_inner_smul_left]
  have hpos : harrisRadius x ≠ 0 := by linarith [one_le_harrisRadius x]
  field_simp

end Radius

section Posterior

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Gaussian data fit with a smooth radial prior of positive strength. -/
def inversePosterior (A : H →L[ℝ] G) (y : G) (lam : ℝ≥0) (x : H) : ℝ :=
  ‖A x - y‖ ^ 2 / 2 + (lam : ℝ) * harrisRadius x

/-- An explicit Lipschitz constant for the score of the posterior. -/
def inversePosteriorLipschitzBound (A : H →L[ℝ] G) (lam : ℝ≥0) : ℝ≥0 :=
  ‖A‖₊ ^ 2 + lam

/-- The squared residual and the smooth radial prior are both convex. -/
theorem inversePosterior_convex (A : H →L[ℝ] G) (y : G) (lam : ℝ≥0) :
    ConvexOn ℝ univ (inversePosterior A y lam) := by
  refine ⟨convex_univ, fun x _ z _ s t hs ht hst ↦ ?_⟩
  have hResidual : A (s • x + t • z) - y = s • (A x - y) + t • (A z - y) := by
    simp only [map_add, map_smul, smul_sub]
    have hy : s • y + t • y = y := by rw [← add_smul, hst, one_smul]
    rw [show s • A x - s • y + (t • A z - t • y) =
      s • A x + t • A z - (s • y + t • y) by abel, hy]
  have hLinearBound : ‖A (s • x + t • z) - y‖ ≤ s * ‖A x - y‖ + t * ‖A z - y‖ := by
    rw [hResidual]
    exact (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht])
  have hSquare := pow_le_pow_left₀ (norm_nonneg _) hLinearBound 2
  have hConvexSq := (convexOn_rpow (p := 2) (by norm_num)).2
    (show ‖A x - y‖ ∈ Ici 0 from norm_nonneg _)
    (show ‖A z - y‖ ∈ Ici 0 from norm_nonneg _) hs ht hst
  simp only [Real.rpow_two, smul_eq_mul] at hConvexSq
  have hData := hSquare.trans hConvexSq
  have hRad := mul_le_mul_of_nonneg_left
    (convexOn_harrisRadius.2 (mem_univ x) (mem_univ z) hs ht hst) lam.coe_nonneg
  simp only [smul_eq_mul, inversePosterior] at hRad ⊢
  nlinarith only [hData, hRad]

variable [CompleteSpace H] [CompleteSpace G]

/-- The score equals the adjoint residual plus the normalized radial score. -/
theorem inversePosterior_hasGradientAt (A : H →L[ℝ] G) (y : G) (lam : ℝ≥0) (x : H) :
    HasGradientAt (inversePosterior A y lam)
      (A.adjoint (A x - y) + ((lam : ℝ) / harrisRadius x) • x) x := by
  have hFit := (A.hasFDerivAt (x := x)).sub_const y |>.norm_sq.const_mul (1 / 2 : ℝ)
  have hPrior := (hasGradientAt_harrisRadius x).hasFDerivAt.const_mul (lam : ℝ)
  have h := hFit.add hPrior
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  · ext z
    simp only [inversePosterior, Pi.add_apply]
    ring
  · ext v
    simp only [InnerProductSpace.toDual_apply_apply, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul, inner_add_left, ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left]
    ring

/-- The posterior is differentiable everywhere. -/
theorem inversePosterior_differentiable (A : H →L[ℝ] G) (y : G) (lam : ℝ≥0) :
    Differentiable ℝ (inversePosterior A y lam) :=
  fun x ↦ (inversePosterior_hasGradientAt A y lam x).differentiableAt

/-- The posterior has a Lipschitz gradient with the prescribed numerical bound. -/
theorem inversePosterior_gradient_lipschitz (A : H →L[ℝ] G) (y : G) (lam : ℝ≥0) :
    LipschitzWith (inversePosteriorLipschitzBound A lam) (gradient (inversePosterior A y lam)) := by
  have hGrad (x : H) : gradient (inversePosterior A y lam) x =
      A.adjoint (A x - y) + (lam : ℝ) • ((harrisRadius x)⁻¹ • x) := by
    rw [(inversePosterior_hasGradientAt A y lam x).gradient, smul_smul, div_eq_mul_inv]
  apply LipschitzWith.of_dist_le_mul
  intro x z
  rw [hGrad, hGrad, dist_eq_norm, dist_eq_norm]
  have hAdd : A.adjoint (A x - y) + (lam : ℝ) • ((harrisRadius x)⁻¹ • x) -
      (A.adjoint (A z - y) + (lam : ℝ) • ((harrisRadius z)⁻¹ • z)) =
      (A.adjoint ∘L A) (x - z) + (lam : ℝ) • ((harrisRadius x)⁻¹ • x - (harrisRadius z)⁻¹ • z) := by
    simp only [ContinuousLinearMap.comp_apply, map_sub, smul_sub]
    abel
  rw [hAdd]
  have hRad := (radialScore_lipschitz (H := H)).dist_le_mul x z
  simp only [dist_eq_norm, NNReal.coe_one, one_mul] at hRad
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg lam.coe_nonneg]
  have hNorm := (A.adjoint ∘L A).le_opNorm (x - z)
  rw [ContinuousLinearMap.norm_adjoint_comp_self] at hNorm
  change ‖(A.adjoint ∘L A) (x - z)‖ + (lam : ℝ) *
    ‖(harrisRadius x)⁻¹ • x - (harrisRadius z)⁻¹ • z‖ ≤
      (‖A‖ ^ 2 + (lam : ℝ)) * ‖x - z‖
  nlinarith only [hNorm, mul_le_mul_of_nonneg_left hRad lam.coe_nonneg]

omit [CompleteSpace H] [CompleteSpace G] in
/-- The likelihood is constant along every line from zero in a kernel direction. -/
theorem inversePosterior_on_null_ray (A : H →L[ℝ] G) (y : G) (lam : ℝ≥0)
    (v : H) (hAv : A v = 0) (t : ℝ) :
    inversePosterior A y lam (t • v) =
      ‖y‖ ^ 2 / 2 + (lam : ℝ) * Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2) := by
  simp only [inversePosterior, harrisRadius, map_smul, hAv, smul_zero, zero_sub, norm_neg,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Radial growth along a nonzero null direction excludes strong convexity. -/
theorem inversePosterior_not_stronglyConvex_of_null (A : H →L[ℝ] G) (y : G) (lam : ℝ≥0)
    (v : H) (hv : v ≠ 0) (hAv : A v = 0) {m : ℝ} (hm : 0 < m) :
    ¬ StrongConvexOn univ m (inversePosterior A y lam) := by
  intro hStrong
  let r := 1 + 2 * (lam : ℝ) / m
  let u := (r / ‖v‖) • v
  have hr : 0 < r := by dsimp [r]; positivity
  have hvNorm := norm_pos_iff.mpr hv
  have huNorm : ‖u‖ = r := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hvNorm.ne']
  have huKer : A u = 0 := by simp [u, hAv]
  have hInner : ⟪gradient (inversePosterior A y lam) 0, u⟫ = 0 := by
    rw [(inversePosterior_hasGradientAt A y lam 0).gradient]
    simp [ContinuousLinearMap.adjoint_inner_left, huKer]
  have hLower := strong_first_order (inversePosterior_differentiable A y lam) hStrong 0 u
  rw [sub_zero, hInner, add_zero, huNorm] at hLower
  have hUpper : inversePosterior A y lam u ≤ inversePosterior A y lam 0 + (lam : ℝ) * r := by
    have hRad : harrisRadius u ≤ 1 + r := by
      rw [harrisRadius, huNorm]
      exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith only [hr.le])
    have hMul := mul_le_mul_of_nonneg_left hRad lam.coe_nonneg
    simp only [inversePosterior, map_zero, huKer, zero_sub, norm_neg, harrisRadius, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_one, mul_one]
    change (lam : ℝ) * Real.sqrt (1 + ‖u‖ ^ 2) ≤ (lam : ℝ) * (1 + r) at hMul
    linarith only [hMul]
  have hGrowth : m / 2 * r ≤ (lam : ℝ) := by
    exact (mul_le_mul_iff_left₀ hr).mp
      (show (m / 2 * r) * r ≤ (lam : ℝ) * r by nlinarith only [hLower, hUpper])
  have heq : m / 2 * r = m / 2 + (lam : ℝ) := by
    dsimp [r]
    field_simp
  linarith only [hGrowth, heq, hm]

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ G]

/-- Fewer output coordinates than input coordinates guarantee a nonzero
null direction and rule out positive strong convexity. -/
theorem inversePosterior_not_stronglyConvex_of_dimension
    (A : H →L[ℝ] G) (y : G) (lam : ℝ≥0) (hDim : finrank ℝ G < finrank ℝ H)
    {m : ℝ} (hm : 0 < m) :
    ¬ StrongConvexOn univ m (inversePosterior A y lam) := by
  obtain ⟨v, hvKer, hv⟩ := (LinearMap.ker A.toLinearMap).ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt hDim)
  exact inversePosterior_not_stronglyConvex_of_null A y lam v hv (LinearMap.mem_ker.mp hvKer) hm

variable [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

omit [CompleteSpace H] [CompleteSpace G] [FiniteDimensional ℝ H] [FiniteDimensional ℝ G]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H] in
/-- The posterior potential is bounded below by the radial exponential
tail from its prior, uniformly over the observation operator. -/
theorem inversePosterior_radial_lower (A : H →L[ℝ] G) (y : G) (lam : ℝ≥0) (x : H) :
    (lam : ℝ) * ‖x‖ ≤ inversePosterior A y lam x := by
  exact (mul_le_mul_of_nonneg_left (norm_le_harrisRadius _) lam.coe_nonneg).trans
    (le_add_of_nonneg_left (by positivity))

omit [CompleteSpace H] in
private theorem inversePosterior_integrable_exp_neg_norm (b : ℝ) (hb : 0 < b) :
    Integrable (fun x : H ↦ Real.exp (-b * ‖x‖)) volume := by
  apply (integrable_fun_norm_addHaar (volume : Measure H)
    (f := fun r ↦ Real.exp (-b * r))).mpr
  simpa only [smul_eq_mul, Real.rpow_natCast, Real.rpow_one] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := ((finrank ℝ H - 1 : ℕ) : ℝ)) (p := 1)
      (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)) zero_lt_one hb)

omit [FiniteDimensional ℝ G] in
/-- The normalized posterior exists, even for a rank-deficient observation map. -/
theorem inversePosterior_partition_finite (A : H →L[ℝ] G) (y : G) (lam : ℝ≥0)
    (hlam : 0 < (lam : ℝ)) :
    gibbsPartition (inversePosterior A y lam) ≠ ⊤ := by
  have hDensity : Integrable (fun x ↦ Real.exp (-inversePosterior A y lam x)) volume := by
    apply (inversePosterior_integrable_exp_neg_norm (H := H) lam hlam).mono'
    · have hCont := (inversePosterior_differentiable A y lam).continuous.neg
      exact (Real.continuous_exp.comp hCont).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (by linarith only [inversePosterior_radial_lower A y lam x])
  have hFinite := (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)).mp hDensity.hasFiniteIntegral
  exact hFinite.ne

end Posterior

section Ula

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
local notation "E" => EuclideanSpace ℝ ι
local notation "F" => EuclideanSpace ℝ κ

/-- The Gaussian ULA bias and last-iterate bounds with the main theorem's
explicit constants for the inverse-problem posterior. -/
theorem inversePosterior_ula_first_order_explicit
    (A : E →L[ℝ] F) (y : F) (lam : ℝ≥0) (hlam : 0 < (lam : ℝ))
    (x₀ : E) (hMin : IsMinOn (inversePosterior A y lam) univ x₀) :
    let U := inversePosterior A y lam
    let L := inversePosteriorLipschitzBound A lam
    let d := finrank ℝ E
    let η := convexCoercivityRate U L x₀
    let a := convexUlaRadialExponent η
    let hmax := convexUlaMaxStep L η
    let γ := convexUlaBlockGamma η
    let B := convexUlaDriftBudget d η 1 hmax a
    let M := convexUlaRadialMoment d L η 1
    let β := convexULASecantBeta x₀ x₀ L η 1 a γ B
    let q := convexULASecantRate x₀ x₀ L η 1 a γ B
    let c := convexUlaDecayRate q
    let G := convexUlaDriftGridCap d L (2 * a) (convexUlaGibbsMoment d η 1)
    let C := convexUlaUpperConstant L G a β q M
    let cBias := convexUlaLowerConstant d L a M
    0 < a ∧ 0 < hmax ∧ 0 < c ∧ 0 < C ∧ 0 < cBias ∧
      ConvexUlaBounds U x₀ a c C cBias hmax := by
  have hL : 0 < (inversePosteriorLipschitzBound A lam : ℝ) := by
    unfold inversePosteriorLipschitzBound
    push_cast
    positivity
  exact convex_gibbs_ula_first_order_explicit (inversePosterior A y lam)
    (inversePosteriorLipschitzBound A lam) hL (inversePosterior_convex A y lam)
    (inversePosterior_differentiable A y lam) (inversePosterior_gradient_lipschitz A y lam)
    (inversePosterior_partition_finite A y lam hlam) x₀ hMin

end Ula

end ULA.Convex
