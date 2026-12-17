import UnadjustedLangevin.Convex.FlatGaussianScale

set_option linter.style.header false

/-! # The initialization obstruction from translated unit Gaussians

All targets have the same curvature, smoothness, covariance and partition
function. The ULA start at zero is fixed throughout the family.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

/-- A unit-curvature quadratic with center `m`. -/
def translatedGaussianPotential (m x : ℝ) := (x - m) ^ 2 / 2

theorem translatedGaussian_hasGradientAt (m x : ℝ) :
    HasGradientAt (translatedGaussianPotential m) (x - m) x := by
  have h := (((hasDerivAt_id x).sub_const m).pow 2).div_const 2
  apply HasDerivAt.hasGradientAt'
  change HasDerivAt (fun y : ℝ ↦ (y - m) ^ 2 / 2) _ x
  convert! h using 1
  simp

theorem translatedGaussian_gradient (m x : ℝ) :
    gradient (translatedGaussianPotential m) x = x - m :=
  (translatedGaussian_hasGradientAt m x).gradient

theorem translatedGaussian_gradient_lipschitz (m : ℝ) :
    LipschitzWith 1 (gradient (translatedGaussianPotential m)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp [translatedGaussian_gradient, Real.dist_eq]

theorem translatedGaussian_strongConvex (m : ℝ) :
    StrongConvexOn univ 1 (translatedGaussianPotential m) := by
  rw [strongConvexOn_iff_convex]
  have he : (fun x : ℝ ↦ translatedGaussianPotential m x - 1 / 2 * ‖x‖ ^ 2) =
      fun x ↦ -m * x + m ^ 2 / 2 := by
    funext x
    simp [translatedGaussianPotential, Real.norm_eq_abs, sq_abs]
    ring
  rw [he]
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b _ _ hab
  simp only [smul_eq_mul]
  apply le_of_eq
  linear_combination -(m ^ 2 / 2) * hab

/-- The partition function and normalized Gibbs law of every translate. -/
theorem translatedGaussian_gibbs (m : ℝ) :
    gibbsPartition (translatedGaussianPotential m) = ENNReal.ofReal (Real.sqrt (2 * Real.pi)) ∧
      gibbsMeasure (translatedGaussianPotential m) = gaussianReal m 1 := by
  let D := Real.sqrt (2 * Real.pi)
  have hD : 0 < D := Real.sqrt_pos.mpr (by positivity)
  let c := ENNReal.ofReal D
  have hc : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hD
  have hcf : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hw : gibbsWeight (translatedGaussianPotential m) = c • gaussianPDF m 1 := by
    funext x
    change ENNReal.ofReal _ = ENNReal.ofReal D * ENNReal.ofReal (gaussianPDFReal m 1 x)
    rw [← ENNReal.ofReal_mul hD.le]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, D, translatedGaussianPotential,
      neg_div]
    rw [← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul]
  have hZ : gibbsPartition (translatedGaussianPotential m) = c := by
    rw [gibbsPartition, hw]
    change (∫⁻ x, c * gaussianPDF m 1 x) = c
    rw [lintegral_const_mul _ (measurable_gaussianPDF _ _),
      lintegral_gaussianPDF_eq_one _ one_ne_zero,
      mul_one]
  refine ⟨hZ, ?_⟩
  rw [gibbsMeasure, hZ, hw, withDensity_smul _ (measurable_gaussianPDF _ _),
    smul_smul, ENNReal.inv_mul_cancel hc hcf, one_smul, gaussianReal_of_var_ne_zero _ one_ne_zero]

private theorem translatedGaussian_centered_moments_step (m h : ℝ) (hh : 0 < h)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    let ν := ulaLawStep (translatedGaussianPotential m) h μ
    (∫ x, x - m ∂ν) = (1 - h) * (∫ x, x - m ∂μ) ∧
      (∫ x, ‖x - m‖ ^ 2 ∂ν) = (1 - h) ^ 2 * (∫ x, ‖x - m‖ ^ 2 ∂μ) + 2 * h := by
  let U := translatedGaussianPotential m
  let F (p : ℝ × ℝ) := malaProposal U h p.1 p.2
  let Y := fun x : ℝ ↦ x - m
  let Q := stdGaussian ℝ
  have hF : Measurable F := malaProposal_measurable U h 1 (translatedGaussian_gradient_lipschitz m)
  have hform (p : ℝ × ℝ) : F p - m = (1 - h) * Y p.1 + Real.sqrt (2 * h) * p.2 := by
    simp only [F, U, malaProposal, translatedGaussian_gradient, smul_eq_mul, Y]
    ring
  have hY : MemLp Y 2 μ := hμ.sub (memLp_const m)
  constructor
  · change (∫ x, x - m ∂(μ.prod Q).map F) = _
    rw [integral_map hF.aemeasurable (by fun_prop)]
    simp_rw [hform]
    have hi : Integrable Y μ := hY.integrable (by norm_num)
    have hz : Integrable (fun z : ℝ ↦ z) Q := IsGaussian.integrable_id
    rw [integral_add ((hi.comp_fst Q).const_mul _) ((hz.comp_snd μ).const_mul _),
      integral_const_mul, integral_const_mul, integral_fun_fst (μ := μ) (ν := Q) Y,
      integral_fun_snd (μ := μ) (ν := Q) (fun z : ℝ ↦ z), integral_id_stdGaussian]
    simp [Y]
  · change (∫ x, ‖x - m‖ ^ 2 ∂(μ.prod Q).map F) = _
    rw [integral_map hF.aemeasurable (by fun_prop)]
    simp_rw [hform]
    simpa only [smul_eq_mul, Real.sq_sqrt (show 0 ≤ 2 * h by positivity),
      Module.finrank_self, Nat.cast_one, mul_one] using
      LSI.integral_norm_sq_affine_stdGaussian μ Y hY (1 - h) (Real.sqrt (2 * h))

private theorem translatedGaussian_log_lower {m h ε : ℝ} (hh : 0 < h)
    (hε : 0 < ε) (hε₁ : ε ≤ 1 / 16) (hcap : h ≤ 4 * ε)
    (N : ℕ) (hm : |m| * |1 - h| ^ N ≤ ε) :
    Real.log (|m| / ε) / (8 * ε) ≤ (N : ℝ) := by
  by_cases hm0 : m = 0
  · simp [hm0]
  have hbase : 0 < 1 - h := by linarith
  have hmpos : 0 < |m| := abs_pos.mpr hm0
  rw [abs_of_pos hbase] at hm
  have he := Real.log_le_log (mul_pos hmpos (pow_pos hbase _)) hm
  rw [Real.log_mul hmpos.ne' (pow_ne_zero _ hbase.ne'), Real.log_pow] at he
  have hx : (1 - h)⁻¹ ≤ 1 + 2 * h := by
    rw [← one_div, div_le_iff₀ hbase]
    nlinarith only [mul_nonneg hh.le (show 0 ≤ 1 - 2 * h by linarith)]
  have hl : -(8 * ε) ≤ Real.log (1 - h) := by
    linarith only [Real.one_sub_inv_le_log_of_pos hbase, hx, hcap]
  rw [Real.log_div hmpos.ne' hε.ne', div_le_iff₀ (by positivity)]
  linarith only [he, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N)]

private theorem translatedGaussian_ula_memLp (m h : ℝ) (n : ℕ) :
    MemLp id 2 ((ulaLawStep (translatedGaussianPotential m) h)^[n] (Measure.dirac 0)) := by
  let U := translatedGaussianPotential m
  have hL := translatedGaussian_gradient_lipschitz m
  induction n with
  | zero =>
    apply (integrable_norm_rpow_iff (p := 2) measurable_id.aestronglyMeasurable
      (by norm_num) (by norm_num)).mp
    exact integrable_dirac (by simp)
  | succ n ih =>
    have := ulaLawStep_iterate_isProbability U 1 hL h (Measure.dirac 0) n
    rw [Function.iterate_succ_apply']
    exact ulaLawStep_memLp_two U 1 hL h _ ih

/-- The exact signed bias of the ULA mean when the start is zero. -/
theorem translatedGaussian_ula_centered_mean (m h : ℝ) (hh : 0 < h) (n : ℕ) :
    (∫ x, x - m ∂(ulaLawStep (translatedGaussianPotential m) h)^[n] (Measure.dirac 0)) =
      -m * (1 - h) ^ n := by
  let U := translatedGaussianPotential m
  induction n with
  | zero => simp
  | succ n ih =>
    have := ulaLawStep_iterate_isProbability U 1 (translatedGaussian_gradient_lipschitz m) h
      (Measure.dirac 0) n
    rw [Function.iterate_succ_apply', (translatedGaussian_centered_moments_step m h hh _
      (translatedGaussian_ula_memLp m h n)).1, ih, pow_succ]
    ring

/-- At any persistently accurate step size, the time to reach a translated
unit Gaussian grows at least logarithmically in the distance of its mean
from the fixed start. No upper bound on the input step size is assumed. -/
theorem translatedGaussian_persistent_iteration_lower (m : ℝ) {h ε : ℝ}
    (hh : 0 < h) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 16) (N : ℕ)
    (hacc : ∀ n ≥ N, wasserstein2
      ((ulaLawStep (translatedGaussianPotential m) h)^[n] (Measure.dirac 0))
      (gibbsMeasure (translatedGaussianPotential m)) ≤ ENNReal.ofReal ε) :
    h ≤ 4 * ε ∧ |m| * |1 - h| ^ N ≤ ε ∧ Real.log (|m| / ε) / (8 * ε) ≤ (N : ℝ) := by
  let U := translatedGaussianPotential m
  let ν := fun n : ℕ ↦ (ulaLawStep U h)^[n] (Measure.dirac (0 : ℝ))
  let π := gaussianReal m 1
  let P := ContinuousLinearMap.id ℝ ℝ
  have hL := translatedGaussian_gradient_lipschitz m
  have hprob (n : ℕ) : IsProbabilityMeasure (ν n) := ulaLawStep_iterate_isProbability U 1 hL h _ n
  have hmem (n : ℕ) : MemLp id 2 (ν n) := translatedGaussian_ula_memLp m h n
  have hcent (n : ℕ) : MemLp (fun x ↦ P x - m) 2 (ν n) := by
    let := hprob n
    exact (hmem n).sub (memLp_const m)
  have hpπ : MemLp id 2 π := memLp_id_gaussianReal' 2 (by norm_num)
  have hW (n : ℕ) (hn : N ≤ n) :
      wasserstein2 (ν n) π ≠ ⊤ ∧ wasserstein2Real (ν n) π ≤ ε := by
    have he := hacc n hn
    rw [(translatedGaussian_gibbs m).2] at he
    refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top he, ?_⟩
    simpa only [ENNReal.toReal_ofReal hε.le, wasserstein2Real] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  have hct : Hilbert.projectedRMS π P m ≤ ENNReal.ofReal 1 := by
    apply Hilbert.projectedRMS_le_of_secondMoment π P m 1 zero_le_one
      (hpπ.sub (memLp_const m))
    have hv := variance_fun_id_gaussianReal (μ := m) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa [P, π, Real.norm_eq_abs, sq_abs] using hv.le
  let M := fun i : ℕ ↦ ∫ x, ‖x - m‖ ^ 2 ∂ν (N + i)
  have hbound (i : ℕ) : M i ≤ (ε + 1) ^ 2 := by
    obtain ⟨hfin, he⟩ := hW (N + i) (Nat.le_add_right ..)
    have hr := Hilbert.projectedRMSReal_le_wasserstein2Real_add P ContinuousLinearMap.norm_id_le
      m 1 zero_le_one hfin hct
    rw [Hilbert.projectedRMSReal_eq_sqrt_integral _ _ _ (hcent (N + i)).eLpNorm_ne_top] at hr
    exact (Real.sqrt_le_iff.mp (hr.trans (add_le_add_left he 1))).2
  have hrec (i : ℕ) : M (i + 1) = (1 - h) ^ 2 * M i + 2 * h := by
    let := hprob (N + i)
    simpa only [M, ν, ← Nat.add_assoc, Function.iterate_succ_apply'] using
      (translatedGaussian_centered_moments_step m h hh (ν (N + i)) (hmem _)).2
  have hc := affine_variance_ceiling M (by positivity : 0 < 2 * h)
    (fun i ↦ integral_nonneg (fun _ ↦ sq_nonneg _)) hbound hrec
  have hceil : 1 ≤ (1 - h / 2) * (ε + 1) ^ 2 := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * h)).mp
    nlinarith only [hc]
  have hst : h < 2 := by
    by_contra! hge
    nlinarith only [hceil, mul_nonpos_of_nonpos_of_nonneg
      (show 1 - h / 2 ≤ 0 by linarith) (sq_nonneg (ε + 1))]
  have hroot : 1 ≤ (1 - h / 4) * (ε + 1) := by
    apply (sq_le_sq₀ zero_le_one (mul_nonneg (by linarith) (by positivity))).mp
    rw [one_pow, mul_pow]
    apply hceil.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [sq_nonneg h]
  have hcap : h ≤ 4 * ε := by nlinarith only [hroot, mul_nonneg hh.le hε.le]
  have hgap : |m| * |1 - h| ^ N ≤ ε := by
    let := hprob N
    have htest : LipschitzWith 1 (fun x : ℝ ↦ x - m) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp [Real.dist_eq]
    have hw := ProximalLangevin.integral_lipschitz_wasserstein2 (ν N) π (hmem N) hpπ htest
    have hπmean : (∫ x, x - m ∂π) = 0 := by
      have hi : Integrable (fun x : ℝ ↦ x) π := IsGaussian.integrable_id
      rw [integral_sub hi (integrable_const m)]
      simp [π]
    rw [hπmean, sub_zero, Real.norm_eq_abs, NNReal.coe_one, one_mul] at hw
    change |∫ x, x - m ∂(ulaLawStep (translatedGaussianPotential m) h)^[N]
      (Measure.dirac 0)| ≤ _ at hw
    rw [translatedGaussian_ula_centered_mean m h hh N, abs_mul, abs_neg, abs_pow] at hw
    exact hw.trans (hW N le_rfl).2
  exact ⟨hcap, hgap, translatedGaussian_log_lower hh hε hε₁ hcap N hgap⟩

/-- No iteration count uniform over translated unit Gaussians ensures
persistent accuracy from zero, even if the fixed step can depend on the target. -/
theorem translatedGaussian_no_uniform_persistent_count {ε : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1 / 16) (N : ℕ) :
    ∃ m : ℝ, ∀ h : ℝ, 0 < h → ∃ n ≥ N, ENNReal.ofReal ε < wasserstein2
      ((ulaLawStep (translatedGaussianPotential m) h)^[n] (Measure.dirac 0))
      (gibbsMeasure (translatedGaussianPotential m)) := by
  let t := 8 * ε * ((N : ℝ) + 1)
  let m := ε * Real.exp t
  refine ⟨m, fun h hh ↦ ?_⟩
  by_contra! ha
  have hN := (translatedGaussian_persistent_iteration_lower m hh hε hε₁ N ha).2.2
  have hratio : |m| / ε = Real.exp t := by
    rw [abs_of_pos (show 0 < m from mul_pos hε (Real.exp_pos _))]
    dsimp only [m]
    field_simp
  rw [hratio, Real.log_exp, div_le_iff₀ (by positivity)] at hN
  dsimp only [t] at hN
  linarith only [hN, hε]

end ULA.Convex
