import UnadjustedLangevin.Convex.UniformBound
import UnadjustedLangevin.GaussianProposalDensity
import Mathlib.Topology.MetricSpace.Contracting

set_option linter.style.header false

/-! # Small-ball bounds for the Euler chain after a short fixed elapsed time

A Gaussian test can be pulled backwards through each ULA step by completing
the square and inverting the deterministic gradient map. The time restriction
keeps the accumulated inverse Lipschitz factor bounded uniformly in the step.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private def coldBump (s : ℝ) (y z : E) : ℝ :=
  Real.exp (-(1 / (2 * s)) * ‖z - y‖ ^ 2)

private lemma coldBump_le {s : ℝ} (hs : 0 < s) (y z : E) :
    ‖coldBump s y z‖ ≤ 1 := by
  unfold coldBump
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

private lemma coldBump_integrable {s : ℝ} (hs : 0 < s) (y : E)
    (μ : Measure E) [IsProbabilityMeasure μ] : Integrable (coldBump s y) μ :=
  (integrable_const (1 : ℝ)).mono' (by unfold coldBump; fun_prop)
    (ae_of_all _ (coldBump_le hs y))

private lemma cold_complete_square {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x y z : E) :
    -a * ‖z - x‖ ^ 2 + -b * ‖z - y‖ ^ 2 =
      -(a + b) * ‖z - (y + (a / (a + b)) • (x - y))‖ ^ 2 +
        -(a * b / (a + b)) * ‖x - y‖ ^ 2 := by
  have hp : 0 < a + b := by positivity
  rw [show z - x = z - y - (x - y) by abel, ← sub_sub,
    norm_sub_sq_real (z - y) (x - y),
    norm_sub_sq_real (z - y) ((a / (a + b)) • (x - y)), real_inner_smul_right,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp
  ring

private lemma cold_normalizer {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    radialGaussianNormalizer (H := E) a * radialGaussianIntegral (H := E) (a + b) =
      (Real.sqrt (a / (a + b))) ^ Fintype.card ι := by
  have hi (t : ℝ) (ht : 0 < t) :
      radialGaussianIntegral (H := E) t = (Real.sqrt (Real.pi / t)) ^ Fintype.card ι := by
    rw [radialGaussianIntegral, GaussianFourier.integral_rexp_neg_mul_sq_norm ht,
      finrank_euclideanSpace,
      show (Fintype.card ι : ℝ) / 2 = 1 / 2 * (Fintype.card ι : ℝ) by ring,
      Real.rpow_mul (by positivity), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  rw [radialGaussianNormalizer, hi _ ha, hi _ (by positivity), ← div_eq_inv_mul,
    ← div_pow, ← Real.sqrt_div (by positivity)]
  have hπ : 0 < Real.pi := Real.pi_pos
  rw [show Real.pi / (a + b) / (Real.pi / a) = a / (a + b) by field_simp]

private lemma cold_gaussian_step {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (x y : E) :
    (∫ ξ, coldBump s y (x + Real.sqrt (2 * h) • ξ) ∂stdGaussian E) =
      (Real.sqrt (s / (s + 2 * h))) ^ Fintype.card ι * coldBump (s + 2 * h) y x := by
  let a := 1 / (4 * h)
  let b := 1 / (2 * s)
  let m := y + (a / (a + b)) • (x - y)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hF : Measurable (fun ξ : E ↦ x + Real.sqrt (2 * h) • ξ) := by fun_prop
  have hf : Measurable (coldBump s y) := by unfold coldBump; fun_prop
  rw [← integral_map hF.aemeasurable hf.aestronglyMeasurable,
    gaussian_proposal_radial_density h hh]
  have hg : Measurable (radialGaussianDensity a x) := by unfold radialGaussianDensity; fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hg (ae_of_all _ fun _ ↦
    ENNReal.ofReal_lt_top)]
  have he (z : E) : (radialGaussianDensity a x z).toReal • coldBump s y z =
      radialGaussianNormalizer (H := E) a *
        (Real.exp (-(a + b) * ‖z - m‖ ^ 2) * coldBump (s + 2 * h) y x) := by
    rw [radialGaussianDensity, ENNReal.toReal_ofReal
      (mul_nonneg (radialGaussianNormalizer_pos a ha).le (Real.exp_nonneg _)), smul_eq_mul,
      mul_assoc, coldBump, ← Real.exp_add, cold_complete_square ha hb, Real.exp_add]
    have heq : a * b / (a + b) = 1 / (2 * (s + 2 * h)) := by
      unfold a b
      field_simp
      ring
    rw [heq]
    rfl
  simp_rw [he]
  rw [integral_const_mul, integral_mul_const,
    integral_sub_right_eq_self (fun z : E ↦ Real.exp (-(a + b) * ‖z‖ ^ 2)) m,
    ← mul_assoc]
  change radialGaussianNormalizer (H := E) a * radialGaussianIntegral (H := E) (a + b) * _ = _
  rw [cold_normalizer ha hb, show a / (a + b) = s / (s + 2 * h) by unfold a b; field_simp; ring]

/-- A small gradient step has an inverse with Lipschitz constant at most
(1 − hL)⁻¹, by the contraction mapping theorem. -/
private lemma cold_preimage (U : E → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
    {h : ℝ} (hh : 0 < h) (hsmall : h * (L : ℝ) < 1) (y : E) :
    ∃ w : E, ∀ z : E, (1 - h * (L : ℝ)) * ‖z - w‖ ≤ ‖z - h • gradient U z - y‖ := by
  let G (z : E) := y + h • gradient U z
  let K : ℝ≥0 := ⟨h * (L : ℝ), by positivity⟩
  have hlip (z w : E) : dist (G z) (G w) ≤ K * dist z w := by
    unfold G
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hh.le]
    change _ ≤ h * (L : ℝ) * dist z w
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hLip.dist_le_mul _ _) hh.le
  have hcont : ContractingWith K G := ⟨hsmall, LipschitzWith.of_dist_le_mul hlip⟩
  let w := ContractingWith.fixedPoint G hcont
  have he : G w = w := hcont.fixedPoint_isFixedPt
  refine ⟨w, fun z ↦ ?_⟩
  have hsum := (dist_triangle z (G z) w).trans (add_le_add le_rfl (by
    simpa only [he] using hlip z w : dist (G z) w ≤ K * dist z w))
  change dist z w ≤ dist z (G z) + h * (L : ℝ) * dist z w at hsum
  rw [dist_eq_norm, dist_eq_norm, show z - G z = z - h • gradient U z - y by
    unfold G; abel] at hsum
  linarith only [hsum]

private lemma cold_step_bound (U : E → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
    {h : ℝ} (hh : 0 < h) (hsmall : h * (L : ℝ) < 1)
    (μ : Measure E) [IsProbabilityMeasure μ] (y : E) (s : ℝ) (hs : 0 < s) :
    ∃ w : E, (∫ z, coldBump s y z ∂ulaLawStep U h μ) ≤
      (Real.sqrt (s / (s + 2 * h))) ^ Fintype.card ι *
        ∫ z, coldBump ((s + 2 * h) / (1 - h * (L : ℝ)) ^ 2) w z ∂μ := by
  obtain ⟨w, hw⟩ := cold_preimage U L hLip hh hsmall y
  let m (z : E) := z - h • gradient U z
  let b := 1 - h * (L : ℝ)
  have hb : 0 < b := sub_pos.mpr hsmall
  let s' := (s + 2 * h) / b ^ 2
  have hs' : 0 < s' := by unfold s'; positivity
  have hpt (z : E) : coldBump (s + 2 * h) y (m z) ≤ coldBump s' w z := by
    unfold coldBump
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ -(1 / (2 * (s + 2 * h))) * (b * ‖z - w‖) ^ 2 := by
        exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (by positivity) (hw z) _)
          (neg_nonpos.mpr (by positivity))
      _ = _ := by unfold s'; field_simp
  refine ⟨w, ?_⟩
  let F (p : E × E) := coldBump s y (malaProposal U h p.1 p.2)
  have hm : Measurable m := by
    unfold m
    exact (continuous_id.sub (hLip.continuous.const_smul h)).measurable
  have hf (a : ℝ) : Measurable (coldBump a y) := by unfold coldBump; fun_prop
  have hF : Integrable F (μ.prod (stdGaussian E)) :=
    (integrable_const (1 : ℝ)).mono' ((hf s).comp
      (malaProposal_measurable U h L hLip)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ coldBump_le hs y _)
  rw [ulaLawStep, integral_map (malaProposal_measurable U h L hLip).aemeasurable
    (hf s).aestronglyMeasurable, integral_prod F hF]
  change (∫ z, ∫ ξ, coldBump s y (m z + Real.sqrt (2 * h) • ξ) ∂stdGaussian E ∂μ) ≤ _
  simp_rw [cold_gaussian_step hh hs]
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi : Integrable (fun z ↦ coldBump (s + 2 * h) y (m z)) μ :=
    (integrable_const (1 : ℝ)).mono' ((hf _).comp hm).aestronglyMeasurable
      (ae_of_all _ fun z ↦ coldBump_le (by positivity) y (m z))
  exact integral_mono hi (coldBump_integrable hs' w μ) hpt

private lemma cold_integral_bound (U : E → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
    {h : ℝ} (hh : 0 < h) (hsmall : h * (L : ℝ) < 1)
    (n : ℕ) (x y : E) (s : ℝ) (hs : 0 < s) :
    (∫ z, coldBump s y z ∂((ulaLawStep U h)^[n] (Measure.dirac x))) ≤
      (Real.sqrt s / ((1 - h * (L : ℝ)) ^ n * Real.sqrt (s + 2 * (n : ℝ) * h))) ^
        Fintype.card ι := by
  induction n generalizing y s with
  | zero =>
    simp only [Function.iterate_zero_apply, integral_dirac, Nat.cast_zero, pow_zero,
      mul_zero, zero_mul, add_zero, one_mul, div_self (Real.sqrt_pos.mpr hs).ne', one_pow]
    exact (le_abs_self _).trans (coldBump_le hs y x)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac x) n
    obtain ⟨w, hw⟩ := cold_step_bound U L hLip hh hsmall
      ((ulaLawStep U h)^[n] (Measure.dirac x)) y s hs
    let b := 1 - h * (L : ℝ)
    have hb : 0 < b := sub_pos.mpr hsmall
    have hb1 : b ≤ 1 := sub_le_self _ (by positivity)
    let v := s + 2 * h
    have hv : 0 < v := by unfold v; positivity
    let s' := v / b ^ 2
    have hs' : 0 < s' := by unfold s'; positivity
    have hsle : s + 2 * ((n + 1 : ℕ) : ℝ) * h ≤ s' + 2 * (n : ℝ) * h := by
      have hvs : v ≤ s' := le_div_self hv.le (by positivity) (pow_le_one₀ hb.le hb1)
      unfold v at hvs
      push_cast
      linarith only [hvs]
    apply (hw.trans (mul_le_mul_of_nonneg_left (ih w s' hs') (by positivity))).trans
    rw [← mul_pow]
    change (Real.sqrt (s / v) * (Real.sqrt s' / (b ^ n * Real.sqrt (s' + 2 * (n : ℝ) * h)))) ^
        Fintype.card ι ≤ _
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ = Real.sqrt s / (b ^ (n + 1) * Real.sqrt (s' + 2 * (n : ℝ) * h)) := by
        have hr : Real.sqrt s' = Real.sqrt v / b := by
          unfold s'
          rw [Real.sqrt_div hv.le, Real.sqrt_sq hb.le]
        rw [Real.sqrt_div hs.le, hr, pow_succ]
        have hv' := Real.sqrt_pos.mpr hv
        field_simp
      _ ≤ Real.sqrt s / (b ^ (n + 1) * Real.sqrt (s + 2 * ((n + 1 : ℕ) : ℝ) * h)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsle) (by positivity)

private lemma cold_ball_bound (μ : Measure E) [IsProbabilityMeasure μ] (y : E)
    (r : ℝ) (hr : 0 < r) :
    μ.real (Metric.closedBall y r) ≤ Real.exp 1 * ∫ z, coldBump (r ^ 2) y z ∂μ := by
  rw [← integral_indicator_one measurableSet_closedBall, ← integral_const_mul]
  apply integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_closedBall)
    ((coldBump_integrable (by positivity) y μ).const_mul _)
  intro z
  by_cases hz : z ∈ Metric.closedBall y r
  · rw [Set.indicator_of_mem hz]
    change 1 ≤ Real.exp 1 * coldBump (r ^ 2) y z
    rw [coldBump, ← Real.exp_add, Real.one_le_exp_iff]
    have hzr : ‖z - y‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hle := pow_le_pow_left₀ (norm_nonneg _) hzr 2
    field_simp
    nlinarith
  · rw [Set.indicator_of_notMem hz]
    unfold coldBump
    positivity

/-- At any sufficiently short elapsed time between t and 2t, the ULA law
of a point assigns every closed ball of radius r mass at most C(t) rᵈ.
The constant is independent of the point, the ball, and the step size. -/
theorem convex_ula_cold_smoothing_explicit (U : E → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) :
    ∀ t : ℝ, 0 < t → t ≤ 1 / (4 * ((L : ℝ) + 1)) →
      let C := Real.exp 1 * (2 / Real.sqrt t) ^ Fintype.card ι
      0 < C ∧
      ∀ h : ℝ, 0 < h → h ≤ t → ∀ n : ℕ, t ≤ (n : ℝ) * h → (n : ℝ) * h ≤ 2 * t →
      ∀ (x y : E) (r : ℝ), 0 < r →
      ((ulaLawStep U h)^[n] (Measure.dirac x)).real (Metric.closedBall y r) ≤
        C * r ^ Fintype.card ι := by
  intro t ht hts C
  refine ⟨by unfold C; positivity, ?_⟩
  unfold C
  intro h hh hht n hn hn' x y r hr
  have htL : t * (L : ℝ) ≤ 1 / 4 := by
    linarith only [(le_div_iff₀ (by positivity)).mp hts, ht]
  have hsmall : h * (L : ℝ) < 1 := by
    linarith only [mul_le_mul_of_nonneg_right hht L.coe_nonneg, htL]
  have hnL : (n : ℝ) * h * (L : ℝ) ≤ 1 / 2 := by
    linarith only [mul_le_mul_of_nonneg_right hn' L.coe_nonneg, htL]
  have hb : 1 / 2 ≤ (1 - h * (L : ℝ)) ^ n := by
    rw [sub_eq_add_neg]
    exact le_trans (by linarith only [hnL])
      (one_add_mul_le_pow (show -2 ≤ -(h * (L : ℝ)) by linarith) n)
  have := ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac x) n
  apply (cold_ball_bound _ y r hr).trans
  rw [mul_assoc, ← mul_pow, show 2 / Real.sqrt t * r = r / (1 / 2 * Real.sqrt t) by
    field_simp]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  apply (cold_integral_bound U L hLip hh hsmall n x y (r ^ 2) (by positivity)).trans
  rw [Real.sqrt_sq hr.le]
  apply pow_le_pow_left₀ (div_nonneg hr.le (mul_nonneg (by linarith only [hb])
    (Real.sqrt_nonneg _)))
  apply div_le_div_of_nonneg_left hr.le (by positivity)
  exact mul_le_mul hb (Real.sqrt_le_sqrt (by linarith only [hn, ht, sq_nonneg r]))
    (Real.sqrt_nonneg _) (by linarith only [hb])

theorem convex_ula_cold_smoothing (U : E → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) :
    ∃ s : ℝ, 0 < s ∧ ∀ t : ℝ, 0 < t → t ≤ s → ∃ C : ℝ, 0 < C ∧
      ∀ h : ℝ, 0 < h → h ≤ t → ∀ n : ℕ, t ≤ (n : ℝ) * h → (n : ℝ) * h ≤ 2 * t →
      ∀ (x y : E) (r : ℝ), 0 < r →
      ((ulaLawStep U h)^[n] (Measure.dirac x)).real (Metric.closedBall y r) ≤
        C * r ^ Fintype.card ι := by
  exact ⟨1 / (4 * ((L : ℝ) + 1)), by positivity,
    fun t ht hts ↦ ⟨_, convex_ula_cold_smoothing_explicit U L hLip t ht hts⟩⟩

end ULA.Convex
