import UnadjustedLangevin.Convex.Harris
import UnadjustedLangevin.MALACoupling
import UnadjustedLangevin.Convex.GaussianBridge
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Order.Interval.Finset.Fin

set_option linter.style.header false

/-!
# Integrating Gaussian bridge estimates for a compact lower bound
-/

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace ULA.Convex

variable {Ω H : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- The compact lower bound can be built by iterating the one-step
inequality against the centered Gaussian proposal. Its endpoint potential
factors telescope along the free Gaussian walk. -/
theorem convex_ula_proposal_dominates_tilted_walk (U : H → ℝ)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (h : ℝ) (hh : 0 < h) (x : H) :
    ((stdGaussian H).map (fun ξ ↦ x + Real.sqrt (2 * h) • ξ)).withDensity
      (fun y ↦ ENNReal.ofReal (Real.exp ((U x - U y) / 2 -
        h / 4 * ‖gradient U x‖ ^ 2))) ≤
    (stdGaussian H).map (fun ξ ↦ x - h • gradient U x + Real.sqrt (2 * h) • ξ) := by
  rw [gaussian_proposal_density h hh x, gaussian_proposal_density h hh (x - h • gradient U x)]
  have hGauss : Measurable (gaussianProposalDensity h x) := by
    unfold gaussianProposalDensity
    fun_prop
  have hUc := hU.continuous
  have hTilt : Measurable (fun y ↦ ENNReal.ofReal (Real.exp ((U x - U y) / 2 -
        h / 4 * ‖gradient U x‖ ^ 2))) := by fun_prop
  rw [← withDensity_mul volume hGauss hTilt]
  apply withDensity_mono
  refine Eventually.of_forall fun y ↦ ?_
  let z (i : ℕ) := if i = 0 then x else y
  simpa only [Finset.range_one, Finset.prod_singleton, Finset.sum_singleton, zero_add,
    Pi.mul_apply, z, ite_eq_left rfl, ite_eq_right (by norm_num : (1 : ℕ) ≠ 0), ite_true] using
    convex_gaussian_bridge_density_product_lower U hconv hU h hh z 1

/-- The exponential discount associated with the path energy is bounded from
below by its averaged energy on the endpoint event. -/
theorem restricted_lintegral_exp_neg_lower (P : Measure Ω) [IsFiniteMeasure P]
    (s : Set Ω) (f : Ω → ℝ) (hf : IntegrableOn f s P)
    (hnonneg : ∀ᵐ ω ∂P.restrict s, 0 ≤ f ω) (C : ℝ)
    (hmean : (∫ ω in s, f ω ∂P) ≤ C * P.real s) :
    ENNReal.ofReal (Real.exp (-C)) * P s ≤ ∫⁻ ω in s, ENNReal.ofReal (Real.exp (-f ω)) ∂P := by
  have hexpInt : IntegrableOn (fun ω ↦ Real.exp (-f ω)) s P :=
    Integrable.of_bound
      (Real.continuous_exp.comp_aestronglyMeasurable hf.aestronglyMeasurable.neg) 1
      (hnonneg.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
        exact Real.exp_le_exp.mpr (neg_nonpos.mpr hω))
  rw [← ofReal_integral_eq_lintegral_ofReal hexpInt
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _),
    ← ofReal_measureReal (measure_ne_top P s), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hlin := integral_mono_ae
    ((((integrable_const (C + 1)).sub hf).const_mul (Real.exp (-C)))) hexpInt
    (Eventually.of_forall fun ω ↦ show Real.exp (-C) * (C + 1 - f ω) ≤ Real.exp (-f ω) from by
      rw [show -f ω = -C + (C - f ω) by ring, Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      simpa only [sub_add_eq_add_sub] using Real.add_one_le_exp (C - f ω))
  rw [integral_const_mul] at hlin
  simp only [Pi.sub_apply] at hlin
  rw [integral_sub (integrable_const _) hf, setIntegral_const, smul_eq_mul] at hlin
  exact (mul_le_mul_of_nonneg_left (by nlinarith only [hmean]) (Real.exp_nonneg _)).trans hlin

omit [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H] in
/-- An independent bridge residual contributes its full second
moment multiplied by the probability of any measurable endpoint event. -/
theorem indepFun_setIntegral_norm_sq (P : Measure Ω) [IsProbabilityMeasure P]
    (R E : Ω → H) (hR : Measurable R) (hE : Measurable E) (hindep : IndepFun R E P)
    (s : Set H) (hs : MeasurableSet s) :
    (∫ ω in E ⁻¹' s, ‖R ω‖ ^ 2 ∂P) = (∫ ω, ‖R ω‖ ^ 2 ∂P) * P.real (E ⁻¹' s) := by
  let I : H → ℝ := s.indicator (fun _ ↦ 1)
  have hI : Measurable I := measurable_const.indicator hs
  have hNorm : Measurable (fun z : H ↦ ‖z‖ ^ 2) := by fun_prop
  have hmul := (hindep.comp hNorm hI).integral_mul_eq_mul_integral
    ((hNorm.comp hR).aestronglyMeasurable) ((hI.comp hE).aestronglyMeasurable)
  have hfun (ω : Ω) :
      ((fun ω ↦ ‖R ω‖ ^ 2) * (I ∘ E)) ω =
        (E ⁻¹' s).indicator (fun ω ↦ ‖R ω‖ ^ 2) ω := by
    by_cases hω : E ω ∈ s <;> simp [I, hω]
  change (∫ ω, ((fun ω ↦ ‖R ω‖ ^ 2) * (I ∘ E)) ω ∂P) =
    (∫ ω, ‖R ω‖ ^ 2 ∂P) * (∫ ω, I (E ω) ∂P) at hmul
  simp_rw [hfun, integral_indicator (hE hs)] at hmul
  have hendpoint : (∫ ω, I (E ω) ∂P) = P.real (E ⁻¹' s) := by
    change (∫ ω, ((E ⁻¹' s).indicator (fun _ ↦ (1 : ℝ))) ω ∂P) = _
    rw [integral_indicator (hE hs), setIntegral_const, smul_eq_mul, mul_one]
  rwa [hendpoint] at hmul


/-- A shared density lower bound for free Gaussian proposals with time in `[1/2, 2]`. -/
def convexGaussianBlockDensityLower (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (R : ℝ) : ℝ :=
  gaussianProposalNormalizer (H := H) 2 * Real.exp (-2 * R ^ 2)

omit [CompleteSpace H] in
/-- The free Gaussian block density bound in terms of the dimension. -/
theorem convexGaussianBlockDensityLower_eq_rpow (R : ℝ) :
    convexGaussianBlockDensityLower H R =
      (8 * Real.pi) ^ (-(Module.finrank ℝ H : ℝ) / 2) * Real.exp (-2 * R ^ 2) := by
  unfold convexGaussianBlockDensityLower gaussianProposalNormalizer radialGaussianNormalizer
    radialGaussianIntegral
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / (4 * 2))]
  rw [show Real.pi / (1 / (4 * 2)) = 8 * Real.pi by ring]
  rw [show -(Module.finrank ℝ H : ℝ) / 2 = -((Module.finrank ℝ H : ℝ) / 2) by ring,
    Real.rpow_neg (by positivity)]

omit [CompleteSpace H] in
/-- Free Gaussian proposals satisfy the explicit density lower bound on the ball. -/
theorem gaussian_walk_proposal_compact_lower_explicit (c : H) (R : ℝ) :
    0 < convexGaussianBlockDensityLower H R ∧
      ∀ (τ : ℝ), 1 / 2 ≤ τ → τ ≤ 2 → ∀ x ∈ closedBall c R,
        ENNReal.ofReal (convexGaussianBlockDensityLower H R) • volume.restrict (closedBall c R) ≤
          (stdGaussian H).map (fun ξ ↦ x + Real.sqrt (2 * τ) • ξ) := by
  refine ⟨mul_pos (gaussianProposalNormalizer_pos 2 (by norm_num)) (Real.exp_pos _), ?_⟩
  intro τ hτ₀ hτ₁ x hx
  have hτ : 0 < τ := by linarith only [hτ₀]
  have hratio : (1 : ℝ) / (4 * 2) ≤ 1 / (4 * τ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hτ₁])
  have hn : gaussianProposalNormalizer (H := H) 2 ≤ gaussianProposalNormalizer (H := H) τ := by
    unfold gaussianProposalNormalizer radialGaussianNormalizer
    apply (inv_le_inv₀ (radialGaussianIntegral_pos (H := H) _ (by positivity))
      (radialGaussianIntegral_pos (H := H) _ (by positivity))).mpr
    unfold radialGaussianIntegral
    refine integral_mono (integrable_exp_neg_mul_norm_sq _ (by positivity))
      (integrable_exp_neg_mul_norm_sq _ (by positivity)) (fun y ↦ ?_)
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hratio (sq_nonneg ‖y‖)]
  rw [gaussian_proposal_density τ hτ x, ← withDensity_const,
    ← withDensity_indicator measurableSet_closedBall]
  apply withDensity_mono
  refine Eventually.of_forall fun y ↦ ?_
  by_cases hy : y ∈ closedBall c R
  · rw [indicator_of_mem hy, gaussianProposalDensity, convexGaussianBlockDensityLower]
    have hydist : ‖y - x‖ ≤ 2 * R := by
      rw [← dist_eq_norm]
      exact (dist_triangle y c x).trans (by
        have hcx := mem_closedBall.mp hx
        have hyc := mem_closedBall.mp hy
        rw [dist_comm] at hcx
        linarith only [hcx, hyc])
    have hsq := pow_le_pow_left₀ (norm_nonneg (y - x)) hydist 2
    have hquad : ‖y - x‖ ^ 2 / (4 * τ) ≤ 2 * R ^ 2 := by
      apply (div_le_iff₀ (show 0 < 4 * τ by positivity)).mpr
      nlinarith only [hsq, mul_le_mul_of_nonneg_right hτ₀ (sq_nonneg R)]
    have hrad : Real.exp (-2 * R ^ 2) ≤ Real.exp (-‖y - x‖ ^ 2 / (4 * τ)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div]
      linarith only [hquad]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul hn hrad (Real.exp_nonneg _)
      (gaussianProposalNormalizer_pos τ hτ).le)
  · rw [indicator_of_notMem hy]
    exact zero_le

omit [CompleteSpace H] in
/-- Free Gaussian proposals at times in a fixed positive interval have
a common density lower bound over pairs of points of a compact ball. -/
theorem gaussian_walk_proposal_compact_lower (c : H) (R : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (τ : ℝ), 1 / 2 ≤ τ → τ ≤ 2 → ∀ x ∈ closedBall c R,
      ENNReal.ofReal κ • volume.restrict (closedBall c R) ≤
        (stdGaussian H).map (fun ξ ↦ x + Real.sqrt (2 * τ) • ξ) := by
  exact ⟨convexGaussianBlockDensityLower H R, gaussian_walk_proposal_compact_lower_explicit c R⟩

/-- The one-step expectation along a free Gaussian walk with the
lower-bound density factor. -/
def convexTiltedWalkExpectation (U : H → ℝ) (h : ℝ) (f : H → ℝ≥0∞) (x : H) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (Real.exp ((U x - U (x + Real.sqrt (2 * h) • ξ)) / 2 -
    h / 4 * ‖gradient U x‖ ^ 2)) * f (x + Real.sqrt (2 * h) • ξ) ∂stdGaussian H

private theorem convexTiltedWalkExpectation_measurable (U : H → ℝ) (h : ℝ)
    (hU : Continuous U) (hg : Continuous (gradient U)) (f : H → ℝ≥0∞) (hf : Measurable f) :
    Measurable (convexTiltedWalkExpectation U h f) := by
  apply Measurable.lintegral_prod_right
  have ht : Measurable (fun p : H × H ↦
    ENNReal.ofReal (Real.exp ((U p.1 - U (p.1 + Real.sqrt (2 * h) • p.2)) / 2 -
      h / 4 * ‖gradient U p.1‖ ^ 2))) := by fun_prop
  exact ht.mul (hf.comp (by fun_prop))

private def ulaExpectation (U : H → ℝ) (h : ℝ) (f : H → ℝ≥0∞) (x : H) : ℝ≥0∞ :=
  ∫⁻ ξ, f (malaProposal U h x ξ) ∂stdGaussian H

private theorem ulaExpectation_measurable (U : H → ℝ) (h : ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (f : H → ℝ≥0∞) (hf : Measurable f) :
    Measurable (ulaExpectation U h f) := by
  apply Measurable.lintegral_prod_right
  exact hf.comp (malaProposal_measurable U h L hLip)

private theorem lintegral_ulaLawStep_ulaExpectation (U : H → ℝ) (h : ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (μ : Measure H) (f : H → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂ulaLawStep U h μ = ∫⁻ x, ulaExpectation U h f x ∂μ := by
  let F (p : H × H) := malaProposal U h p.1 p.2
  have hF : Measurable F := malaProposal_measurable U h L hLip
  unfold ulaLawStep ulaExpectation
  rw [lintegral_map hf hF]
  exact lintegral_prod (fun p ↦ f (F p)) (hf.comp hF).aemeasurable

private theorem convexTiltedWalkExpectation_le_ulaExpectation (U : H → ℝ) (h : ℝ)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U) (hh : 0 < h)
    (f : H → ℝ≥0∞) (hf : Measurable f) (x : H) :
    convexTiltedWalkExpectation U h f x ≤ ulaExpectation U h f x := by
  let W (y : H) := ENNReal.ofReal (Real.exp ((U x - U y) / 2 -
    h / 4 * ‖gradient U x‖ ^ 2))
  let G : Measure H := (stdGaussian H).map (fun ξ ↦ x + Real.sqrt (2 * h) • ξ)
  let K : Measure H := (stdGaussian H).map (fun ξ ↦ malaProposal U h x ξ)
  have hsub : G.withDensity W ≤ K :=
    convex_ula_proposal_dominates_tilted_walk U hconv hU h hh x
  have hWeight : Measurable W := by have := hU.continuous; unfold W; fun_prop
  have hG : Measurable (fun ξ : H ↦ x + Real.sqrt (2 * h) • ξ) := by fun_prop
  have hK : Measurable (fun ξ : H ↦ malaProposal U h x ξ) := by unfold malaProposal; fun_prop
  have h := lintegral_mono' hsub (le_refl f)
  rw [lintegral_withDensity_eq_lintegral_mul G hWeight hf] at h
  dsimp only [G, K] at h
  have hWF : Measurable (W * f) := hWeight.mul hf
  rw [lintegral_map hWF hG, lintegral_map hf hK] at h
  exact h

/-- Integrating nonnegative endpoint tests against the tilted Gaussian walk
gives a lower bound for the iterated ULA law. -/
theorem convex_iterate_tilted_walk_expectation_le_ula (U : H → ℝ) (h : ℝ)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U) (hh : 0 < h)
    (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
    (n : ℕ) (μ : Measure H) (f : H → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, ((convexTiltedWalkExpectation U h)^[n] f) x ∂μ ≤
      ∫⁻ x, f x ∂((ulaLawStep U h)^[n] μ) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply (convexTiltedWalkExpectation U h),
      Function.iterate_succ_apply' (ulaLawStep U h),
      lintegral_ulaLawStep_ulaExpectation U h L hLip _ _ hf]
    have hMono {p q : H → ℝ≥0∞} (hpq : p ≤ q) (k : ℕ) :
        (convexTiltedWalkExpectation U h)^[k] p ≤
          (convexTiltedWalkExpectation U h)^[k] q := by
      induction k with
      | zero => exact hpq
      | succ k hk =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        intro x
        exact lintegral_mono fun ξ ↦ mul_le_mul_right (hk _) _
    have hstep := convexTiltedWalkExpectation_le_ulaExpectation U h hconv hU hh f hf
    exact (lintegral_mono (hMono hstep n)).trans
      (ih _ (ulaExpectation_measurable U h L hLip _ hf))

private def gaussianWalkLaw (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] (n : ℕ) :
    Measure (Fin n → H) := Measure.pi (fun _ : Fin n ↦ stdGaussian H)

private instance gaussianWalkLaw_isProbability (n : ℕ) :
    IsProbabilityMeasure (gaussianWalkLaw H n) := by unfold gaussianWalkLaw; infer_instance

private def gaussianWalkPartialSum {ι : Type*} (h : ℝ) (s : Finset ι) (ω : ι → H) : H :=
  Real.sqrt (2 * h) • ∑ i ∈ s, ω i

private def gaussianWalkPoint (h : ℝ) (x : H) (i : ℕ) {n : ℕ} (ω : Fin n → H) : H :=
  x + gaussianWalkPartialSum h (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < i)) ω

omit [CompleteSpace H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private theorem gaussianWalkPoint_continuous (h : ℝ) (x : H) (i n : ℕ) :
    Continuous (fun ω : Fin n → H ↦ gaussianWalkPoint h x i ω) := by
  unfold gaussianWalkPoint gaussianWalkPartialSum
  fun_prop

omit [CompleteSpace H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
@[simp] private theorem gaussianWalkPoint_zero (h : ℝ) (x : H) {n : ℕ} (ω : Fin n → H) :
    gaussianWalkPoint h x 0 ω = x := by
  simp [gaussianWalkPoint, gaussianWalkPartialSum]

omit [CompleteSpace H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private theorem gaussianWalkPoint_cons_succ (h : ℝ) (x z : H) {n : ℕ}
    (ω : Fin n → H) (i : ℕ) :
    gaussianWalkPoint h x (i + 1) (Fin.cons z ω) =
      gaussianWalkPoint h (x + Real.sqrt (2 * h) • z) i ω := by
  simp only [gaussianWalkPoint, gaussianWalkPartialSum, Finset.sum_filter, Fin.sum_univ_succ,
    Fin.val_zero, Nat.zero_lt_succ, ite_true, Fin.cons_zero, Fin.val_succ, Nat.succ_lt_succ_iff,
    Fin.cons_succ, smul_add, add_assoc]

private def gaussianWalkEnergy {n : ℕ} (U : H → ℝ) (h : ℝ) (x : H) (ω : Fin n → H) : ℝ :=
  h / 4 * ∑ i : Fin n, ‖gradient U (gaussianWalkPoint h x i ω)‖ ^ 2

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private theorem gaussianWalkEnergy_continuous (U : H → ℝ) (hg : Continuous (gradient U))
    (h : ℝ) (x : H) (n : ℕ) :
    Continuous (fun ω : Fin n → H ↦ gaussianWalkEnergy U h x ω) := by
  unfold gaussianWalkEnergy
  have hX (i : Fin n) := gaussianWalkPoint_continuous h x (i : ℕ) n
  fun_prop

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private theorem gaussianWalkEnergy_cons (U : H → ℝ) (h : ℝ) (x z : H)
    {n : ℕ} (ω : Fin n → H) :
    gaussianWalkEnergy U h x (Fin.cons z ω) =
      h / 4 * ‖gradient U x‖ ^ 2 + gaussianWalkEnergy U h (x + Real.sqrt (2 * h) • z) ω := by
  simp only [gaussianWalkEnergy, Fin.sum_univ_succ, Fin.val_zero, gaussianWalkPoint_zero,
    Fin.val_succ, gaussianWalkPoint_cons_succ, mul_add]

private theorem gaussianWalkLaw_succ_lintegral (n : ℕ) (f : (Fin (n + 1) → H) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ ω, f ω ∂gaussianWalkLaw H (n + 1)) =
      ∫⁻ z, ∫⁻ ω, f (Fin.cons z ω) ∂gaussianWalkLaw H n ∂stdGaussian H := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ H) 0).symm
  have hp : MeasurePreserving e ((stdGaussian H).prod (gaussianWalkLaw H n))
      (gaussianWalkLaw H (n + 1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ stdGaussian H) 0).symm
  rw [← hp.lintegral_comp_emb e.measurableEmbedding f]
  refine (lintegral_prod (fun p ↦ f (e p)) (hf.comp e.measurable).aemeasurable).trans ?_
  simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero']
  rfl

private def gaussianWalkTiltedTest {n : ℕ} (U : H → ℝ) (h : ℝ) (x : H)
    (f : H → ℝ≥0∞) (ω : Fin n → H) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((U x - U (gaussianWalkPoint h x n ω)) / 2 -
    gaussianWalkEnergy U h x ω)) * f (gaussianWalkPoint h x n ω)

private theorem gaussianWalkTiltedTest_measurable {n : ℕ} (U : H → ℝ)
    (hU : Continuous U) (hg : Continuous (gradient U))
    (h : ℝ) (x : H) (f : H → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun ω : Fin n → H ↦ gaussianWalkTiltedTest U h x f ω) := by
  unfold gaussianWalkTiltedTest
  have hX := gaussianWalkPoint_continuous h x n n
  have hE := gaussianWalkEnergy_continuous U hg h x n
  fun_prop

/-- The tilted expectation iterated over a block is the free Gaussian walk
weighted by its endpoint potential difference and total accumulated drift energy. -/
theorem convex_iterate_tilted_walk_eq_path (U : H → ℝ) (hU : Continuous U)
    (hg : Continuous (gradient U)) (h : ℝ) (f : H → ℝ≥0∞) (hf : Measurable f)
    (n : ℕ) (x : H) :
    ((convexTiltedWalkExpectation U h)^[n] f) x =
      ∫⁻ ω, gaussianWalkTiltedTest U h x f ω ∂gaussianWalkLaw H n := by
  induction n generalizing x with
  | zero =>
    simp [gaussianWalkTiltedTest, gaussianWalkEnergy, Function.iterate_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', convexTiltedWalkExpectation,
      gaussianWalkLaw_succ_lintegral _ _ (gaussianWalkTiltedTest_measurable U hU hg h x f hf)]
    refine lintegral_congr fun z ↦ ?_
    let y := x + Real.sqrt (2 * h) • z
    let C := ENNReal.ofReal (Real.exp ((U x - U y) / 2 - h / 4 * ‖gradient U x‖ ^ 2))
    change C * ((convexTiltedWalkExpectation U h)^[n] f) y = _
    rw [ih y, ← lintegral_const_mul _ (gaussianWalkTiltedTest_measurable U hU hg h y f hf)]
    refine lintegral_congr fun ω ↦ ?_
    rw [gaussianWalkTiltedTest, gaussianWalkTiltedTest, gaussianWalkPoint_cons_succ,
      gaussianWalkEnergy_cons]
    change C * (_ * f (gaussianWalkPoint h y n ω)) = _ * f (gaussianWalkPoint h y n ω)
    unfold C
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 3
    ring

omit [CompleteSpace H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private theorem gaussianWalkPartialSum_continuous {n : ℕ} (h : ℝ) (s : Finset (Fin n)) :
    Continuous (gaussianWalkPartialSum (H := H) h s) := by
  unfold gaussianWalkPartialSum
  fun_prop

private theorem gaussianWalkPartialSum_law (n : ℕ) (h : ℝ) (hh : 0 ≤ h)
    (s : Finset (Fin n)) :
    (gaussianWalkLaw H n).map (gaussianWalkPartialSum h s) =
      (stdGaussian H).map (fun ξ ↦ Real.sqrt (2 * h * s.card) • ξ) := by
  let P := gaussianWalkLaw H n
  let X (i : Fin n) (ω : Fin n → H) := Real.sqrt (2 * h) • ω i
  have hXmeas (i : Fin n) : Measurable (X i) :=
    (measurable_pi_apply i).const_smul _
  have hindep : iIndepFun X P := iIndepFun_pi (fun _ ↦ by fun_prop)
  have hmap (i : Fin n) : P.map (X i) =
      (stdGaussian H).map (fun ξ ↦ Real.sqrt (2 * h) • ξ) := by
    let scaling (ξ : H) := Real.sqrt (2 * h) • ξ
    change P.map (scaling ∘ Function.eval i) = _
    have hScaling : Measurable scaling := by unfold scaling; fun_prop
    have hEval : Measurable (Function.eval i : (Fin n → H) → H) := measurable_pi_apply i
    rw [← Measure.map_map hScaling hEval]
    exact congrArg (Measure.map scaling)
      (measurePreserving_eval (fun _ : Fin n ↦ stdGaussian H) i).map_eq
  have hsum : gaussianWalkPartialSum (H := H) h s = fun ω ↦ ∑ i ∈ s, X i ω := by
    funext ω
    exact Finset.smul_sum
  have hnorm (a : ℝ) (ha : 0 ≤ a) (z : H) : ‖Real.sqrt a • z‖ ^ 2 = a * ‖z‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ha]
  have hmeas := (gaussianWalkPartialSum_continuous (H := H) h s).measurable
  have : IsProbabilityMeasure (P.map (gaussianWalkPartialSum (H := H) h s)) := by
    constructor
    rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ]
  have : IsProbabilityMeasure ((stdGaussian H).map
      (fun ξ ↦ Real.sqrt (2 * h * s.card) • ξ)) := by
    constructor
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]
  change P.map (gaussianWalkPartialSum h s) = _
  apply Measure.ext_of_charFun
  rw [hsum, (hindep.restrict s).charFun_map_fun_finsetSum_eq_prod
    (fun i _ ↦ (hXmeas i).aemeasurable)]
  funext t
  simp only [Finset.prod_apply, hmap, charFun_map_smul, charFun_stdGaussian, Finset.prod_const]
  rw [← Complex.exp_nat_mul]
  have hn₁ : ((‖Real.sqrt (2 * h) • t‖ : ℝ) : ℂ) ^ 2 =
      ((2 * h * ‖t‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast hnorm _ (by positivity) t
  have hn₂ : ((‖Real.sqrt (2 * h * s.card) • t‖ : ℝ) : ℂ) ^ 2 =
      ((2 * h * s.card * ‖t‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast hnorm _ (by positivity) t
  simp only [hn₁, hn₂]
  congr 1
  push_cast
  ring

private theorem gaussianWalkPartialSum_gaussian (n : ℕ) (h : ℝ) (hh : 0 ≤ h)
    (s : Finset (Fin n)) : HasGaussianLaw (gaussianWalkPartialSum h s) (gaussianWalkLaw H n) := by
  refine ⟨(gaussianWalkPartialSum_continuous h s).measurable.aemeasurable, ?_⟩
  rw [gaussianWalkPartialSum_law n h hh s]
  let A : H →L[ℝ] H := Real.sqrt (2 * h * s.card) • ContinuousLinearMap.id ℝ H
  change IsGaussian ((stdGaussian H).map A)
  infer_instance

private theorem gaussianWalkPartialSum_mean (n : ℕ) (h : ℝ) (hh : 0 ≤ h)
    (s : Finset (Fin n)) :
    (∫ ω, gaussianWalkPartialSum h s ω ∂gaussianWalkLaw H n) = (0 : H) := by
  have hm : Measurable (gaussianWalkPartialSum (H := H) h s) :=
    (gaussianWalkPartialSum_continuous h s).measurable
  calc
    _ = ∫ y, y ∂(gaussianWalkLaw H n).map (gaussianWalkPartialSum h s) :=
      (integral_map hm.aemeasurable continuous_id.aestronglyMeasurable).symm
    _ = _ := by
      let f (ξ : H) := Real.sqrt (2 * h * s.card) • ξ
      have hmF : Measurable f := by unfold f; fun_prop
      have hMap := integral_map (μ := stdGaussian H) (f := fun x : H ↦ x)
        hmF.aemeasurable continuous_id.aestronglyMeasurable
      rw [gaussianWalkPartialSum_law n h hh s, hMap]
      dsimp only [f]
      rw [integral_smul, integral_id_stdGaussian, smul_zero]

private theorem gaussianWalkPartialSum_covariance (n : ℕ) (h : ℝ) (hh : 0 ≤ h)
    (s : Finset (Fin n)) (u v : H) :
    cov[fun ω ↦ ⟪u, gaussianWalkPartialSum h s ω⟫,
      fun ω ↦ ⟪v, gaussianWalkPartialSum h s ω⟫; gaussianWalkLaw H n] =
      (2 * h * s.card) * ⟪u, v⟫ := by
  let P := gaussianWalkLaw H n
  let A := gaussianWalkPartialSum (H := H) h s
  have hm : Measurable A := (gaussianWalkPartialSum_continuous h s).measurable
  calc
    _ = cov[fun x ↦ ⟪u, x⟫, fun x ↦ ⟪v, x⟫; P.map A] := by
      symm
      exact covariance_map_fun (innerSL ℝ u).continuous.aestronglyMeasurable
        (innerSL ℝ v).continuous.aestronglyMeasurable hm.aemeasurable
    _ = cov[fun x : H ↦ ⟪u, Real.sqrt (2 * h * s.card) • x⟫,
          fun x : H ↦ ⟪v, Real.sqrt (2 * h * s.card) • x⟫; stdGaussian H] := by
      dsimp only [P, A]
      rw [gaussianWalkPartialSum_law n h hh s]
      exact covariance_map_fun (innerSL ℝ u).continuous.aestronglyMeasurable
        (innerSL ℝ v).continuous.aestronglyMeasurable (by fun_prop)
    _ = _ := by
      simp only [real_inner_smul_right]
      change cov[(Real.sqrt (2 * h * s.card)) • (fun x : H ↦ ⟪u, x⟫),
        (Real.sqrt (2 * h * s.card)) • (fun x : H ↦ ⟪v, x⟫); stdGaussian H] = _
      rw [covariance_smul_left, covariance_smul_right,
        ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covarianceBilin_stdGaussian, innerSL_apply_apply,
        ← mul_assoc, ← sq, Real.sq_sqrt (by positivity)]

set_option maxHeartbeats 800000 in
-- Elaborate the measurable maps from both restricted index types.
omit [CompleteSpace H] in
private theorem gaussianWalkPartialSum_indep (n : ℕ) (h : ℝ) (s t : Finset (Fin n))
    (hst : Disjoint s t) :
    IndepFun (gaussianWalkPartialSum (H := H) h s) (gaussianWalkPartialSum (H := H) h t)
      (gaussianWalkLaw H n) := by
  have hindep : iIndepFun (fun (i : Fin n) (ω : Fin n → H) ↦ ω i) (gaussianWalkLaw H n) :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hrest := iIndepFun.indepFun_finset s t hst hindep (fun i ↦ measurable_pi_apply i)
  have hf (e : Finset (Fin n)) :
      Measurable (fun ξ : e → H ↦ Real.sqrt (2 * h) • ∑ i : e, ξ i) := by fun_prop
  convert hrest.comp (hf s) (hf t) using 1 <;> ext ω
  · exact congrArg (Real.sqrt (2 * h) • ·) (Finset.sum_attach s ω).symm
  · exact congrArg (Real.sqrt (2 * h) • ·) (Finset.sum_attach t ω).symm

omit [CompleteSpace H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private theorem gaussianWalkPoint_last (h : ℝ) (x : H) (n : ℕ) (ω : Fin n → H) :
    gaussianWalkPoint h x n ω = x + gaussianWalkPartialSum h Finset.univ ω := by
  unfold gaussianWalkPoint
  rw [Finset.filter_true_of_mem (fun i _ ↦ i.isLt)]

omit [CompleteSpace H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private theorem gaussianWalkPoint_fin (h : ℝ) (x : H) (n : ℕ) (i : Fin n) (ω : Fin n → H) :
    gaussianWalkPoint h x i ω = x + gaussianWalkPartialSum h (Finset.Iio i) ω := by
  unfold gaussianWalkPoint
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]

private theorem gaussianWalkPoint_last_law (h : ℝ) (hh : 0 ≤ h) (x : H) (n : ℕ) :
    (gaussianWalkLaw H n).map (fun ω ↦ gaussianWalkPoint h x n ω) =
      (stdGaussian H).map (fun ξ ↦ x + Real.sqrt (2 * ((n : ℝ) * h)) • ξ) := by
  simp_rw [gaussianWalkPoint_last]
  let f (w : H) := x + w
  have hf : Measurable f := by unfold f; fun_prop
  have hs : Measurable (gaussianWalkPartialSum (H := H) h (Finset.univ : Finset (Fin n))) :=
    (gaussianWalkPartialSum_continuous h _).measurable
  change (gaussianWalkLaw H n).map (f ∘ gaussianWalkPartialSum h Finset.univ) = _
  rw [← Measure.map_map hf hs, gaussianWalkPartialSum_law n h hh,
    Finset.card_univ, Fintype.card_fin]
  have hscale : Measurable (fun ξ : H ↦ Real.sqrt (2 * h * (n : ℝ)) • ξ) := by fun_prop
  rw [Measure.map_map hf hscale]
  rw [show 2 * h * (n : ℝ) = 2 * ((n : ℝ) * h) by ring]
  rfl

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private theorem gradient_norm_le_of_center (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U))
    (c : H) (hcrit : gradient U c = 0) (z : H) :
    ‖gradient U z‖ ≤ (L : ℝ) * ‖z - c‖ := by
  simpa only [dist_eq_norm, hcrit, sub_zero] using hLip.dist_le_mul z c

private theorem gaussianWalkGradient_sq_integrable (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (c : H) (hcrit : gradient U c = 0)
    (h : ℝ) (hh : 0 ≤ h) (x : H) (n : ℕ) (i : Fin n) :
    Integrable (fun ω ↦ ‖gradient U (gaussianWalkPoint h x i ω)‖ ^ 2) (gaussianWalkLaw H n) := by
  let A := gaussianWalkPartialSum (H := H) h (Finset.Iio i)
  let P := gaussianWalkLaw H n
  have hmem : MemLp (fun ω ↦ gaussianWalkPoint h x i ω - c) 2 P := by
    have hconst : MemLp (fun _ : Fin n → H ↦ x - c) 2 P := memLp_const (x - c)
    have hg := hconst.add (gaussianWalkPartialSum_gaussian (H := H) n h hh (Finset.Iio i)).memLp_two
    refine hg.ae_eq (Eventually.of_forall fun ω ↦ ?_)
    change (x - c) + A ω = gaussianWalkPoint h x i ω - c
    rw [gaussianWalkPoint_fin]
    change (x - c) + A ω = (x + A ω) - c
    abel
  refine (hmem.norm.integrable_sq.const_mul ((L : ℝ) ^ 2)).mono' ?_ ?_
  · have hX := gaussianWalkPoint_continuous h x (i : ℕ) n
    exact (((hLip.continuous.comp hX).norm).pow 2).aestronglyMeasurable
  · refine Eventually.of_forall fun ω ↦ ?_
    have hSq := pow_le_pow_left₀ (norm_nonneg _) (gradient_norm_le_of_center U L hLip c hcrit
      (gaussianWalkPoint h x i ω)) 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖gradient U (gaussianWalkPoint h x i ω)‖)]
    simpa only [mul_pow] using hSq

set_option maxHeartbeats 1000000 in
-- The Gaussian bridge identities and restricted integrals share several local definitions.
private theorem gaussianWalkGradient_restricted_le (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (c : H) (hcrit : gradient U c = 0)
    (h : ℝ) (hh : 0 < h) (x : H) (n : ℕ) (i : Fin n) (htime : (n : ℝ) * h ≤ 2)
    (R : ℝ) (hx : x ∈ closedBall c R) (s : Set H) (hs : MeasurableSet s)
    (hsub : s ⊆ closedBall c R) :
    (∫ ω in (fun ω : Fin n → H ↦ gaussianWalkPoint h x n ω) ⁻¹' s,
      ‖gradient U (gaussianWalkPoint h x i ω)‖ ^ 2 ∂gaussianWalkLaw H n) ≤
      (L : ℝ) ^ 2 * (2 * R ^ 2 + 2 * Module.finrank ℝ H) *
        (gaussianWalkLaw H n).real ((fun ω : Fin n → H ↦ gaussianWalkPoint h x n ω) ⁻¹' s) := by
  let P := gaussianWalkLaw H n
  let S := Finset.Iio i
  let T := Sᶜ
  let A := gaussianWalkPartialSum (H := H) h S
  let B := gaussianWalkPartialSum (H := H) h T
  let E (ω : Fin n → H) := gaussianWalkPoint h x n ω
  let a := 2 * h * (S.card : ℝ)
  let b := 2 * h * (T.card : ℝ)
  let Z := gaussianBridgeResidual A B a b
  let θ := a / (a + b)
  let F := E ⁻¹' s
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hcard : S.card + T.card = n := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.add_sub_of_le]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hab : a + b = 2 * h * (n : ℝ) := by
    dsimp only [a, b]
    rw [← mul_add, ← Nat.cast_add, hcard]
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have habPos : 0 < a + b := by rw [hab]; positivity
  have hZ (ω : Fin n → H) : Z ω = A ω - θ • (A ω + B ω) :=
    gaussianBridgeResidual_eq A B habPos.ne' ω
  have hsplit (ω : Fin n → H) : A ω + B ω = gaussianWalkPartialSum h Finset.univ ω := by
    change Real.sqrt (2 * h) • ∑ j ∈ S, ω j +
      Real.sqrt (2 * h) • ∑ j ∈ Sᶜ, ω j = Real.sqrt (2 * h) • ∑ j, ω j
    rw [← smul_add, Finset.sum_add_sum_compl]
  have hE (ω : Fin n → H) : E ω = x + (A ω + B ω) := by
    rw [hsplit]
    exact gaussianWalkPoint_last h x n ω
  have hmA : Measurable A := (gaussianWalkPartialSum_continuous h S).measurable
  have hmB : Measurable B := (gaussianWalkPartialSum_continuous h T).measurable
  have hmZ : Measurable Z := (hmA.const_smul _).sub (hmB.const_smul _)
  have hmE : Measurable E := (gaussianWalkPoint_continuous h x n n).measurable
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr (fun j hj hj' ↦
    (Finset.mem_compl.mp hj') hj)
  have hind := gaussianWalkPartialSum_indep (H := H) n h S T hdisj
  have hAg := gaussianWalkPartialSum_gaussian (H := H) n h hh.le S
  have hBg := gaussianWalkPartialSum_gaussian (H := H) n h hh.le T
  have hAc := gaussianWalkPartialSum_covariance (H := H) n h hh.le S
  have hBc := gaussianWalkPartialSum_covariance (H := H) n h hh.le T
  have hAm := gaussianWalkPartialSum_mean (H := H) n h hh.le S
  have hBm := gaussianWalkPartialSum_mean (H := H) n h hh.le T
  have hZi : IndepFun Z E P := by
    have hz := gaussian_bridge_residual_independent P A B hAg hBg hind hAc hBc
    simpa only [Function.comp_def, id_eq, ← hE, Z, a, b] using
      hz.comp measurable_id (measurable_const_add x)
  have hZsq : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P :=
    (((hAg.memLp_two.const_smul _).sub (hBg.memLp_two.const_smul _)).norm.integrable_sq)
  have hv : (∫ ω, ‖Z ω‖ ^ 2 ∂P) ≤ (Module.finrank ℝ H : ℝ) := by
    rw [gaussian_bridge_residual_second_moment P A B hAg hBg hind habPos.ne' hAm hBm hAc hBc]
    have habUpper : a + b ≤ 4 := by rw [hab]; nlinarith only [htime]
    have hr : a * b / (a + b) ≤ 1 := by
      apply (div_le_iff₀ habPos).mpr
      nlinarith only [sq_nonneg (a - b), mul_le_mul_of_nonneg_right habUpper habPos.le]
    simpa using mul_le_mul_of_nonneg_left hr (show 0 ≤ (Module.finrank ℝ H : ℝ) by positivity)
  have hsq : (∫ ω in F, ‖Z ω‖ ^ 2 ∂P) ≤ (Module.finrank ℝ H : ℝ) * P.real F := by
    rw [indepFun_setIntegral_norm_sq P Z E hmZ hmE hZi s hs]
    exact mul_le_mul_of_nonneg_right hv ENNReal.toReal_nonneg
  have hθ₀ : 0 ≤ θ := div_nonneg ha habPos.le
  have hθ₁ : θ ≤ 1 := (div_le_iff₀ habPos).mpr (by linarith only [hb])
  have hR : 0 ≤ R := (dist_nonneg (x := x) (y := c)).trans (mem_closedBall.mp hx)
  have hx' : ‖x - c‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hx
  have hpoint (ω : Fin n → H) (hω : ω ∈ F) :
      ‖gradient U (gaussianWalkPoint h x i ω)‖ ^ 2 ≤
        (L : ℝ) ^ 2 * (2 * R ^ 2 + 2 * ‖Z ω‖ ^ 2) := by
    have hE' : ‖E ω - c‖ ≤ R := by
      simpa only [mem_closedBall, dist_eq_norm] using hsub hω
    have hFormula : gaussianWalkPoint h x i ω - c =
        (1 - θ) • (x - c) + θ • (E ω - c) + Z ω := by
      rw [gaussianWalkPoint_fin, hE, hZ]
      change x + A ω - c =
        (1 - θ) • (x - c) + θ • (x + (A ω + B ω) - c) + (A ω - θ • (A ω + B ω))
      module
    have hC : ‖(1 - θ) • (x - c) + θ • (E ω - c)‖ ≤ R := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hθ₁), abs_of_nonneg hθ₀]
      nlinarith only [mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr hθ₁),
        mul_le_mul_of_nonneg_left hE' hθ₀]
    have hN : ‖gaussianWalkPoint h x i ω - c‖ ≤ R + ‖Z ω‖ := by
      rw [hFormula]
      exact (norm_add_le _ _).trans (add_le_add hC le_rfl)
    have hSq : ‖gaussianWalkPoint h x i ω - c‖ ^ 2 ≤ 2 * R ^ 2 + 2 * ‖Z ω‖ ^ 2 := by
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hN 2, sq_nonneg (R - ‖Z ω‖)]
    have hgr := pow_le_pow_left₀ (norm_nonneg _) (gradient_norm_le_of_center U L hLip c hcrit
      (gaussianWalkPoint h x i ω)) 2
    rw [mul_pow] at hgr
    exact hgr.trans (mul_le_mul_of_nonneg_left hSq (sq_nonneg _))
  change (∫ ω in F, ‖gradient U (gaussianWalkPoint h x i ω)‖ ^ 2 ∂P) ≤ _
  have hi : IntegrableOn (fun ω ↦ ‖gradient U (gaussianWalkPoint h x i ω)‖ ^ 2) F P :=
    (gaussianWalkGradient_sq_integrable U L hLip c hcrit h hh.le x n i).integrableOn
  have hZint : IntegrableOn (fun ω ↦ ‖Z ω‖ ^ 2) F P := hZsq.integrableOn
  have h := integral_mono_ae hi
    (((integrable_const (2 * R ^ 2)).add (hZint.const_mul 2)).const_mul ((L : ℝ) ^ 2))
    ((ae_restrict_mem (hmE hs)).mono hpoint)
  rw [integral_const_mul] at h
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const (2 * R ^ 2)) (hZint.const_mul 2),
    setIntegral_const, smul_eq_mul] at h
  simp_rw [integral_const_mul] at h
  refine h.trans ?_
  calc
    _ ≤ (L : ℝ) ^ 2 * ((2 * R ^ 2 + 2 * Module.finrank ℝ H) * P.real F) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hsq]) (sq_nonneg _)
    _ = _ := by ring

private theorem gaussianWalkEnergy_restricted_le (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (c : H) (hcrit : gradient U c = 0)
    (h : ℝ) (hh : 0 < h) (x : H) (n : ℕ) (htime : (n : ℝ) * h ≤ 2)
    (R : ℝ) (hx : x ∈ closedBall c R) (s : Set H) (hs : MeasurableSet s)
    (hsub : s ⊆ closedBall c R) :
    let F := (fun ω : Fin n → H ↦ gaussianWalkPoint h x n ω) ⁻¹' s
    let P := gaussianWalkLaw H n
    IntegrableOn (gaussianWalkEnergy U h x) F P ∧
      (∫ ω in F, gaussianWalkEnergy U h x ω ∂P) ≤
        ((L : ℝ) ^ 2 * (R ^ 2 + Module.finrank ℝ H)) * P.real F := by
  dsimp only
  let F := (fun ω : Fin n → H ↦ gaussianWalkPoint h x n ω) ⁻¹' s
  let P := gaussianWalkLaw H n
  let M : ℝ := (L : ℝ) ^ 2 * (2 * R ^ 2 + 2 * Module.finrank ℝ H)
  have hi (i : Fin n) :
      IntegrableOn (fun ω ↦ ‖gradient U (gaussianWalkPoint h x i ω)‖ ^ 2) F P :=
    (gaussianWalkGradient_sq_integrable U L hLip c hcrit h hh.le x n i).integrableOn
  constructor
  · exact (integrable_finsetSum Finset.univ (fun i _ ↦ hi i)).const_mul _
  · have hg (i : Fin n) : (∫ ω in F, ‖gradient U (gaussianWalkPoint h x i ω)‖ ^ 2 ∂P) ≤
        M * P.real F :=
      gaussianWalkGradient_restricted_le U L hLip c hcrit h hh x n i htime R hx s hs hsub
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hg i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    change (∫ ω in F, (h / 4) * ∑ i : Fin n,
      ‖gradient U (gaussianWalkPoint h x i ω)‖ ^ 2 ∂P) ≤ _
    rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ hi i)]
    have hM : 0 ≤ M * P.real F := by dsimp [M, Measure.real]; positivity
    nlinarith only [mul_le_mul_of_nonneg_left hsum (show 0 ≤ h / 4 by positivity),
      mul_le_mul_of_nonneg_right htime hM]

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private theorem potential_difference_lower_on_ball (U : H → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U) (hLip : LipschitzWith L (gradient U))
    (c : H) (hcrit : gradient U c = 0) (R : ℝ) (x y : H) (hy : y ∈ closedBall c R) :
    -((L : ℝ) * R ^ 2 / 4) ≤ (U x - U y) / 2 := by
  have hmin := ULA.convex_first_order hconv hU c x
  rw [← inner_gradient_left, hcrit, inner_zero_left, add_zero] at hmin
  have hUp := ULA.Analysis.smooth_upper_bound U L hU hLip c y
  rw [hcrit, inner_zero_left, add_zero] at hUp
  have hy' : ‖y - c‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hy
  have hSq := pow_le_pow_left₀ (norm_nonneg (y - c)) hy' 2
  nlinarith only [hmin, hUp, mul_le_mul_of_nonneg_left hSq L.coe_nonneg]

set_option maxHeartbeats 1000000 in
-- Elaborate the path integral comparison and the resulting measure inequality together.
/-- The ULA block density bound after the Gaussian bridge and potential corrections. -/
def convexULABlockDensityLower (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] (L R : ℝ) : ℝ :=
  Real.exp (-(L * R ^ 2 / 4)) * Real.exp (-(L ^ 2 * (R ^ 2 + Module.finrank ℝ H))) *
    convexGaussianBlockDensityLower H R

/-- The actual Euler law dominates the explicit uniform block density bound. -/
theorem convex_ula_iterate_compact_lower_explicit (U : H → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U) (hLip : LipschitzWith L (gradient U))
    (c : H) (hcrit : gradient U c = 0) (R : ℝ) :
    0 < convexULABlockDensityLower H L R ∧
      ∀ (h : ℝ) (n : ℕ), 0 < h → (1 / 2 : ℝ) ≤ n * h → n * h ≤ 2 →
        ∀ x ∈ closedBall c R,
          ENNReal.ofReal (convexULABlockDensityLower H L R) • volume.restrict (closedBall c R) ≤
            ((ulaLawStep U h)^[n] (Measure.dirac x)) := by
  obtain ⟨hκG, hGauss⟩ := gaussian_walk_proposal_compact_lower_explicit c R
  let κG := convexGaussianBlockDensityLower H R
  let B := closedBall c R
  let Cenergy := (L : ℝ) ^ 2 * (R ^ 2 + Module.finrank ℝ H)
  let Cpot := (L : ℝ) * R ^ 2 / 4
  let κ := convexULABlockDensityLower H L R
  have hκ : 0 < κ := mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hκG
  refine ⟨hκ, ?_⟩
  intro h n hh htimeLow htimeHigh x hx
  let P := gaussianWalkLaw H n
  let E (ω : Fin n → H) := gaussianWalkPoint h x n ω
  let ν := (ulaLawStep U h)^[n] (Measure.dirac x)
  let energy (ω : Fin n → H) := gaussianWalkEnergy U h x ω
  have hE : Measurable E := (gaussianWalkPoint_continuous h x n n).measurable
  have henergy : Measurable energy :=
    (gaussianWalkEnergy_continuous U hLip.continuous h x n).measurable
  apply Measure.le_iff.mpr
  intro t ht
  let s := t ∩ B
  let F := E ⁻¹' s
  have hsub : s ⊆ B := inter_subset_right
  have hs : MeasurableSet s := ht.inter measurableSet_closedBall
  have hF : MeasurableSet F := hE hs
  let f : H → ℝ≥0∞ := s.indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator hs
  have hGaussian := Measure.le_iff.mp (hGauss (n * h) htimeLow htimeHigh x hx) s hs
  rw [Measure.smul_apply, Measure.restrict_apply hs, inter_eq_left.mpr hsub,
    ← gaussianWalkPoint_last_law h hh.le x n] at hGaussian
  have hLaw : ENNReal.ofReal κG * volume s ≤ P F := by
    change ENNReal.ofReal κG * volume s ≤ P (E ⁻¹' s)
    exact (Measure.map_apply hE hs).symm ▸ hGaussian
  obtain ⟨hInt, hMean⟩ :=
    gaussianWalkEnergy_restricted_le U L hLip c hcrit h hh x n htimeHigh R hx s hs hsub
  have hJensen : ENNReal.ofReal (Real.exp (-Cenergy)) * P F ≤
      ∫⁻ ω in F, ENNReal.ofReal (Real.exp (-energy ω)) ∂P :=
    restricted_lintegral_exp_neg_lower P F energy hInt
      (Eventually.of_forall fun _ ↦ by unfold energy gaussianWalkEnergy; positivity) Cenergy hMean
  have hT :=
    convex_iterate_tilted_walk_expectation_le_ula U h hconv hU hh L hLip n (Measure.dirac x) f hf
  rw [lintegral_dirac, convex_iterate_tilted_walk_eq_path U hU.continuous hLip.continuous h f hf,
    lintegral_indicator_const hs] at hT
  simp only [one_mul] at hT
  have hcompare : ENNReal.ofReal (Real.exp (-Cpot)) *
      (∫⁻ ω in F, ENNReal.ofReal (Real.exp (-energy ω)) ∂P) ≤
        ∫⁻ ω, gaussianWalkTiltedTest U h x f ω ∂P := by
    have hm : Measurable (fun ω : Fin n → H ↦ ENNReal.ofReal (Real.exp (-energy ω))) := by fun_prop
    rw [← lintegral_const_mul _ hm, ← lintegral_indicator hF]
    apply lintegral_mono
    intro ω
    by_cases hω : E ω ∈ s
    · have hPot := potential_difference_lower_on_ball U L hconv hU hLip c hcrit R x (E ω) (hsub hω)
      rw [indicator_of_mem (show ω ∈ F from hω)]
      unfold gaussianWalkTiltedTest
      change _ ≤ ENNReal.ofReal (Real.exp ((U x - U (E ω)) / 2 - energy ω)) * f (E ω)
      rw [show f (E ω) = 1 from indicator_of_mem hω _, mul_one,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      dsimp only [Cpot]
      linarith only [hPot]
    · rw [indicator_of_notMem (show ω ∉ F from hω)]
      exact zero_le
  calc
    (ENNReal.ofReal κ • volume.restrict B) t =
        ENNReal.ofReal (Real.exp (-Cpot)) *
          (ENNReal.ofReal (Real.exp (-Cenergy)) * (ENNReal.ofReal κG * volume s)) := by
      rw [Measure.smul_apply, Measure.restrict_apply ht]
      change ENNReal.ofReal κ * volume s = _
      rw [show κ = Real.exp (-Cpot) * Real.exp (-Cenergy) * κG from rfl,
        ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)),
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
      simp only [mul_assoc]
    _ ≤ ENNReal.ofReal (Real.exp (-Cpot)) * (ENNReal.ofReal (Real.exp (-Cenergy)) * P F) :=
      mul_le_mul_right (mul_le_mul_right hLaw _) _
    _ ≤ _ := mul_le_mul_right hJensen _
    _ ≤ _ := hcompare
    _ ≤ ν s := hT
    _ ≤ ν t := measure_mono inter_subset_left

/-- ULA has a uniform compact lower bound at all grid times in a fixed
physical-time interval. The lower bound holds for the actual iterated
Gaussian Euler law from each starting point in the ball. -/
theorem convex_ula_iterate_compact_lower (U : H → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U) (hLip : LipschitzWith L (gradient U))
    (c : H) (hcrit : gradient U c = 0) (R : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (h : ℝ) (n : ℕ), 0 < h →
      (1 / 2 : ℝ) ≤ n * h → n * h ≤ 2 → ∀ x ∈ closedBall c R,
      ENNReal.ofReal κ • volume.restrict (closedBall c R) ≤
        ((ulaLawStep U h)^[n] (Measure.dirac x)) := by
  exact ⟨convexULABlockDensityLower H L R,
    convex_ula_iterate_compact_lower_explicit U L hconv hU hLip c hcrit R⟩

end ULA.Convex
