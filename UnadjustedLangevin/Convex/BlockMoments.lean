import UnadjustedLangevin.Convex.Invariant

set_option linter.style.header false

/-! # Uniform radial moments for convex Gaussian ULA -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ULA.Convex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- The exponential weight used for weighted synchronous transport. -/
def convexUlaRadialExponent (η : ℝ) : ℝ := η / 128

/-- This step-size bound permits Gaussian drift estimates at both exponents. -/
def convexUlaMaxStep (L : ℝ≥0) (η : ℝ) : ℝ :=
  min (1 / 2) (min (1 / (8 * convexUlaRadialExponent η)) (1 / (2 * (L : ℝ))))

/-- The Lyapunov drift decay rate at exponent `u`. -/
def convexUlaRadialRate (η u : ℝ) : ℝ := u * η / 32

/-- The compact radius used by the Gaussian Lyapunov estimate. -/
def convexUlaDriftRadius (d : ℕ) (η b : ℝ) : ℝ :=
  max 1 (max (2 * b / η) (64 * (d : ℝ) / η))

/-- The coefficient of the additive step-size term in one Gaussian Euler step. -/
def convexUlaDriftIncrement (d : ℕ) (η b hmax u : ℝ) : ℝ :=
  let M := 2 * u ^ 2 + 2 * u * (d : ℝ)
  (M * Real.exp (hmax * M) + convexUlaRadialRate η u) *
    Real.exp (u * Real.sqrt (1 + convexUlaDriftRadius d η b ^ 2))

/-- A uniform budget for the accumulated additive terms in the drift. -/
def convexUlaDriftBudget (d : ℕ) (η b hmax u : ℝ) : ℝ :=
  convexUlaDriftIncrement d η b hmax u * Real.exp (convexUlaRadialRate η u * hmax) /
    convexUlaRadialRate η u

/-- The radial drift factor over a block of elapsed time at least one. -/
def convexUlaBlockGamma (η : ℝ) : ℝ :=
  Real.exp (-convexUlaRadialRate η (convexUlaRadialExponent η))

/-- An explicit Gibbs squared radial moment bound from a centered half-dilation. -/
def convexUlaGibbsMoment (d : ℕ) (η b : ℝ) : ℝ :=
  (2 : ℝ) ^ d * Real.exp (2 * convexUlaRadialExponent η + b / 2)

/-- A common cap for the Gibbs, Euler iterate and invariant squared radial moments. -/
def convexUlaRadialMoment (d : ℕ) (L : ℝ≥0) (η b : ℝ) : ℝ :=
  let a := convexUlaRadialExponent η
  convexUlaGibbsMoment d η b + convexUlaDriftBudget d η b (convexUlaMaxStep L η) (2 * a)

/-- The translated Harris drift is valid for any sufficiently small exponent
at the same minimizer, with the displayed decay and additive term. -/
theorem ula_radial_drift_at_minimizer_explicit
    (U : H → ℝ) (L : ℝ≥0) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (x₀ : H) (hmin : ∀ x, U x₀ ≤ U x)
    (ρ b : ℝ) (hρ : 0 < ρ) (hCoercive : ∀ x, ρ * ‖x - x₀‖ - b ≤ U x - U x₀)
    (a hmax : ℝ) (ha : 0 < a) (haSmall : a ≤ ρ / 64)
    (hhmaxA : 4 * a * hmax ≤ 1) (hhmaxL : hmax * (L : ℝ) ≤ 1 / 2) :
    let k := convexUlaRadialRate ρ a
    let B := convexUlaDriftIncrement (Module.finrank ℝ H) ρ b hmax a
    0 < k ∧ 0 ≤ B ∧ ∀ h, 0 < h → h ≤ hmax → ∀ x,
        (∫⁻ ξ, ENNReal.ofReal (harrisLyapunov a (malaProposal U h x ξ - x₀)) ∂stdGaussian H) ≤
          ENNReal.ofReal (Real.exp (-k * h) * harrisLyapunov a (x - x₀) + h * B) := by
  let W : H → ℝ := fun x ↦ U (x + x₀)
  have hWconv : ConvexOn ℝ univ W := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
    have hw := hconv.2 (mem_univ (x + x₀)) (mem_univ (y + x₀)) hs ht hst
    have heq : s • (x + x₀) + t • (y + x₀) = (s • x + t • y) + x₀ := by
      rw [smul_add, smul_add]
      have heq' : s • x₀ + t • x₀ = x₀ := by rw [← add_smul, hst, one_smul]
      rw [show s • x + s • x₀ + (t • y + t • x₀) =
        (s • x + t • y) + (s • x₀ + t • x₀) by abel, heq']
    simpa only [W, heq] using hw
  have hW : Differentiable ℝ W := hU.comp (differentiable_id.add_const x₀)
  have hgradient (x : H) : gradient W x = gradient U (x + x₀) := by
    have hg := (hU (x + x₀)).hasGradientAt.hasFDerivAt
    have hf := hg.comp x ((hasFDerivAt_id x).add_const x₀)
    rw [ContinuousLinearMap.comp_id] at hf
    exact (hasGradientAt_iff_hasFDerivAt.mpr (show HasFDerivAt W _ x from hf)).gradient
  have hcritical : gradient W 0 = 0 := by
    have hloc : IsLocalMin U x₀ := Eventually.of_forall hmin
    rw [hgradient, zero_add, gradient, hloc.fderiv_eq_zero, map_zero]
  have hWLip : LipschitzWith L (gradient W) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [hgradient, dist_add_right] using hLip.dist_le_mul (x + x₀) (y + x₀)
  have hWlower (x : H) : ρ * ‖x‖ - b ≤ W x - W 0 := by
    simpa only [W, zero_add, add_sub_cancel_right] using hCoercive (x + x₀)
  let R := convexUlaDriftRadius (Module.finrank ℝ H) ρ b
  refine ⟨by unfold convexUlaRadialRate; positivity,
    by unfold convexUlaDriftIncrement convexUlaRadialRate; positivity, fun h hh hle x ↦ ?_⟩
  have hnoise : 4 * a * h ≤ 1 :=
    (mul_le_mul_of_nonneg_left hle (by positivity)).trans hhmaxA
  have hstep : h * (L : ℝ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hle L.coe_nonneg).trans hhmaxL
  have hR : 1 ≤ R := le_max_left _ _
  have houter : 2 * b ≤ ρ * R := by
    have hx : 2 * b / ρ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    nlinarith [(div_le_iff₀ hρ).mp hx]
  have hsize : 64 * (Module.finrank ℝ H : ℝ) ≤ ρ * R := by
    have hx : 64 * Module.finrank ℝ H / ρ ≤ R :=
      (le_max_right _ _).trans (le_max_right _ _)
    nlinarith [(div_le_iff₀ hρ).mp hx]
  have hdrift := convex_harris_ula_lyapunov_drift W L a h hmax ρ b R ha.le hh hle hρ haSmall
    hnoise hstep hWconv hW hWLip hcritical hR houter hsize hWlower (x - x₀)
  have htranslate (ξ : H) :
      x - x₀ - h • gradient W (x - x₀) + Real.sqrt (2 * h) • ξ =
        x - h • gradient U x + Real.sqrt (2 * h) • ξ - x₀ := by
    rw [hgradient, sub_add_cancel]
    abel
  simpa only [htranslate, malaProposal, convexUlaDriftIncrement, convexUlaRadialRate, R,
    mul_assoc] using hdrift

/-- The same translated drift in existential form. -/
theorem ula_radial_drift_at_minimizer
    (U : H → ℝ) (L : ℝ≥0) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (x₀ : H) (hmin : ∀ x, U x₀ ≤ U x)
    (ρ b : ℝ) (hρ : 0 < ρ) (hCoercive : ∀ x, ρ * ‖x - x₀‖ - b ≤ U x - U x₀)
    (a hmax : ℝ) (ha : 0 < a) (haSmall : a ≤ ρ / 64)
    (hhmaxA : 4 * a * hmax ≤ 1) (hhmaxL : hmax * (L : ℝ) ≤ 1 / 2) :
    ∃ k B : ℝ, 0 < k ∧ 0 ≤ B ∧
      ∀ h, 0 < h → h ≤ hmax → ∀ x,
        (∫⁻ ξ, ENNReal.ofReal (harrisLyapunov a (malaProposal U h x ξ - x₀)) ∂stdGaussian H) ≤
          ENNReal.ofReal (Real.exp (-k * h) * harrisLyapunov a (x - x₀) + h * B) :=
  ⟨_, _, ula_radial_drift_at_minimizer_explicit U L hconv hU hLip x₀ hmin ρ b hρ hCoercive
    a hmax ha haSmall hhmaxA hhmaxL⟩

/-- The equilibrium budget of a one-step exponential drift is uniform in
the step size, since its additive increment is itself proportional to the step. -/
theorem ula_uniform_drift_budget {k B h hmax : ℝ} (hk : 0 < k) (hB : 0 ≤ B)
    (hh : 0 < h) (hhmax : h ≤ hmax) :
    h * B / (1 - Real.exp (-k * h)) ≤ B * Real.exp (k * hmax) / k := by
  have hx : 0 < k * h := mul_pos hk hh
  have hA₁ : Real.exp (-k * h) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith only [hx, show -k * h = -(k * h) by ring])
  have hExp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (k * h))
    (Real.exp_nonneg (-k * h))
  rw [← Real.exp_add, show k * h + -k * h = 0 by ring, Real.exp_zero] at hExp
  have hLower : k * h * Real.exp (-k * h) ≤ 1 - Real.exp (-k * h) := by
    nlinarith only [hExp]
  have hDen : 0 < 1 - Real.exp (-k * h) := sub_pos.mpr hA₁
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hhmax hk.le)
  calc
    _ ≤ h * B / (k * h * Real.exp (-k * h)) :=
      div_le_div_of_nonneg_left (mul_nonneg hh.le hB) (by positivity) hLower
    _ = B * Real.exp (k * h) / k := by
      rw [show -k * h = -(k * h) by ring, Real.exp_neg]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hB) hk.le

/-- A one-step Lyapunov drift controls all iterates with the per-unit-time
exponential factor and a uniform additive budget. -/
theorem ula_iterate_radial_moment_le_exp
    (U : H → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U)) (V : H → ℝ)
    (hV : Continuous V) (hV₀ : 0 ≤ V) (k B h hmax : ℝ) (hk : 0 < k) (hB : 0 ≤ B)
    (hh : 0 < h) (hhmax : h ≤ hmax)
    (hDrift : ∀ x, (∫⁻ ξ, ENNReal.ofReal (V (malaProposal U h x ξ)) ∂stdGaussian H) ≤
      ENNReal.ofReal (Real.exp (-k * h) * V x + h * B))
    (μ : Measure H) [IsProbabilityMeasure μ] (M : ℝ) (hM : 0 ≤ M)
    (hInit : (∫⁻ x, ENNReal.ofReal (V x) ∂μ) ≤ ENNReal.ofReal M) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (V x) ∂((ulaLawStep U h)^[n] μ)) ≤
      ENNReal.ofReal (Real.exp (-k * (n * h)) * M + B * Real.exp (k * hmax) / k) := by
  let A := Real.exp (-k * h)
  let C := h * B
  have hA : 0 ≤ A := Real.exp_nonneg _
  have hA₁ : A < 1 := Real.exp_lt_one_iff.mpr (by nlinarith only [mul_pos hk hh])
  have hC : 0 ≤ C := mul_nonneg hh.le hB
  let D := C / (1 - A)
  have hD : 0 ≤ D := div_nonneg hC (sub_nonneg.mpr hA₁.le)
  have hDC : (1 - A) * D = C := by dsimp [D]; field_simp [ne_of_gt (sub_pos.mpr hA₁)]
  have hi (n : ℕ) : (∫⁻ x, ENNReal.ofReal (V x) ∂((ulaLawStep U h)^[n] μ)) ≤
      ENNReal.ofReal (A ^ n * M + D) := by
    induction n with
    | zero =>
      apply hInit.trans
      apply ENNReal.ofReal_le_ofReal
      simp only [pow_zero, one_mul, le_add_iff_nonneg_right, hD]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := ulaLawStep_iterate_isProbability U L hLip h μ n
      refine (ulaLawStep_radial_moment_le U L hLip h V hV hV₀ A C hA hC hDrift _).trans ?_
      have hs : A * (A ^ n * M + D) + C = A ^ (n + 1) * M + D := by
        rw [pow_succ']
        linarith only [hDC]
      grw [ih, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_add (by positivity) hC, hs]
  refine (hi n).trans (ENNReal.ofReal_le_ofReal ?_)
  have hAexp : A ^ n = Real.exp (-k * ((n : ℝ) * h)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hAexp]
  exact add_le_add le_rfl (ula_uniform_drift_budget hk hB hh hhmax)

omit [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] in
/-- Squaring the radial exponential weight doubles its exponent. -/
theorem harrisLyapunov_sq (a : ℝ) (x : H) :
    harrisLyapunov a x ^ 2 = harrisLyapunov (2 * a) x := by
  unfold harrisLyapunov
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

omit [CompleteSpace H] in
/-- An exponential radial moment gives the finite quadratic moment required for Wasserstein-2. -/
theorem memLp_two_of_harris_squared_moment (μ : Measure H) [IsProbabilityMeasure μ]
    (x₀ : H) (a : ℝ) (ha : 0 < a)
    (hMoment : (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2) ∂μ) < ⊤) :
    MemLp (id : H → H) 2 μ := by
  let V (x : H) := harrisLyapunov a (x - x₀)
  have hV : Continuous V := by dsimp [V, harrisLyapunov, harrisRadius]; fun_prop
  have hInt : Integrable (fun x ↦ V x ^ 2) μ :=
    ⟨(hV.pow 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ sq_nonneg (V x))).2 hMoment⟩
  have hRadius (x : H) : ‖x - x₀‖ ^ 2 ≤ 4 / a ^ 2 * (V x ^ 2 + V x₀ ^ 2) := by
    simpa only [V, zero_mul, add_zero, show (1 + 1 : ℝ) / 2 = 1 by norm_num,
      mul_one, show (1 + 0 : ℝ) = 1 by norm_num] using
      harris_weighted_secant_cost_le a 0 ha le_rfl x₀ x x₀
  have hDom (x : H) : ‖x‖ ^ 2 ≤
      2 * (4 / a ^ 2 * (V x ^ 2 + V x₀ ^ 2) + ‖x₀‖ ^ 2) := by
    have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - x₀) x₀
    have hsq := pow_le_pow_left₀ (norm_nonneg x) htri 2
    nlinarith only [hsq, sq_nonneg (‖x - x₀‖ - ‖x₀‖), hRadius x]
  apply (memLp_two_iff_integrable_sq_norm (μ := μ)
    (f := id) continuous_id.aestronglyMeasurable).2
  apply ((((hInt.add (integrable_const (V x₀ ^ 2))).const_mul (4 / a ^ 2)).add
    (integrable_const (‖x₀‖ ^ 2))).const_mul 2).mono'
  · exact (continuous_id.norm.pow 2).aestronglyMeasurable
  · exact Eventually.of_forall fun x ↦ by
      simpa only [id_eq, Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x‖)] using hDom x

omit [CompleteSpace H] in
/-- A linear tail bound permits radial exponents up to half its slope. A
centered half-dilation gives the moment bound by a change of variables. -/
theorem convex_gibbs_radial_moment_le_of_linear_tail
    (U : H → ℝ) (hU : Differentiable ℝ U) (hconv : ConvexOn ℝ univ U)
    (hZ : gibbsPartition U ≠ ⊤) (x₀ : H) (η b u : ℝ) (hu : 0 ≤ u)
    (hsmall : u ≤ η / 2) (htail : ∀ x, η * ‖x - x₀‖ - b ≤ U x - U x₀) :
    Integrable (fun x ↦ harrisLyapunov u (x - x₀)) (gibbsMeasure U) ∧
      (∫ x, harrisLyapunov u (x - x₀) ∂gibbsMeasure U) ≤
        (2 : ℝ) ^ Module.finrank ℝ H * Real.exp (u + b / 2) := by
  have hDensity : Integrable (fun x ↦ Real.exp (-U x)) volume :=
    ⟨(Real.continuous_exp.comp hU.continuous.neg).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)).mpr hZ.lt_top⟩
  let G (x : H) := Real.exp (-U (x₀ + (1 / 2 : ℝ) • (x - x₀)))
  have hHalf : Integrable G volume :=
    ((hDensity.comp_add_left x₀).comp_smul (by norm_num)).comp_sub_right x₀
  have hDom (x : H) : Real.exp (-U x) * harrisLyapunov u (x - x₀) ≤
      Real.exp (u + b / 2) * G x := by
    unfold G harrisLyapunov harrisRadius
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hR : Real.sqrt (1 + ‖x - x₀‖ ^ 2) ≤ 1 + ‖x - x₀‖ := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      nlinarith [norm_nonneg (x - x₀)]
    have hChord := hconv.2 (mem_univ x₀) (mem_univ x)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hMid : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x = x₀ + (1 / 2 : ℝ) • (x - x₀) := by
      rw [smul_sub]
      have hx : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x₀ = x₀ := by
        rw [← add_smul]; norm_num
      calc
        _ = ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x₀) +
            ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • x₀) := by abel
        _ = _ := by rw [hx]
    rw [hMid, smul_eq_mul, smul_eq_mul] at hChord
    have hRad := mul_le_mul_of_nonneg_left hR hu
    rw [mul_add, mul_one] at hRad
    have hSlope := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (x - x₀))
    linarith only [hChord, hRad, hSlope, htail x]
  have hScaled := hHalf.const_mul (Real.exp (u + b / 2))
  have hWeighted : Integrable (fun x ↦ Real.exp (-U x) * harrisLyapunov u (x - x₀)) volume := by
    refine hScaled.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · unfold harrisLyapunov harrisRadius
      exact ((Real.continuous_exp.comp hU.continuous.neg).mul (by fun_prop)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by unfold harrisLyapunov; positivity)]
      exact hDom x
  have hUnnormalized : Integrable (fun x ↦ harrisLyapunov u (x - x₀))
      (volume.withDensity (gibbsWeight U)) := by
    apply (integrable_withDensity_iff_integrable_smul' (μ := (volume : Measure H))
      (f := gibbsWeight U) (Real.continuous_exp.comp hU.continuous.neg).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).2
    simpa only [gibbsWeight, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] using hWeighted
  have hZ₀ := (gibbsPartition_pos U hU).ne'
  constructor
  · rw [gibbsMeasure]
    exact hUnnormalized.smul_measure (ENNReal.inv_ne_top.mpr hZ₀)
  · let p (x : H) := Real.exp (-U (x₀ + x))
    have hScale : (∫ x, G x) = (2 : ℝ) ^ Module.finrank ℝ H * ∫ x, Real.exp (-U x) := by
      calc
        _ = ∫ x, p ((1 / 2 : ℝ) • x) := integral_sub_right_eq_self _ x₀
        _ = _ := by
          rw [Measure.integral_comp_smul_of_nonneg (volume : Measure H) p (1 / 2)
            (hR := by norm_num),
            smul_eq_mul]
          unfold p
          rw [integral_add_left_eq_self (fun x : H ↦ Real.exp (-U x)) x₀]
          simp only [one_div, inv_pow, inv_inv]
    have hZReal : (∫ x, Real.exp (-U x)) = (gibbsPartition U).toReal := by
      rw [gibbsPartition]
      simp_rw [gibbsWeight]
      rw [← ofReal_integral_eq_lintegral_ofReal hDensity
        (Eventually.of_forall fun _ ↦ Real.exp_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
    have hBound := integral_mono hWeighted hScaled hDom
    rw [integral_const_mul, hScale, hZReal] at hBound
    rw [gibbsMeasure, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      integral_withDensity_eq_integral_toReal_smul
        (f := gibbsWeight U) (Real.continuous_exp.comp hU.continuous.neg).measurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [gibbsWeight, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
    have hz := ENNReal.toReal_pos hZ₀ hZ
    calc
      _ ≤ (gibbsPartition U).toReal⁻¹ * (Real.exp (u + b / 2) *
          ((2 : ℝ) ^ Module.finrank ℝ H * (gibbsPartition U).toReal)) :=
        mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr hz.le)
      _ = _ := by field_simp

/-- The explicit radial constants give the block drift, the common squared
weight moment bound, and existence of a one-step invariant at the same step sizes. -/
theorem convex_gibbs_ula_explicit_block_moment_setup
    (U : H → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (x₀ : H) (η b : ℝ) (hcrit : gradient U x₀ = 0) (hη : 0 < η) (_hb : 0 ≤ b)
    (htail : ∀ x, η * ‖x - x₀‖ - b ≤ U x - U x₀) :
    let a := convexUlaRadialExponent η
    let γ := convexUlaBlockGamma η
    let hmax := convexUlaMaxStep L η
    let B := convexUlaDriftBudget (Module.finrank ℝ H) η b hmax a
    let M := convexUlaRadialMoment (Module.finrank ℝ H) L η b
    0 < a ∧ 0 ≤ γ ∧ γ < 1 ∧ 0 ≤ B ∧ 0 ≤ M ∧
      0 < hmax ∧ hmax ≤ 1 / 2 ∧ hmax * (L : ℝ) ≤ 1 ∧
      (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2) ∂gibbsMeasure U) ≤
        ENNReal.ofReal M ∧
      ∀ h, 0 < h → h ≤ hmax →
        (∀ x, (∫⁻ z, ENNReal.ofReal (harrisLyapunov a (z - x₀))
            ∂((ulaLawStep U h)^[convexUlaBlockLength h] (Measure.dirac x))) ≤
            ENNReal.ofReal (γ * harrisLyapunov a (x - x₀) + B)) ∧
        (∀ μ : ProbabilityMeasure H,
          (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2) ∂(μ : Measure H)) ≤
            ENNReal.ofReal M →
          ∀ n, (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2)
            ∂((ulaLawStep U h)^[n] (μ : Measure H))) ≤ ENNReal.ofReal M) ∧
        (∀ ν : ProbabilityMeasure H, ulaLawStep U h (ν : Measure H) = (ν : Measure H) →
          (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2) ∂(ν : Measure H)) ≤
            ENNReal.ofReal M) ∧
        (∃ ν : ProbabilityMeasure H, ulaLawStep U h (ν : Measure H) = (ν : Measure H)) := by
  let a := convexUlaRadialExponent η
  let hmax := convexUlaMaxStep L η
  let d := Module.finrank ℝ H
  let k := convexUlaRadialRate η a
  let k₂ := convexUlaRadialRate η (2 * a)
  let b₁ := convexUlaDriftIncrement d η b hmax a
  let b₂ := convexUlaDriftIncrement d η b hmax (2 * a)
  let M := convexUlaRadialMoment d L η b
  have ha : 0 < a := by dsimp [a, convexUlaRadialExponent]; positivity
  have haη : 2 * a = η / 64 := by dsimp [a, convexUlaRadialExponent]; ring
  have hmaxPos : 0 < hmax := by unfold hmax convexUlaMaxStep; positivity
  have hmaxHalf : hmax ≤ 1 / 2 := min_le_left _ _
  have hmaxA : 4 * (2 * a) * hmax ≤ 1 := by
    have hmax' : hmax ≤ 1 / (8 * a) := (min_le_right _ _).trans (min_le_left _ _)
    nlinarith only [(le_div_iff₀ (show 0 < 8 * a by positivity)).1 hmax']
  have hmaxL : hmax * (L : ℝ) ≤ 1 / 2 := by
    have hmax' : hmax ≤ 1 / (2 * (L : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith only [(le_div_iff₀ (show 0 < 2 * (L : ℝ) by positivity)).1 hmax']
  have hmin (x : H) : U x₀ ≤ U x := by
    simpa only [← inner_gradient_left, hcrit, inner_zero_left, add_zero] using
      ULA.convex_first_order hconv hU x₀ x
  obtain ⟨hk, hb₁, hD₁⟩ := ula_radial_drift_at_minimizer_explicit U L hconv hU hLip x₀ hmin
    η b hη htail a hmax ha (by linarith only [haη, ha])
    (by nlinarith only [hmaxA, mul_nonneg ha.le hmaxPos.le]) hmaxL
  obtain ⟨hk₂, hb₂, hD₂⟩ := ula_radial_drift_at_minimizer_explicit U L hconv hU hLip x₀ hmin
    η b hη htail (2 * a) hmax (by positivity) haη.le hmaxA hmaxL
  change 0 < k at hk
  change 0 < k₂ at hk₂
  change 0 ≤ b₁ at hb₁
  change 0 ≤ b₂ at hb₂
  let V (x : H) := harrisLyapunov a (x - x₀)
  let T (x : H) := harrisLyapunov (2 * a) (x - x₀)
  have hV : Continuous V := by dsimp [V, harrisLyapunov, harrisRadius]; fun_prop
  have hT : Continuous T := by dsimp [T, harrisLyapunov, harrisRadius]; fun_prop
  have hV₀ : 0 ≤ V := fun _ ↦ Real.exp_nonneg _
  have hT₀ : 0 ≤ T := fun _ ↦ Real.exp_nonneg _
  have hVT (x : H) : V x ^ 2 = T x := harrisLyapunov_sq a (x - x₀)
  obtain ⟨hTG, hGibbs⟩ :=
    convex_gibbs_radial_moment_le_of_linear_tail U hU hconv hZ x₀ η b (2 * a)
      (by positivity) (by linarith only [haη, hη]) htail
  change Integrable T (gibbsMeasure U) at hTG
  change (∫ x, T x ∂gibbsMeasure U) ≤ convexUlaGibbsMoment d η b at hGibbs
  have hB : 0 ≤ convexUlaDriftBudget d η b hmax a := by
    change 0 ≤ b₁ * Real.exp (k * hmax) / k
    positivity
  have hB₂ : 0 ≤ b₂ * Real.exp (k₂ * hmax) / k₂ := by positivity
  have hMform : M = convexUlaGibbsMoment d η b + b₂ * Real.exp (k₂ * hmax) / k₂ := rfl
  have hGibbs₀ : 0 ≤ convexUlaGibbsMoment d η b := by unfold convexUlaGibbsMoment; positivity
  have hM : 0 ≤ M := hMform.symm ▸ add_nonneg hGibbs₀ hB₂
  have hπT : (∫⁻ x, ENNReal.ofReal (T x) ∂gibbsMeasure U) ≤ ENNReal.ofReal M := by
    rw [← ofReal_integral_eq_lintegral_ofReal hTG (Eventually.of_forall hT₀), hMform]
    exact ENNReal.ofReal_le_ofReal (hGibbs.trans (le_add_of_nonneg_right hB₂))
  refine ⟨ha, Real.exp_nonneg _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hk), hB, hM,
    hmaxPos, hmaxHalf, hmaxL.trans (by norm_num), ?_, ?_⟩
  · simpa only [← hVT, V] using hπT
  · intro h hh hhle
    have hBudget₂ : h * b₂ / (1 - Real.exp (-k₂ * h)) ≤ M := by
      rw [hMform]
      exact (ula_uniform_drift_budget hk₂ hb₂ hh hhle).trans
        (le_add_of_nonneg_left hGibbs₀)
    have hA₂ : Real.exp (-k₂ * h) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith only [mul_pos hk₂ hh])
    have hAM : Real.exp (-k₂ * h) * M + h * b₂ ≤ M := by
      have hbnd := (div_le_iff₀ (sub_pos.mpr hA₂)).1 hBudget₂
      nlinarith only [hbnd]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      have hfull := ula_iterate_radial_moment_le_exp U L hLip V hV hV₀ k b₁ h hmax
        hk hb₁ hh hhle (hD₁ h hh hhle) (Measure.dirac x) (V x) (hV₀ x)
        (by rw [lintegral_dirac]) (convexUlaBlockLength h)
      refine hfull.trans (ENNReal.ofReal_le_ofReal ?_)
      have hstep := hhle.trans (hmaxHalf.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
      have htime := (convex_ula_block_length_bounds hh hstep).2.1
      exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_right htime hk.le])) (hV₀ x)) le_rfl
    · intro μ hInit n
      simp_rw [harrisLyapunov_sq] at hInit ⊢
      exact ulaLawStep_iterate_radial_moment_le U L hLip h T hT hT₀
        (Real.exp (-k₂ * h)) (h * b₂) M (Real.exp_nonneg _) (mul_nonneg hh.le hb₂) hM hAM
        (hD₂ h hh hhle) μ hInit n
    · intro ν hInv
      simp_rw [harrisLyapunov_sq]
      exact (ula_invariant_radial_moment_le U L hLip h T hT hT₀ (Real.exp (-k₂ * h))
        (h * b₂) (Real.exp_nonneg _) hA₂ (mul_nonneg hh.le hb₂) (hD₂ h hh hhle)
        ν hInv).trans (ENNReal.ofReal_le_ofReal hBudget₂)
    · let := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
      have hTnorm (x : H) : (2 * a) * ‖x - x₀‖ ≤ T x := by
        have hr := mul_le_mul_of_nonneg_left (norm_le_harrisRadius (x - x₀))
          (by positivity : 0 ≤ 2 * a)
        have he := Real.add_one_le_exp ((2 * a) * harrisRadius (x - x₀))
        dsimp only [T, harrisLyapunov]
        linarith only [hr, he]
      obtain ⟨ν, hν, _⟩ := ula_exists_invariant_of_radial_drift U L hLip h
        ⟨gibbsMeasure U, inferInstance⟩ x₀ T hT (2 * a) M (by positivity) hM hTnorm
        (Real.exp (-k₂ * h)) (h * b₂) (Real.exp_nonneg _) (mul_nonneg hh.le hb₂) hAM
        (hD₂ h hh hhle) hπT
      exact ⟨ν, hν⟩

/-- The convex Gibbs assumptions give compatible radial drift at one exponent
and uniform moment control at twice the exponent. All constants are uniform
for sufficiently small positive steps. -/
theorem convex_gibbs_ula_block_moment_setup (U : H → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) :
    ∃ (x₀ : H) (a γ B M hmax : ℝ), gradient U x₀ = 0 ∧
      0 < a ∧ 0 ≤ γ ∧ γ < 1 ∧ 0 ≤ B ∧ 0 ≤ M ∧
      0 < hmax ∧ hmax ≤ 1 / 2 ∧ hmax * (L : ℝ) ≤ 1 ∧
      (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2) ∂gibbsMeasure U) ≤
        ENNReal.ofReal M ∧
      ∀ h, 0 < h → h ≤ hmax →
        (∀ x, (∫⁻ z, ENNReal.ofReal (harrisLyapunov a (z - x₀))
            ∂((ulaLawStep U h)^[convexUlaBlockLength h] (Measure.dirac x))) ≤
            ENNReal.ofReal (γ * harrisLyapunov a (x - x₀) + B)) ∧
        (∀ μ : ProbabilityMeasure H,
          (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2) ∂(μ : Measure H)) ≤
            ENNReal.ofReal M →
          ∀ n, (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2)
            ∂((ulaLawStep U h)^[n] (μ : Measure H))) ≤ ENNReal.ofReal M) ∧
        (∀ ν : ProbabilityMeasure H, ulaLawStep U h (ν : Measure H) = (ν : Measure H) →
          (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2) ∂(ν : Measure H)) ≤
            ENNReal.ofReal M) := by
  obtain ⟨x₀, hmin, η, hη, b, hb, htail⟩ :=
    convex_gibbs_exists_minimizer_coercivity U hU.continuous hconv hZ
  have hLoc : IsLocalMin U x₀ := Eventually.of_forall hmin
  have hcrit : gradient U x₀ = 0 := by rw [gradient, hLoc.fderiv_eq_zero, map_zero]
  obtain ⟨ha, hγ₀, hγ₁, hB, hM, hmax₀, hmaxHalf, hmaxL, hπ, setup⟩ :=
    convex_gibbs_ula_explicit_block_moment_setup U L hL hconv hU hLip hZ
      x₀ η b hcrit hη hb htail
  refine ⟨x₀, _, _, _, _, _, hcrit, ha, hγ₀, hγ₁, hB, hM, hmax₀, hmaxHalf, hmaxL, hπ, ?_⟩
  intro h hh hsmall
  obtain ⟨hdrift, hiterate, hinvariant, _⟩ := setup h hh hsmall
  exact ⟨hdrift, hiterate, hinvariant⟩

end ULA.Convex
