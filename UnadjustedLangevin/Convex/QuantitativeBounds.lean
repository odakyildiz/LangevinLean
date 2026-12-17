import UnadjustedLangevin.Convex.StationaryBlock
import UnadjustedLangevin.Convex.BiasPropagation
import UnadjustedLangevin.Convex.LowerBias

set_option linter.style.header false

/-! # Explicit assembly of the stationary bias and last-iterate estimates -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

variable {ι : Type*} [Fintype ι] [Nonempty ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The target bounds use the same constant for the two upper estimates. -/
def ConvexUlaBounds (U : E → ℝ) (x₀ : E) (a c C cBias hmax : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ hmax → ∃ πh : ProbabilityMeasure E,
    ulaLawStep U h (πh : Measure E) = (πh : Measure E) ∧
    (∀ ν : ProbabilityMeasure E, ulaLawStep U h (ν : Measure E) = (ν : Measure E) → ν = πh) ∧
    wasserstein2 (πh : Measure E) (gibbsMeasure U) ≠ ⊤ ∧
    cBias * h ≤ wasserstein2Real (πh : Measure E) (gibbsMeasure U) ∧
    wasserstein2Real (πh : Measure E) (gibbsMeasure U) ≤ C * h ∧
    (∀ (x : E) (n : ℕ),
      wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≠ ⊤ ∧
      wasserstein2Real ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        C * Real.exp (a * ‖x - x₀‖) * Real.exp (-(c * (n : ℝ) * h)) + C * h) ∧
    (∀ μ : ProbabilityMeasure E,
      Integrable (fun x ↦ harrisLyapunov a (x - x₀) ^ 2) (μ : Measure E) →
      ∀ n : ℕ,
        wasserstein2 ((ulaLawStep U h)^[n] (μ : Measure E)) (gibbsMeasure U) ≠ ⊤ ∧
        wasserstein2Real ((ulaLawStep U h)^[n] (μ : Measure E)) (gibbsMeasure U) ≤
          C * Real.sqrt (1 + ∫ x, harrisLyapunov a (x - x₀) ^ 2 ∂(μ : Measure E)) *
            Real.exp (-(c * (n : ℝ) * h)) + C * h)

/-- A strictly positive block factor above the square root of the squared contraction. -/
def convexUlaBlockFactor (q : ℝ) : ℝ := (1 + Real.sqrt q) / 2

/-- The exponential rate in elapsed time. -/
def convexUlaDecayRate (q : ℝ) : ℝ := -Real.log (convexUlaBlockFactor q) / 2

/-- The block defect after including the radial moment bound. -/
def convexUlaBlockError (L : ℝ≥0) (G β M : ℝ) : ℝ :=
  ((1 + 2 * (L : ℝ)) * (4 * G * Real.sqrt 2)) *
    Real.sqrt (1 + β * Real.sqrt M)

/-- The geometric transient prefactor before multiplying by the initial radius weight. -/
def convexUlaStartConstant (a β q M : ℝ) : ℝ :=
  Real.sqrt (4 * (1 + β) / a ^ 2 * (1 + M)) * Real.exp (a - Real.log (convexUlaBlockFactor q))

/-- A common prefactor for the geometric transient and the stationary bias. -/
def convexUlaUpperConstant (L : ℝ≥0) (G a β q M : ℝ) : ℝ :=
  max 1 (max (convexUlaStartConstant a β q M)
    (convexUlaBlockError L G β M / (1 - convexUlaBlockFactor q)))

/-- A uniform positive bound on the centered second moments of both invariant laws. -/
def convexUlaSecondMomentBound (a M : ℝ) : ℝ := 1 + (2 / (2 * a) ^ 2) * M

/-- The linear stationary lower bound from the two radial moment identities. -/
def convexUlaLowerConstant (d : ℕ) (L a M : ℝ) : ℝ :=
  let S := convexUlaSecondMomentBound a M
  (d : ℝ) ^ 2 / (4 * L * S * Real.sqrt S)

set_option maxHeartbeats 1000000 in
-- The proof converts the extended Wasserstein bounds and compares the explicit constants.
/-- Assemble the Gaussian ULA bounds with their numerical dependence on the
radial, contraction and stationary block estimates visible in the conclusion. -/
theorem convex_ula_first_order_of_weighted_data
    (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (x₀ : E) (G a β q M hmax : ℝ)
    (hG : stationaryBrownianDriftConstant U L (gibbsMeasure U) ≤ G) (hcrit : gradient U x₀ = 0)
    (ha : 0 < a) (hβ : 0 ≤ β) (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hM : 0 ≤ M)
    (hhmax : hmax ≤ 1 / 2) (hhmaxL : hmax * (L : ℝ) ≤ 1)
    (hπRadial : (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2) ∂gibbsMeasure U)
      ≤ ENNReal.ofReal M)
    (hEulerRadial : ∀ h, 0 < h → h ≤ hmax → ∀ n,
      (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2)
        ∂((ulaLawStep U h)^[n] (gibbsMeasure U))) ≤ ENNReal.ofReal M)
    (hInvariantRadial : ∀ h, 0 < h → h ≤ hmax →
      ∀ ν : ProbabilityMeasure E, ulaLawStep U h (ν : Measure E) = (ν : Measure E) →
      (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2) ∂(ν : Measure E)) ≤ ENNReal.ofReal M)
    (hExists : ∀ h, 0 < h → h ≤ hmax → ∃ ν : ProbabilityMeasure E,
      ulaLawStep U h (ν : Measure E) = (ν : Measure E))
    (hSecant : ∀ h, 0 < h → h ≤ hmax → ∀ (j : ℕ) (x y : E),
      (∫⁻ w, ENNReal.ofReal (‖synchronousPosition U h x w (convexUlaBlockLength h * j) -
          synchronousPosition U h y w (convexUlaBlockLength h * j)‖ ^ 2) ∂synchronousGaussian) ≤
        ENNReal.ofReal (q ^ j * (‖x - y‖ ^ 2 *
          (((1 + β * harrisLyapunov a (x - x₀)) + (1 + β * harrisLyapunov a (y - x₀))) / 2)))) :
    0 < convexUlaDecayRate q ∧ 0 < convexUlaUpperConstant L G a β q M ∧
    0 < convexUlaLowerConstant (Module.finrank ℝ E) L a M ∧
    ConvexUlaBounds U x₀ a (convexUlaDecayRate q) (convexUlaUpperConstant L G a β q M)
      (convexUlaLowerConstant (Module.finrank ℝ E) L a M) hmax := by
  let π := gibbsMeasure U
  have : IsProbabilityMeasure π :=
    isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  let r := convexUlaBlockFactor q
  have hSqrtQ : Real.sqrt q < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hq₀ hq₁
  have hrq : Real.sqrt q ≤ r := by dsimp [r, convexUlaBlockFactor]; linarith only [hSqrtQ]
  have hr₀ : 0 < r := by dsimp [r, convexUlaBlockFactor]; positivity
  have hr₁ : r < 1 := by dsimp [r, convexUlaBlockFactor]; linarith only [hSqrtQ]
  let c := convexUlaDecayRate q
  have hc : 0 < c := by dsimp [c, convexUlaDecayRate]; linarith only [Real.log_neg hr₀ hr₁]
  let D₀ := (1 + 2 * (L : ℝ)) * (4 * stationaryBrownianDriftConstant U L π * Real.sqrt 2)
  have hD₀ : 0 ≤ D₀ := by
    dsimp only [D₀]
    have := stationaryBrownianDriftConstant_nonneg U L π
    positivity
  let R := 1 + β * Real.sqrt M
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hG₀ : 0 ≤ G := (stationaryBrownianDriftConstant_nonneg U L π).trans hG
  let D := convexUlaBlockError L G β M
  have hD : 0 ≤ D := by dsimp [D, convexUlaBlockError]; positivity
  have hDle : D₀ * Real.sqrt R ≤ D := by
    dsimp only [D₀, D, convexUlaBlockError]
    gcongr
  let Cpoint := convexUlaStartConstant a β q M
  have hCpoint : 0 ≤ Cpoint := by dsimp [Cpoint, convexUlaStartConstant]; positivity
  let C := convexUlaUpperConstant L G a β q M
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hpointC : Cpoint ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hDC : D / (1 - r) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  let S := convexUlaSecondMomentBound a M
  have hS : 0 < S := by dsimp [S, convexUlaSecondMomentBound]; positivity
  have hMomentS : (2 / (2 * a) ^ 2) * M ≤ S := by dsimp [S, convexUlaSecondMomentBound]; linarith
  have hdim : 0 < (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  let cBias := convexUlaLowerConstant (Module.finrank ℝ E) L a M
  have hCb : 0 < cBias := by
    change 0 < (Module.finrank ℝ E : ℝ) ^ 2 / (4 * (L : ℝ) * S * Real.sqrt S)
    positivity
  refine ⟨hc, hC, hCb, ?_⟩
  intro h hh hle
  have hOne : h ≤ 1 := hle.trans (hhmax.trans (by norm_num))
  have hStep : (L : ℝ) * h ≤ 2 := by
    rw [mul_comm]
    exact ((mul_le_mul_of_nonneg_right hle L.coe_nonneg).trans hhmaxL).trans (by norm_num)
  let m := convexUlaBlockLength h
  have hmTime : (m : ℝ) * h ≤ 2 := (convex_ula_block_length_bounds hh hOne).2.2
  obtain ⟨ν, hInv⟩ := hExists h hh hle
  have hνRadial := hInvariantRadial h hh hle ν hInv
  obtain ⟨defect, hDefect⟩ :=
    convex_ula_gibbs_weighted_block_defect U L hU hconv hLip hZ m hh hOne hStep hmTime
      x₀ a β M hβ hM hπRadial (hEulerRadial h hh hle m)
  have hDefectLe : (D₀ * h) ^ 2 * R ≤ (D * h) ^ 2 := by
    calc
      _ = (D₀ * Real.sqrt R * h) ^ 2 := by
        symm
        calc
          _ = (D₀ * h) ^ 2 * (Real.sqrt R) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hR]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hDle hh.le) _
  obtain ⟨hBias, hLast, hUnique, hLastLaw⟩ :=
    convex_ula_last_iterate_of_contracted_weighted_defect U L hconv hU hLip π (ν : Measure E)
      hh hOne hStep ha hβ hq₀ hrq hr₀ hr₁ hD hM x₀ hInv hπRadial hνRadial
      (hSecant h hh hle) ⟨defect, hDefect.trans (ENNReal.ofReal_le_ofReal hDefectLe)⟩
  have hπRadial₂ := hπRadial
  have hνRadial₂ := hνRadial
  simp_rw [harrisLyapunov_sq] at hπRadial₂ hνRadial₂
  obtain ⟨_, hπS⟩ := centered_sq_moment_le_of_radial_lyapunov π
    x₀ (2 * a) M (by positivity) hM hπRadial₂
  obtain ⟨hνL2, hνS⟩ := centered_sq_moment_le_of_radial_lyapunov (ν : Measure E)
    x₀ (2 * a) M (by positivity) hM hνRadial₂
  have hLower := convex_ula_invariant_wasserstein2Real_lower U L hL hconv hU hLip hZ
    x₀ hcrit h hh (ν : Measure E) hInv hνL2 S hS (hνS.trans hMomentS) (hπS.trans hMomentS)
  have hSmall : D * h / (1 - r) ≤ C * h := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hDC hh.le
  have hclock (n : ℕ) : (Real.log r / 2) * (n : ℝ) * h = -(c * (n : ℝ) * h) := by
    change (Real.log r / 2) * (n : ℝ) * h = -(-Real.log r / 2 * (n : ℝ) * h)
    ring
  refine ⟨ν, hInv, ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBias, hLower, ?_, ?_, ?_⟩
  · intro μ hμ
    exact ProbabilityMeasure.toMeasure_injective (hUnique μ hμ (hInvariantRadial h hh hle μ hμ))
  · exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hBias).trans hSmall
  · intro x n
    refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hLast x n), ?_⟩
    have hLastReal := ENNReal.toReal_le_of_le_ofReal
      (show 0 ≤ Cpoint * Real.exp (a * ‖x - x₀‖) *
        Real.exp ((Real.log r / 2) * (n : ℝ) * h) + D * h / (1 - r) by positivity) (hLast x n)
    rw [hclock n] at hLastReal
    exact hLastReal.trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpointC (Real.exp_nonneg _))
        (Real.exp_nonneg _)) hSmall)
  · intro μ hμ n
    let V₂ (x : E) := harrisLyapunov a (x - x₀) ^ 2
    let M' := ∫ x, V₂ x ∂(μ : Measure E)
    let K := 4 * (1 + β) / a ^ 2
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hM' : 0 ≤ M' := integral_nonneg (fun _ ↦ sq_nonneg _)
    have hμRadial : (∫⁻ x, ENNReal.ofReal (V₂ x) ∂(μ : Measure E)) ≤ ENNReal.ofReal M' := by
      rw [← ofReal_integral_eq_lintegral_ofReal hμ (Filter.Eventually.of_forall
        (fun x ↦ sq_nonneg (harrisLyapunov a (x - x₀))))]
    have hsqrt : Real.sqrt (K * (M' + M)) ≤ Real.sqrt (K * (1 + M)) * Real.sqrt (1 + M') := by
      rw [← Real.sqrt_mul (by positivity), mul_assoc]
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hM hM']) hK
    have hE : Real.exp (-Real.log r) ≤ Real.exp (a - Real.log r) :=
      Real.exp_le_exp.mpr (by linarith only [ha])
    have hCoeff : Real.sqrt (K * (M' + M)) * Real.exp (-Real.log r) ≤
        C * Real.sqrt (1 + M') := by
      calc
        _ ≤ (Real.sqrt (K * (1 + M)) * Real.sqrt (1 + M')) * Real.exp (a - Real.log r) :=
          mul_le_mul hsqrt hE (Real.exp_nonneg _) (by positivity)
        _ = Cpoint * Real.sqrt (1 + M') := by
          dsimp only [Cpoint, convexUlaStartConstant, K, r]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hpointC (Real.sqrt_nonneg _)
    have hExtended := hLastLaw μ M' hM' hμRadial n
    refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hExtended, ?_⟩
    have hBound := ENNReal.toReal_le_of_le_ofReal
      (show 0 ≤ Real.sqrt (K * (M' + M)) * Real.exp (-Real.log r) *
        Real.exp ((Real.log r / 2) * (n : ℝ) * h) + D * h / (1 - r) by positivity)
      hExtended
    rw [hclock n] at hBound
    exact hBound.trans (add_le_add
      (mul_le_mul_of_nonneg_right hCoeff (Real.exp_nonneg _)) hSmall)

end ULA.Convex
