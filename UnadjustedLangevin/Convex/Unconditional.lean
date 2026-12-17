import UnadjustedLangevin.Convex.QuantitativeBounds
import UnadjustedLangevin.Convex.QuantitativeCoercivity
import UnadjustedLangevin.Convex.GradientFourthMoment

set_option linter.style.header false

/-! # First-order Wasserstein bias for unadjusted Langevin under convexity -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

variable {ι : Type*} [Fintype ι] [Nonempty ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 1000000 in
-- Elaboration unfolds the shared constants across the three quantitative proofs.
private theorem convex_gibbs_ula_of_grid_cap
    (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (x₀ : E) (hMin : IsMinOn U univ x₀) (G : ℝ)
    (hG : stationaryBrownianDriftConstant U L (gibbsMeasure U) ≤ G) :
    let d := Module.finrank ℝ E
    let η := convexCoercivityRate U L x₀
    let a := convexUlaRadialExponent η
    let hmax := convexUlaMaxStep L η
    let γ := convexUlaBlockGamma η
    let B := convexUlaDriftBudget d η 1 hmax a
    let M := convexUlaRadialMoment d L η 1
    let β := convexULASecantBeta x₀ x₀ L η 1 a γ B
    let q := convexULASecantRate x₀ x₀ L η 1 a γ B
    let c := convexUlaDecayRate q
    let C := convexUlaUpperConstant L G a β q M
    let cBias := convexUlaLowerConstant d L a M
    0 < a ∧ 0 < hmax ∧ 0 < c ∧ 0 < C ∧ 0 < cBias ∧
      ConvexUlaBounds U x₀ a c C cBias hmax := by
  let d := Module.finrank ℝ E
  let η := convexCoercivityRate U L x₀
  let a := convexUlaRadialExponent η
  let hmax := convexUlaMaxStep L η
  let γ := convexUlaBlockGamma η
  let B := convexUlaDriftBudget d η 1 hmax a
  let M := convexUlaRadialMoment d L η 1
  let β := convexULASecantBeta x₀ x₀ L η 1 a γ B
  let q := convexULASecantRate x₀ x₀ L η 1 a γ B
  have hLocal : IsLocalMin U x₀ := hMin.isLocalMin Filter.univ_mem
  have hcrit : gradient U x₀ = 0 := by rw [gradient, hLocal.fderiv_eq_zero, map_zero]
  obtain ⟨hη, hTail⟩ := convex_gibbs_quantitative_coercivity U L hL hU hconv hLip hZ x₀ hMin
  obtain ⟨ha, hγ₀, hγ₁, hB, hM, hhmax₀, hhmax, hhmaxL, hπ, hSetup⟩ :=
    convex_gibbs_ula_explicit_block_moment_setup U L hL hconv hU hLip hZ x₀ η 1 hcrit hη
      zero_le_one hTail
  obtain ⟨hβ, hq₀, hq₁, hSecant⟩ := convex_ula_weighted_secant_explicit U L hL hconv hU hLip
    x₀ hcrit η 1 hη hTail x₀ a γ B hmax ha hγ₀ hγ₁ hB hhmax hhmaxL
    (fun h hh hle ↦ (hSetup h hh hle).1)
  let π : ProbabilityMeasure E := ⟨gibbsMeasure U,
    isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ⟩
  exact ⟨ha, hhmax₀, convex_ula_first_order_of_weighted_data U L hL hconv hU hLip hZ
    x₀ _ a β q M hmax hG hcrit ha hβ.le hq₀ hq₁ hM hhmax hhmaxL hπ
    (fun h hh hle ↦ (hSetup h hh hle).2.1 π hπ)
    (fun h hh hle ↦ (hSetup h hh hle).2.2.1)
    (fun h hh hle ↦ (hSetup h hh hle).2.2.2) hSecant⟩

/-- The explicit constants in the first-order bounds, about any minimizer of the potential.
The only target inputs are convexity, differentiability with the given Lipschitz gradient bound,
and finiteness of the Gibbs partition. -/
theorem convex_gibbs_ula_first_order_explicit
    (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (x₀ : E) (hMin : IsMinOn U univ x₀) :
    let d := Module.finrank ℝ E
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
  let d := Module.finrank ℝ E
  let η := convexCoercivityRate U L x₀
  let a := convexUlaRadialExponent η
  obtain ⟨hη, hTail⟩ := convex_gibbs_quantitative_coercivity U L hL hU hconv hLip hZ x₀ hMin
  have ha : 0 < a := by dsimp [a, convexUlaRadialExponent]; positivity
  have hLocal : IsLocalMin U x₀ := hMin.isLocalMin Filter.univ_mem
  have hcrit : gradient U x₀ = 0 := by rw [gradient, hLocal.fderiv_eq_zero, map_zero]
  obtain ⟨hGibbsInt, hGibbsIntegral⟩ :=
    convex_gibbs_radial_moment_le_of_linear_tail U hU hconv hZ x₀ η 1 (2 * a)
      (by positivity) (by dsimp [a, convexUlaRadialExponent]; linarith) hTail
  let Mπ := convexUlaGibbsMoment d η 1
  have hMπ : 0 ≤ Mπ := by dsimp [Mπ, convexUlaGibbsMoment]; positivity
  have hGibbs : (∫⁻ x, ENNReal.ofReal (harrisLyapunov (2 * a) (x - x₀)) ∂gibbsMeasure U) ≤
      ENNReal.ofReal Mπ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hGibbsInt
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hGibbsIntegral
  have hG : stationaryBrownianDriftConstant U L (gibbsMeasure U) ≤
      convexUlaDriftGridCap d L (2 * a) Mπ := by
    rw [show d = Fintype.card ι from finrank_euclideanSpace]
    exact stationaryBrownianDriftConstant_le_of_radial U L hLip x₀ hcrit (2 * a) Mπ
      (by positivity) hMπ hGibbs
  exact convex_gibbs_ula_of_grid_cap U L hL hconv hU hLip hZ x₀ hMin _ hG

/-- The explicit first-order bounds with a stationary quadrature coefficient of order
`√d` at fixed `L`. The radial weight and block contraction retain their stated constants. -/
theorem convex_gibbs_ula_first_order_explicit_gradient_moment
    (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (x₀ : E) (hMin : IsMinOn U univ x₀) :
    let d := Module.finrank ℝ E
    let η := convexCoercivityRate U L x₀
    let a := convexUlaRadialExponent η
    let hmax := convexUlaMaxStep L η
    let γ := convexUlaBlockGamma η
    let B := convexUlaDriftBudget d η 1 hmax a
    let M := convexUlaRadialMoment d L η 1
    let β := convexULASecantBeta x₀ x₀ L η 1 a γ B
    let q := convexULASecantRate x₀ x₀ L η 1 a γ B
    let c := convexUlaDecayRate q
    let G := convexUlaGradientGridCap d L
    let C := convexUlaUpperConstant L G a β q M
    let cBias := convexUlaLowerConstant d L a M
    0 < a ∧ 0 < hmax ∧ 0 < c ∧ 0 < C ∧ 0 < cBias ∧
      ConvexUlaBounds U x₀ a c C cBias hmax := by
  apply convex_gibbs_ula_of_grid_cap U L hL hconv hU hLip hZ x₀ hMin
  rw [finrank_euclideanSpace]
  exact stationaryBrownianDriftConstant_le_gradient_grid_cap U L hconv hU hLip hZ

set_option maxHeartbeats 1000000 in
-- The weighted block estimates and the two Wasserstein bounds use a common set of constants.
/-- For every finite-dimensional convex Gibbs target with Lipschitz gradient, the ordinary
Gaussian ULA kernel has a unique invariant law for all sufficiently small positive steps.
The stationary Wasserstein bias is of order the step size. The last iterate from a point
or a law with the displayed exponential moment has a geometric transient in elapsed
time and a first-order bias. All the distances in the bounds are finite. -/
theorem convex_gibbs_ula_first_order
    (U : E → ℝ) (L : ℝ≥0) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) :
    ∃ (x₀ : E) (a c C cBias hmax : ℝ),
      IsMinOn U univ x₀ ∧ 0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < cBias ∧ 0 < hmax ∧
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
                Real.exp (-(c * (n : ℝ) * h)) + C * h) := by
  let L₀ : ℝ≥0 := L + 1
  have hL₀ : 0 < (L₀ : ℝ) := by dsimp [L₀]; positivity
  have hLip₀ : LipschitzWith L₀ (gradient U) :=
    hLip.weaken (show L ≤ L₀ from le_add_of_nonneg_right zero_le_one)
  obtain ⟨x₀, hMin⟩ := convex_gibbs_exists_minimizer U hU.continuous hconv hZ
  have hMinOn : IsMinOn U univ x₀ := fun x _ ↦ hMin x
  obtain ⟨ha, hhmax, hc, hC, hcb, hBounds⟩ :=
    convex_gibbs_ula_first_order_explicit U L₀ hL₀ hconv hU hLip₀ hZ x₀ hMinOn
  exact ⟨x₀, _, _, _, _, _, hMinOn, ha, hc, hC, hcb, hhmax, hBounds⟩

end ULA.Convex
