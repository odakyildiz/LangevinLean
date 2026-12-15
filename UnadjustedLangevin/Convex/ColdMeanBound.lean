import UnadjustedLangevin.Convex.ColdMean
import UnadjustedLangevin.Convex.ColdMeanScalar

set_option linter.style.header false

/-! # Mean lower bounds on the explicit cold-start accuracy interval -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

variable {ι : Type*} [Fintype ι] [Nonempty ι]
local notation "E" => EuclideanSpace ℝ ι

/-- On the explicit window, persistent accuracy imposes a mean constraint
on every positive step, with no prior stability restriction. -/
theorem convex_ula_cold_mean_window (U : E → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (hm : IsMinOn U univ c) (x : E) (β : ℝ) (hβ : 0 ≤ β)
    (hres : ∀ z, ‖gradient U z - (L : ℝ) • (z - c)‖ ≤ β * ‖z - c‖) :
    let d := (Module.finrank ℝ E : ℝ)
    let R := Real.sqrt (∫ z, ‖z - c‖ ^ 2 ∂gibbsMeasure U)
    let m := ‖∫ z, z - c ∂gibbsMeasure U‖
    let r := ‖x - c‖
    ∀ ε : ℝ, 0 < ε → ε ≤ coldWindow d L R → ∀ h : ℝ, 0 < h → ∀ N : ℕ,
      (∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        ENNReal.ofReal ε) →
      (1 - h * (L : ℝ)) ^ N * r ≤ ε + m +
        β / (L : ℝ) * Real.sqrt (r ^ 2 + 2 * d * ((N : ℝ) * h)) := by
  intro d R m r ε hε he h hh N hacc
  let D := coldStepSlope d L R
  obtain ⟨hD, _, _, _, hwin⟩ := convex_ula_cold_window U L hL hconv hU hLip hZ c hm x
  change 0 < D at hD
  have hhD : h ≤ D * ε := (hwin ε hε he h hh N hacc).1
  have he₁ : ε ≤ 1 / ((L : ℝ) * D) := he.trans (min_le_right _ _)
  have hstep : h * (L : ℝ) ≤ 1 := by
    linarith only [(le_div_iff₀ (by positivity)).mp he₁, mul_le_mul_of_nonneg_right hhD hL.le]
  have hcrit : gradient U c = 0 := by
    rw [gradient, hm.isLocalMin Filter.univ_mem |>.fderiv_eq_zero, map_zero]
  rw [mul_comm _ r, mul_right_comm (2 : ℝ) d]
  exact convex_ula_cold_mean U L hL hconv hU hLip hZ c hcrit x β hβ hres hh hstep hε N
    (hacc N le_rfl)

/-- The mean yields an additional lower coefficient at every tolerance
where the explicit residual test passes. -/
theorem convex_ula_cold_mean_bound (U : E → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (hm : IsMinOn U univ c) (x : E) (β : ℝ) (hβ : 0 ≤ β)
    (hres : ∀ z, ‖gradient U z - (L : ℝ) • (z - c)‖ ≤ β * ‖z - c‖) :
    let d := (Module.finrank ℝ E : ℝ)
    let R := Real.sqrt (∫ z, ‖z - c‖ ^ 2 ∂gibbsMeasure U)
    let D := coldStepSlope d L R
    let m := ‖∫ z, z - c ∂gibbsMeasure U‖
    let r := ‖x - c‖
    ∀ e τ : ℝ, 0 < e → e ≤ coldWindow d L R → (L : ℝ) * D * e < 1 →
      0 < r → 0 ≤ τ → ∀ ε : ℝ, 0 < ε → ε ≤ e →
      m + β / (L : ℝ) * Real.sqrt
        (r ^ 2 + 2 * d * (D * coldMeanSlope r L D e τ * (1 + Real.log (1 / ε)))) ≤ τ * ε →
      ∀ h : ℝ, 0 < h → ∀ N : ℕ,
      (∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        ENNReal.ofReal ε) →
      coldMeanSlope r L D e τ * (1 + Real.log (1 / ε)) / ε ≤ (N : ℝ) := by
  intro d R D m r e τ he hew hcap hr hτ ε hε heε hsmall h hh N hacc
  obtain ⟨hD, _, hw, _, hwin⟩ := convex_ula_cold_window U L hL hconv hU hLip hZ c hm x
  have hhD := (hwin ε hε (heε.trans hew) h hh N hacc).1
  have hmean := convex_ula_cold_mean_window U L hL hconv hU hLip hZ c hm x β hβ hres
    ε hε (heε.trans hew) h hh N hacc
  rw [mul_comm ((1 - h * (L : ℝ)) ^ N)] at hmean
  exact cold_mean_scalar (Nat.cast_nonneg _) hL hD he (hew.trans hw) hcap hr (norm_nonneg _)
    hβ hτ hε heε hh hhD hmean hsmall

end ULA.Convex
