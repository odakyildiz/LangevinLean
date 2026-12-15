import UnadjustedLangevin.Convex.ColdSpread
import UnadjustedLangevin.Convex.ColdStepLimit

set_option linter.style.header false

/-! # A quantitative accuracy range for cold ULA

The score bound determines a positive accuracy threshold at which all
successful fixed steps are nonexpansive. The short-time spread estimate
then supplies a uniform positive lower bound on the elapsed time.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

/-- Uniform first-order upper bound on the step divided by the tolerance. -/
def coldStepSlope (d L R : ℝ) := 4 * L * R ^ 3 / d ^ 2

/-- Tolerances in this range force hL ≤ 1, regardless of the initial point. -/
def coldWindow (d L R : ℝ) := min 1 (1 / (L * coldStepSlope d L R))

/-- Time needed for the point mass to develop sufficient spread. -/
def coldFloor (d L ε : ℝ) := (Real.sqrt (d / L) - ε) ^ 2 / (2 * d)

private theorem cold_window_small {d L R : ℝ} (hd : 0 < d) (hL : 0 < L) (hR : 0 < R)
    (hdR : d ≤ L * R ^ 2) :
    let e := coldWindow d L R
    4 * e * L * R ≤ d ∧ e < Real.sqrt (d / L) := by
  intro e
  have he : 0 < e := by unfold e coldWindow coldStepSlope; positivity
  have h₁ : e ≤ 1 / (L * (4 * L * R ^ 3 / d ^ 2)) := min_le_right _ _
  rw [← mul_div_assoc, one_div_div] at h₁
  have h₂ := (le_div_iff₀ (by positivity)).mp h₁
  have h₃ : 4 * e * L * R ≤ d := by
    apply (mul_le_mul_iff_left₀ (show 0 < L * R ^ 2 by positivity)).mp
    linarith only [h₂, mul_le_mul_of_nonneg_left hdR hd.le]
  have h₄ : 4 * e ≤ R := by
    apply (mul_le_mul_iff_left₀ (show 0 < L * R by positivity)).mp
    linarith only [h₃, hdR]
  have h₅ : (4 * e) ^ 2 ≤ d / L := by
    rw [le_div_iff₀ hL]
    linarith only [h₃, mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 4 * e * L by positivity)]
  exact ⟨h₃, (by linarith : e < 4 * e).trans_le
    ((Real.le_sqrt (by positivity) (by positivity)).mpr h₅)⟩

private theorem cold_window_growth {d L R ε : ℝ} (hd : 0 < d) (hL : 0 < L) (hR : 0 < R)
    (hdR : d ≤ L * R ^ 2) (hε : 0 < ε) (he : ε ≤ coldWindow d L R) :
    2 * L * (R + ε) * ε ≤ d := by
  have hb := (cold_window_small hd hL hR hdR).1
  have hk : 4 * ε * L * R ≤ d := le_trans (by gcongr) hb
  have hu : ε ≤ R := by
    apply (mul_le_mul_iff_left₀ (show 0 < L * R by positivity)).mp
    linarith only [hk, hdR, show 0 ≤ ε * L * R by positivity]
  linarith only [hk, mul_le_mul_of_nonneg_left hu (show 0 ≤ 2 * L * ε by positivity)]

private theorem cold_window_slope {d L R ε h : ℝ} (hd : 0 < d) (_hL : 0 < L) (hR : 0 < R)
    (hdR : d ≤ L * R ^ 2) (hε : 0 < ε) (hh : 0 < h)
    (hb : h * (d + 2 * L * (R + ε) * ε) ^ 2 ≤ 4 * L * (R + ε) ^ 3 * ε) :
    h ≤ coldStepSlope d L R * ε := by
  have hg : d * (R + ε) ^ 2 ≤ R ^ 2 * (d + 2 * L * (R + ε) * ε) := by
    linarith only [mul_le_mul_of_nonneg_right hdR (show 0 ≤ 2 * (R + ε) * ε by positivity),
      show 0 ≤ d * ε ^ 2 by positivity]
  have hk := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hg 2) hh.le
  unfold coldStepSlope
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ (show 0 < R * (R + ε) ^ 3 by positivity)).mp
  linarith only [hk, mul_le_mul_of_nonneg_left hb (show 0 ≤ R ^ 4 by positivity),
    show 0 ≤ h * d ^ 2 * (R + ε) ^ 3 * ε by positivity]

variable {ι : Type*} [Fintype ι] [Nonempty ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem cold_window_radius (U : E → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (c : E) :
    let d := (Module.finrank ℝ E : ℝ)
    let R := Real.sqrt (∫ z, ‖z - c‖ ^ 2 ∂gibbsMeasure U)
    0 < R ∧ d ≤ (L : ℝ) * R ^ 2 := by
  intro d R
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hs := convex_gibbs_spread U L hL hconv hU hLip hZ c
  have hi := (show 0 < d / (L : ℝ) by positivity).trans_le hs
  refine ⟨Real.sqrt_pos.mpr hi, ?_⟩
  unfold R
  rw [Real.sq_sqrt hi.le, mul_comm]
  exact (div_le_iff₀ hL).mp hs

/-- The unrelaxed step restriction at the actual requested tolerance. -/
theorem convex_ula_cold_window_score (U : E → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (hm : IsMinOn U univ c) (x : E) :
    let d := (Module.finrank ℝ E : ℝ)
    let R := Real.sqrt (∫ z, ‖z - c‖ ^ 2 ∂gibbsMeasure U)
    ∀ ε : ℝ, 0 < ε → ε ≤ coldWindow d L R → ∀ h : ℝ, 0 < h → ∀ N : ℕ,
      (∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        ENNReal.ofReal ε) →
      h * (d + 2 * (L : ℝ) * (R + ε) * ε) ^ 2 ≤ 4 * (L : ℝ) * (R + ε) ^ 3 * ε := by
  intro d R ε hε he h hh N hacc
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨hR, hdR⟩ := cold_window_radius U L hL hconv hU hLip hZ c
  have hcrit : gradient U c = 0 := by
    rw [gradient, hm.isLocalMin Filter.univ_mem |>.fderiv_eq_zero, map_zero]
  exact convex_ula_persistent_step_score U L hL hconv hU hLip hZ c hcrit (Measure.dirac x)
    hh hε N hacc (cold_window_growth hd hL hR hdR hε he)

/-- Every successful step on the stated accuracy range has a uniform linear
ceiling and every count must allow at least the stated elapsed time. -/
theorem convex_ula_cold_window (U : E → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (hm : IsMinOn U univ c) (x : E) :
    let d := (Module.finrank ℝ E : ℝ)
    let R := Real.sqrt (∫ z, ‖z - c‖ ^ 2 ∂gibbsMeasure U)
    let D := coldStepSlope d L R
    let e := coldWindow d L R
    0 < D ∧ 0 < e ∧ e ≤ 1 ∧ 0 < coldFloor d L e ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ e → ∀ h : ℝ, 0 < h → ∀ N : ℕ,
      (∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        ENNReal.ofReal ε) →
      h ≤ D * ε ∧ coldFloor d L e ≤ coldFloor d L ε ∧ coldFloor d L ε ≤ (N : ℝ) * h := by
  intro d R D e
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨hR, hdR⟩ := cold_window_radius U L hL hconv hU hLip hZ c
  change 0 < R at hR
  have hD : 0 < D := by unfold D coldStepSlope; positivity
  have he : 0 < e := lt_min zero_lt_one (one_div_pos.mpr (mul_pos hL hD))
  have hs : e < Real.sqrt (d / (L : ℝ)) := (cold_window_small hd hL hR hdR).2
  have hp : 0 < Real.sqrt (d / (L : ℝ)) - e := sub_pos.mpr hs
  refine ⟨hD, he, min_le_left _ _, div_pos (sq_pos_of_pos hp) (by positivity), ?_⟩
  intro ε hε heε h hh N hacc
  have hcap := convex_ula_cold_window_score U L hL hconv hU hLip hZ c hm x ε hε heε h hh N hacc
  have hhD : h ≤ D * ε := cold_window_slope hd hL hR hdR hε hh hcap
  have he₁ : ε ≤ 1 / ((L : ℝ) * D) := heε.trans (min_le_right _ _)
  have hstep : h * (L : ℝ) ≤ 1 := by
    linarith only [(le_div_iff₀ (by positivity)).mp he₁, mul_le_mul_of_nonneg_right hhD hL.le]
  refine ⟨hhD, ?_, convex_ula_cold_spread U L hL hconv hU hLip hZ x hh hstep hε N
    (hacc N le_rfl) (heε.trans hs.le)⟩
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hp.le (sub_le_sub_left heε _) 2) (by positivity)

end ULA.Convex
