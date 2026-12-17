import UnadjustedLangevin.Convex.DimensionDrift

set_option linter.style.header false

/-! # Radial drift and projections over a long ULA block -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The weight is independent of the requested accuracy. -/
def pairRadial (P : ℝ) (c z : E) : ℝ :=
  harrisLyapunov (convexUlaRadialExponent P⁻¹) (z - c)

theorem pairRadial_continuous (P : ℝ) (c : E) : Continuous (pairRadial P c) := by
  unfold pairRadial harrisLyapunov harrisRadius
  fun_prop

theorem pairRadial_one {P : ℝ} (hp : 0 < P) (c z : E) : 1 ≤ pairRadial P c z := by
  apply Real.one_le_exp_iff.mpr
  exact mul_nonneg (by unfold convexUlaRadialExponent; positivity)
    (zero_le_one.trans (one_le_harrisRadius _))

theorem pairRadial_sq {P : ℝ} (hP : 10000 ≤ P) (c z : E) :
    ‖z - c‖ ^ 2 ≤ P ^ 4 * pairRadial P c z := by
  have hp : 0 < P := by linarith
  let t := convexUlaRadialExponent P⁻¹ * harrisRadius (z - c)
  have ht : 0 ≤ t := Real.one_le_exp_iff.mp (pairRadial_one hp c z)
  have hr : ‖z - c‖ ≤ P ^ 2 * Real.exp (t / 2) := by
    calc
      _ ≤ harrisRadius (z - c) := norm_le_harrisRadius _
      _ = (256 * P) * (t / 2) := by unfold t convexUlaRadialExponent; field_simp; ring
      _ ≤ _ := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · nlinarith
        · linarith only [Real.add_one_le_exp (t / 2)]
  apply (pow_le_pow_left₀ (norm_nonneg _) hr 2).trans
  rw [mul_pow, ← pow_mul, sq (Real.exp _), ← Real.exp_add, add_halves]
  exact le_rfl

/-- After time P²⁴ the initial weight has coefficient at most one half. -/
theorem pairRadial_drift (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (c : E) (hm : IsMinOn U univ c)
    (P : ℝ) (hP : 10000 ≤ P) (he : Real.exp (Module.finrank ℝ E : ℝ) ≤ P)
    (htail : ∀ y, P⁻¹ * ‖y - c‖ - 1 ≤ U y - U c)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ convexUlaMaxStep L P⁻¹)
    (n : ℕ) (ht : P ^ 24 ≤ (n : ℝ) * h) (x : E) :
    let μ := (ulaLawStep U h)^[n] (Measure.dirac x)
    Integrable (pairRadial P c) μ ∧
      (∫ z, pairRadial P c z ∂μ) ≤ pairRadial P c x / 2 + P ^ 16 := by
  intro μ
  let d := Module.finrank ℝ E
  let a := convexUlaRadialExponent P⁻¹
  let H := convexUlaMaxStep L P⁻¹
  let k := convexUlaRadialRate P⁻¹ a
  have hp : 0 < P := by linarith
  have hp' : 1 ≤ P := by linarith
  have hd : (d : ℝ) ≤ P := by linarith only [he, Real.add_one_le_exp (d : ℝ)]
  have hη : 0 < P⁻¹ := by positivity
  have ha : 0 < a := by unfold a convexUlaRadialExponent; positivity
  have hH : 4 * a * H ≤ 1 := by
    have h₁ : H ≤ 1 / (8 * a) := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [(le_div_iff₀ (show 0 < 8 * a by positivity)).1 h₁]
  have hHL : H * (L : ℝ) ≤ 1 / 2 := by
    have h₁ : H ≤ 1 / (2 * (L : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [(le_div_iff₀ (show 0 < 2 * (L : ℝ) by positivity)).1 h₁]
  obtain ⟨hk, hb, hD⟩ := ula_radial_drift_at_minimizer_explicit U L hconv hU hLip c
    (fun z ↦ hm (mem_univ z)) P⁻¹ 1 hη htail a H ha
    (by unfold a convexUlaRadialExponent; linarith) hH hHL
  have hv (z : E) : 0 ≤ pairRadial P c z := Real.exp_nonneg _
  have hd' := ula_iterate_radial_moment_le_exp U L hLip (pairRadial P c)
    (pairRadial_continuous P c) hv k _ h H hk hb hh hh' (hD h hh hh') (Measure.dirac x)
    _ (hv x) (by rw [lintegral_dirac]) n
  have hB := (convex_dimension_drift d L P⁻¹ P hη (inv_le_one_of_one_le₀ hp')
    hP hd he (inv_inv P).le).2.1
  have htime : 1 ≤ k * ((n : ℝ) * h) := by
    have h₃ : 4096 * P ^ 2 ≤ P ^ 3 := by rw [pow_succ' P 2]; gcongr; linarith
    calc
      1 = k * (4096 * P ^ 2) := by
        unfold k convexUlaRadialRate a convexUlaRadialExponent
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (h₃.trans ((pow_le_pow_right₀ hp' (by decide : 3 ≤ 24)).trans ht)) hk.le
  have he' : Real.exp (-k * ((n : ℝ) * h)) ≤ 1 / 2 := by
    rw [neg_mul, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [htime, Real.add_one_le_exp (k * ((n : ℝ) * h))])
  have hi : Integrable (pairRadial P c) μ :=
    ⟨(pairRadial_continuous P c).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hv)).2
        (hd'.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hv)] at hd'
  apply (ENNReal.ofReal_le_ofReal_iff (by have := hv x; positivity)).mp
  apply hd'.trans
  apply ENNReal.ofReal_le_ofReal
  exact add_le_add ((mul_le_mul_of_nonneg_right he' (hv x)).trans_eq (by ring)) hB

/-- Every centered linear test has a controlled second moment. -/
theorem pairRadial_projection (μ : Measure E) (P : ℝ) (hP : 10000 ≤ P) (c v : E)
    (hV : Integrable (pairRadial P c) μ) :
    MemLp (fun z ↦ ⟪v, z - c⟫) 2 μ ∧
    (∫ z, ⟪v, z - c⟫ ^ 2 ∂μ) ≤ ‖v‖ ^ 2 * (P ^ 4 * ∫ z, pairRadial P c z ∂μ) := by
  have hm : Measurable (fun z : E ↦ ⟪v, z - c⟫) := by fun_prop
  have hle (z : E) : ⟪v, z - c⟫ ^ 2 ≤ ‖v‖ ^ 2 * (P ^ 4 * pairRadial P c z) := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v (z-c)) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pairRadial_sq hP c z) (sq_nonneg _)
  have hI := (hV.const_mul (P ^ 4)).const_mul (‖v‖ ^ 2)
  have hi : Integrable (fun z ↦ ⟪v, z - c⟫ ^ 2) μ :=
    hI.mono' (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun z ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ⟪v, z - c⟫)] using hle z)
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi, ?_⟩
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_mono hi hI hle

end ULA.Convex
