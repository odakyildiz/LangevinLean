import UnadjustedLangevin.Convex.DimensionDrift
import UnadjustedLangevin.Convex.SingleExpRadius

set_option linter.style.header false

/-! # Uniform radial moments for a cold start and the invariant law

The chosen scale P bounds both the initial displacement and the reciprocal
coercivity rate. The same radial estimate then holds along both sequences
of ULA laws at all times and for the numerical invariant law. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

local notation:max "E" d:max => EuclideanSpace ℝ (Fin d)

private theorem single_exp_point_initial (d : ℕ) (L : ℝ≥0) (c x : E d)
    (P : ℝ) (hP : 0 < P) (hx : ‖x - c‖ ≤ P) :
    harrisLyapunov (convexUlaRadialExponent P⁻¹) (x - c) ^ 2 ≤
      convexUlaRadialMoment d L P⁻¹ 1 := by
  let a := convexUlaRadialExponent P⁻¹
  have ha : 0 < a := by unfold a convexUlaRadialExponent; positivity
  have hr : harrisRadius (x - c) ≤ 1 + P := by
    apply (Real.sqrt_le_left (by positivity : 0 ≤ 1 + P)).2
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2, hP]
  have hu : 2 * a * harrisRadius (x - c) ≤ 2 * a + 1 / 2 := by
    apply (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 * a)).trans
    have hap : a * P = 1 / 128 := by unfold a convexUlaRadialExponent; field_simp
    linarith only [hap]
  rw [harrisLyapunov_sq]
  calc
    _ ≤ Real.exp (2 * a + 1 / 2) := Real.exp_le_exp.mpr hu
    _ ≤ convexUlaGibbsMoment d P⁻¹ 1 :=
      le_mul_of_one_le_left (Real.exp_nonneg _) (one_le_pow₀ (by norm_num))
    _ ≤ convexUlaRadialMoment d L P⁻¹ 1 := by
      apply le_add_of_nonneg_right
      unfold convexUlaDriftBudget convexUlaDriftIncrement convexUlaRadialRate
        convexUlaRadialExponent
      positivity

private theorem single_exp_moment_setup
    (d : ℕ) [NeZero d] (U : E d → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hU : Differentiable ℝ U) (hconv : ConvexOn ℝ univ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E d) (hm : IsMinOn U univ c) (P h : ℝ) (hP : 10000 ≤ P)
    (hd : (d : ℝ) ≤ P) (he : Real.exp (d : ℝ) ≤ P)
    (htail : ∀ y, P⁻¹ * ‖y - c‖ - 1 ≤ U y - U c)
    (hh : 0 < h) (hh₁ : h ≤ 1 / 2) (hhL : h * (L : ℝ) ≤ 1 / 2) :
    (∀ x : E d, ‖x - c‖ ≤ P →
      let a := convexUlaRadialExponent P⁻¹
      ∀ n : ℕ, (∫⁻ z, ENNReal.ofReal (harrisLyapunov a (z - c) ^ 2)
        ∂((ulaLawStep U h)^[n] (Measure.dirac x))) ≤ ENNReal.ofReal (P ^ 16) ∧
        (∫⁻ z, ENNReal.ofReal (harrisLyapunov a (z - c) ^ 2)
          ∂((ulaLawStep U h)^[n] (gibbsMeasure U))) ≤ ENNReal.ofReal (P ^ 16)) ∧
    ∃ ν : ProbabilityMeasure (E d),
      ulaLawStep U h (ν : Measure (E d)) = (ν : Measure (E d)) ∧
      (∫⁻ z, ENNReal.ofReal (harrisLyapunov (convexUlaRadialExponent P⁻¹) (z - c) ^ 2)
        ∂(ν : Measure (E d))) ≤ ENNReal.ofReal (P ^ 16) := by
  have hP₀ : 0 < P := by linarith only [hP]
  have hη := inv_pos.mpr hP₀
  have hη₁ := inv_le_one_of_one_le₀ (show 1 ≤ P by linarith only [hP])
  have hcrit : gradient U c = 0 := by
    rw [gradient, hm.isLocalMin Filter.univ_mem |>.fderiv_eq_zero, map_zero]
  have hsetup := convex_gibbs_ula_explicit_block_moment_setup U L hL hconv hU hLip hZ c
    P⁻¹ 1 hcrit hη zero_le_one htail
  rw [finrank_euclideanSpace_fin] at hsetup
  obtain ⟨ha, _, _, _, _, _, _, _, hπ, hstep⟩ := hsetup
  have hmax : h ≤ convexUlaMaxStep L P⁻¹ := by
    refine le_min hh₁ (le_min (hh₁.trans ?_) ?_)
    · apply (le_div_iff₀ (by positivity)).2
      unfold convexUlaRadialExponent
      linarith only [hη₁]
    · apply (le_div_iff₀ (by positivity)).2
      linarith only [hhL]
  obtain ⟨_, hprop, hinv, ν, hν⟩ := hstep h hh hmax
  obtain ⟨_, _, _, hM, _⟩ :=
    convex_dimension_drift d L P⁻¹ P hη hη₁ hP hd he (inv_inv P).le
  have hbound := ENNReal.ofReal_le_ofReal hM
  refine ⟨?_, ν, hν, (hinv ν hν).trans hbound⟩
  intro x hx a n
  refine ⟨(hprop ⟨Measure.dirac x, inferInstance⟩ ?_ n).trans hbound,
    (hprop ⟨gibbsMeasure U, isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ⟩
      hπ n).trans hbound⟩
  change (∫⁻ z, ENNReal.ofReal (harrisLyapunov a (z - c) ^ 2) ∂(Measure.dirac x)) ≤ _
  rw [lintegral_dirac]
  exact ENNReal.ofReal_le_ofReal (single_exp_point_initial d L c x P hP₀ hx)

/-- Both radial moments stay bounded by the same fixed power of P. -/
theorem single_exp_moments (d : ℕ) [NeZero d] (U : E d → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hU : Differentiable ℝ U) (hconv : ConvexOn ℝ univ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c x : E d) (hm : IsMinOn U univ c) (P h : ℝ) (hP : 10000 ≤ P)
    (hd : (d : ℝ) ≤ P) (he : Real.exp (d : ℝ) ≤ P) (hx : ‖x - c‖ ≤ P)
    (htail : ∀ y, P⁻¹ * ‖y - c‖ - 1 ≤ U y - U c)
    (hh : 0 < h) (hh₁ : h ≤ 1 / 2) (hhL : h * (L : ℝ) ≤ 1 / 2) :
    let a := convexUlaRadialExponent P⁻¹
    ∀ n : ℕ, (∫⁻ z, ENNReal.ofReal (harrisLyapunov a (z - c) ^ 2)
      ∂((ulaLawStep U h)^[n] (Measure.dirac x))) ≤ ENNReal.ofReal (P ^ 16) ∧
      (∫⁻ z, ENNReal.ofReal (harrisLyapunov a (z - c) ^ 2)
        ∂((ulaLawStep U h)^[n] (gibbsMeasure U))) ≤ ENNReal.ofReal (P ^ 16) :=
  (single_exp_moment_setup d U L hL hU hconv hLip hZ c hm P h hP hd he htail hh hh₁ hhL).1 x hx

/-- An invariant probability with the same radial moment bound as the two transient laws. -/
theorem single_exp_invariant_moment (d : ℕ) [NeZero d] (U : E d → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hU : Differentiable ℝ U) (hconv : ConvexOn ℝ univ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E d) (hm : IsMinOn U univ c) (P h : ℝ) (hP : 10000 ≤ P)
    (hd : (d : ℝ) ≤ P) (he : Real.exp (d : ℝ) ≤ P)
    (htail : ∀ y, P⁻¹ * ‖y - c‖ - 1 ≤ U y - U c)
    (hh : 0 < h) (hh₁ : h ≤ 1 / 2) (hhL : h * (L : ℝ) ≤ 1 / 2) :
    ∃ ν : ProbabilityMeasure (E d),
      ulaLawStep U h (ν : Measure (E d)) = (ν : Measure (E d)) ∧
      (∫⁻ z, ENNReal.ofReal (harrisLyapunov (convexUlaRadialExponent P⁻¹) (z - c) ^ 2)
        ∂(ν : Measure (E d))) ≤ ENNReal.ofReal (P ^ 16) :=
  (single_exp_moment_setup d U L hL hU hconv hLip hZ c hm P h hP hd he htail hh hh₁ hhL).2

end ULA.Convex
