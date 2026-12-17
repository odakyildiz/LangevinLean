import UnadjustedLangevin.Convex.ShiftSmoothing

set_option linter.style.header false

/-! # Differences of endpoint expectations under a Gaussian shift

Truncation extends the power-two inequality to square-integrable tests.
Translating the test by a constant then recovers a bound vanishing with
the initial separation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace ULA.Convex
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The power-two estimate extends to every real test integrable under the
first endpoint law with finite second moment under the second law. -/
theorem convex_ula_shift_lp (U : E → ℝ) (L : ℝ≥0) (hU : Differentiable ℝ U)
    (hconv : ConvexOn ℝ univ U) (hLip : LipschitzWith L (gradient U))
    {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (n : ℕ) (hn : 0 < n) (x y : E) (f : E → ℝ) (hf : Measurable f)
    (hx : Integrable f ((ulaLawStep U h)^[n] (Measure.dirac x)))
    (hy : MemLp f 2 ((ulaLawStep U h)^[n] (Measure.dirac y))) :
    (∫ z, f z ∂((ulaLawStep U h)^[n] (Measure.dirac x))) ^ 2 ≤
      Real.exp (‖x - y‖ ^ 2 / (2 * n * h)) *
        ∫ z, f z ^ 2 ∂((ulaLawStep U h)^[n] (Measure.dirac y)) := by
  let μ := (ulaLawStep U h)^[n] (Measure.dirac x)
  let ν := (ulaLawStep U h)^[n] (Measure.dirac y)
  let F (k : ℕ) := {z | ‖f z‖ ≤ (k : ℝ)}.indicator f
  have hm (k : ℕ) : Measurable (F k) :=
    hf.indicator (measurableSet_le hf.norm measurable_const)
  have hb (k : ℕ) (z : E) : ‖F k z‖ ≤ k := by
    simp only [F, Set.indicator, mem_ofPred_eq]
    split
    · assumption
    · simp
  have hl (k : ℕ) (z : E) : ‖F k z‖ ≤ ‖f z‖ := by
    simp only [F, Set.indicator, mem_ofPred_eq]
    split <;> simp
  have hc : Tendsto (fun k ↦ ∫ z, F k z ∂μ) atTop (𝓝 (∫ z, f z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun z ↦ ‖f z‖)
      (fun k ↦ (hm k).aestronglyMeasurable) hx.norm (fun k ↦ ae_of_all _ (hl k))
    refine ae_of_all _ fun z ↦ EventuallyEq.tendsto ?_
    obtain ⟨k, hk⟩ := exists_nat_ge ‖f z‖
    filter_upwards [eventually_ge_atTop k] with j hj
    exact Set.indicator_of_mem (show z ∈ {w | ‖f w‖ ≤ (j : ℝ)} from
      hk.trans (Nat.cast_le.mpr hj)) f
  apply le_of_tendsto (hc.pow 2)
  refine Eventually.of_forall fun k ↦ ?_
  apply (convex_ula_shift_bounded U L hU hconv hLip hh hstep n hn x y (F k) (hm k)
    (hb k)).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  have hs (z : E) : F k z ^ 2 ≤ f z ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hl k z) 2
  have hi : Integrable (fun z ↦ F k z ^ 2) ν := by
    apply hy.integrable_sq.mono' ((hm k).pow_const 2).aestronglyMeasurable
    exact ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hs z
  exact integral_mono hi hy.integrable_sq hs

private lemma shift_variational {a b v C : ℝ} (hC : 1 < C)
    (h : ∀ s t : ℝ, (s * a + t) ^ 2 ≤ C * (s ^ 2 * v + 2 * s * t * b + t ^ 2)) :
    (a - b) ^ 2 ≤ (C - 1) * (v - b ^ 2) := by
  apply (mul_le_mul_iff_right₀ (show 0 < C * (C - 1) by
    have : 0 < C - 1 := by linarith
    have : 0 < C := by linarith
    positivity)).mp
  linear_combination h (C - 1) (a - C * b)

omit [Fintype ι] in
private lemma shift_affine_sq {μ : Measure E} [IsProbabilityMeasure μ]
    (f : E → ℝ) (h : MemLp f 2 μ) (s t : ℝ) :
    (∫ z, (s * f z + t) ^ 2 ∂μ) =
      s ^ 2 * (∫ z, f z ^ 2 ∂μ) + 2 * s * t * (∫ z, f z ∂μ) + t ^ 2 := by
  have h₁ := h.integrable_sq.const_mul (s ^ 2)
  have h₂ := (h.integrable (by norm_num)).const_mul (2 * s * t)
  have he (z : E) : (s * f z + t) ^ 2 = s ^ 2 * f z ^ 2 + 2 * s * t * f z + t ^ 2 := by ring
  simp_rw [he]
  have hsum : Integrable (fun z ↦ s ^ 2 * f z ^ 2 + 2 * s * t * f z) μ := h₁.add h₂
  rw [integral_add hsum (integrable_const _), integral_add h₁ h₂,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]

/-- The Harnack inequality applied to all affine translates of f controls
the squared discrepancy by the endpoint variance times exp(D)−1. -/
theorem convex_ula_shift_variance (U : E → ℝ) (L : ℝ≥0) (hU : Differentiable ℝ U)
    (hconv : ConvexOn ℝ univ U) (hLip : LipschitzWith L (gradient U))
    {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (n : ℕ) (hn : 0 < n) (x y : E) (f : E → ℝ) (hf : Measurable f)
    (hx : MemLp f 2 ((ulaLawStep U h)^[n] (Measure.dirac x)))
    (hy : MemLp f 2 ((ulaLawStep U h)^[n] (Measure.dirac y))) :
    ((∫ z, f z ∂((ulaLawStep U h)^[n] (Measure.dirac x))) -
      (∫ z, f z ∂((ulaLawStep U h)^[n] (Measure.dirac y)))) ^ 2 ≤
      (Real.exp (‖x - y‖ ^ 2 / (2 * n * h)) - 1) *
        ((∫ z, f z ^ 2 ∂((ulaLawStep U h)^[n] (Measure.dirac y))) -
          (∫ z, f z ∂((ulaLawStep U h)^[n] (Measure.dirac y))) ^ 2) := by
  by_cases he : x = y
  · subst y
    simp
  have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have := ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac x) n
  have := ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac y) n
  apply shift_variational (Real.one_lt_exp_iff.mpr (by positivity))
  intro s t
  have hxs := (hx.integrable (by norm_num)).const_mul s
  have hys : MemLp (fun z ↦ s * f z + t) 2 ((ulaLawStep U h)^[n] (Measure.dirac y)) :=
    (hy.const_mul s).add (memLp_const t)
  have ha := convex_ula_shift_lp U L hU hconv hLip hh hstep n hn x y (fun z ↦ s * f z + t)
    (by fun_prop) (hxs.add (integrable_const t)) hys
  rw [integral_add hxs (integrable_const t), integral_const_mul, integral_const,
    probReal_univ, one_smul, shift_affine_sq f hy s t] at ha
  exact ha

/-- A uniform local bound on the discrepancy of expectations for square-integrable
tests. The coefficient scales as the squared separation divided by elapsed time. -/
theorem convex_ula_shift_mean (U : E → ℝ) (L : ℝ≥0) (hU : Differentiable ℝ U)
    (hconv : ConvexOn ℝ univ U) (hLip : LipschitzWith L (gradient U))
    {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (n : ℕ) (hn : 0 < n) (x y : E) (hxy : ‖x - y‖ ^ 2 ≤ (n : ℝ) * h)
    (f : E → ℝ) (hf : Measurable f)
    (hx : MemLp f 2 ((ulaLawStep U h)^[n] (Measure.dirac x)))
    (hy : MemLp f 2 ((ulaLawStep U h)^[n] (Measure.dirac y))) :
    ((∫ z, f z ∂((ulaLawStep U h)^[n] (Measure.dirac x))) -
      (∫ z, f z ∂((ulaLawStep U h)^[n] (Measure.dirac y)))) ^ 2 ≤
      (4 * ‖x - y‖ ^ 2 / ((n : ℝ) * h)) *
        ∫ z, f z ^ 2 ∂((ulaLawStep U h)^[n] (Measure.dirac y)) := by
  let D := ‖x - y‖ ^ 2 / (2 * n * h)
  have hD : 0 ≤ D := by unfold D; positivity
  have hhalf : D ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hxy])
  have he : Real.exp D - 1 ≤ 4 * ‖x - y‖ ^ 2 / ((n : ℝ) * h) := by
    have he' := Real.exp_bound_div_one_sub_of_interval hD (by linarith)
    have hu : Real.exp D ≤ 1 + 8 * D := by
      apply he'.trans
      apply (div_le_iff₀ (by linarith)).mpr
      nlinarith
    rw [show 4 * ‖x - y‖ ^ 2 / ((n : ℝ) * h) = 8 * D by unfold D; ring]
    linarith
  apply (convex_ula_shift_variance U L hU hconv hLip hh hstep n hn x y f hf hx hy).trans
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _))
    (sub_nonneg.mpr (Real.one_le_exp hD)))
  exact mul_le_mul_of_nonneg_right he (integral_nonneg fun _ ↦ sq_nonneg _)

end ULA.Convex
