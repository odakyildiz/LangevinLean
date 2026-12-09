import UnadjustedLangevin.Convex.UniformBound

set_option linter.style.header false

/-!
# First-order stationary bias from geometrically propagated block defects

A weighted synchronous estimate propagates one stationary block error through
subsequent ULA blocks. Given those geometric increment bounds, this file sums
them in extended quadratic Wasserstein distance and passes to the block limit.
-/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace ULA.Convex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- Consecutive ULA block defects sum to the distance from the target. -/
theorem convex_ula_geometric_block_prefix_le (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) {h D rate : ℝ}
    (hh : 0 ≤ h) (hD : 0 ≤ D) (hRate : 0 ≤ rate)
    (π : Measure H) [IsProbabilityMeasure π] (m n : ℕ)
    (hGap : ∀ j : ℕ, wasserstein2 ((ulaLawStep U h)^[m * (j + 1)] π)
      ((ulaLawStep U h)^[m * j] π) ≤ ENNReal.ofReal (D * h * rate ^ j)) :
    wasserstein2 ((ulaLawStep U h)^[m * n] π) π ≤
      ENNReal.ofReal (D * h * ∑ j ∈ Finset.range n, rate ^ j) := by
  have hNonneg (k : ℕ) : 0 ≤ ∑ j ∈ Finset.range k, rate ^ j :=
    Finset.sum_nonneg (fun j _ ↦ pow_nonneg hRate j)
  induction n with
  | zero =>
    have hSelf := wasserstein2_le_random_cost π (fun x : H ↦ x) (fun x : H ↦ x)
      measurable_id measurable_id
    simpa using hSelf
  | succ n ih =>
    have := ulaLawStep_iterate_isProbability U L hLip h π (m * (n + 1))
    have := ulaLawStep_iterate_isProbability U L hLip h π (m * n)
    calc
      _ ≤ wasserstein2 ((ulaLawStep U h)^[m * (n + 1)] π)
          ((ulaLawStep U h)^[m * n] π) + wasserstein2 ((ulaLawStep U h)^[m * n] π) π :=
        WassersteinMixing.wasserstein2_triangle _ _ _
      _ ≤ ENNReal.ofReal (D * h * rate ^ n) +
          ENNReal.ofReal (D * h * ∑ j ∈ Finset.range n, rate ^ j) :=
        add_le_add (hGap n) ih
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (mul_nonneg hD hh) (hNonneg n)),
          Finset.sum_range_succ]
        congr 1
        ring

/-- The geometric sum of the propagated ULA defects bounds the stationary
bias. The limit hypothesis is in extended `W₂`, so it retains finiteness. -/
theorem convex_ula_first_order_stationary_bias (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) {h D rate : ℝ}
    (hh : 0 ≤ h) (hD : 0 ≤ D) (hRate : 0 ≤ rate) (hRateOne : rate < 1)
    (π πh : Measure H) [IsProbabilityMeasure π] [IsProbabilityMeasure πh] (m : ℕ)
    (hGap : ∀ j : ℕ, wasserstein2 ((ulaLawStep U h)^[m * (j + 1)] π)
      ((ulaLawStep U h)^[m * j] π) ≤ ENNReal.ofReal (D * h * rate ^ j))
    (hLimit : Tendsto (fun j : ℕ ↦ wasserstein2 ((ulaLawStep U h)^[m * j] π) πh)
      atTop (𝓝 0)) :
    wasserstein2 πh π ≤ ENNReal.ofReal (D * h / (1 - rate)) := by
  have hPositive : 0 < 1 - rate := sub_pos.mpr hRateOne
  have hSum (n : ℕ) : (∑ j ∈ Finset.range n, rate ^ j) ≤ 1 / (1 - rate) := by
    apply (le_div_iff₀ hPositive).2
    rw [geom_sum_mul_neg]
    linarith [pow_nonneg hRate n]
  have hPrefix (n : ℕ) : wasserstein2 ((ulaLawStep U h)^[m * n] π) π ≤
      ENNReal.ofReal (D * h / (1 - rate)) := by
    apply (convex_ula_geometric_block_prefix_le U L hLip hh hD hRate π m n hGap).trans
    apply ENNReal.ofReal_le_ofReal
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (hSum n) (mul_nonneg hD hh)
  have hTendsto : Tendsto (fun j : ℕ ↦ wasserstein2 ((ulaLawStep U h)^[m * j] π) πh +
      ENNReal.ofReal (D * h / (1 - rate))) atTop (𝓝 (ENNReal.ofReal (D * h / (1 - rate)))) := by
    simpa only [zero_add] using hLimit.add tendsto_const_nhds
  apply ge_of_tendsto hTendsto
  refine Eventually.of_forall fun n ↦ ?_
  have := ulaLawStep_iterate_isProbability U L hLip h π (m * n)
  calc
    _ ≤ wasserstein2 πh ((ulaLawStep U h)^[m * n] π) +
        wasserstein2 ((ulaLawStep U h)^[m * n] π) π :=
      WassersteinMixing.wasserstein2_triangle _ _ _
    _ ≤ _ := add_le_add (WassersteinMixing.wasserstein2_symm _ _).le (hPrefix n)

/-- Real-valued form of the linear stationary bias bound. -/
theorem convex_ula_first_order_stationary_bias_real (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) {h D rate : ℝ}
    (hh : 0 ≤ h) (hD : 0 ≤ D) (hRate : 0 ≤ rate) (hRateOne : rate < 1)
    (π πh : Measure H) [IsProbabilityMeasure π] [IsProbabilityMeasure πh] (m : ℕ)
    (hGap : ∀ j : ℕ, wasserstein2 ((ulaLawStep U h)^[m * (j + 1)] π)
      ((ulaLawStep U h)^[m * j] π) ≤ ENNReal.ofReal (D * h * rate ^ j))
    (hLimit : Tendsto (fun j : ℕ ↦ wasserstein2 ((ulaLawStep U h)^[m * j] π) πh)
      atTop (𝓝 0)) :
    wasserstein2Real πh π ≤ D * h / (1 - rate) := by
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (mul_nonneg hD hh) (sub_nonneg.mpr hRateOne.le))
    (convex_ula_first_order_stationary_bias U L hLip hh hD hRate hRateOne π πh m hGap hLimit)

/-- Uniform last-iterate error on the canonical block grid. Convex ULA
nonexpansivity handles the remaining steps after the last full block. -/
theorem convex_ula_first_order_uniform_wasserstein2Real_le (U : H → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h D rate A r : ℝ}
    (hh : 0 < h) (hOne : h ≤ 1) (hStep : (L : ℝ) * h ≤ 2)
    (hD : 0 ≤ D) (hRate : 0 ≤ rate) (hRateOne : rate < 1) (hA : 0 ≤ A) (hr : 0 < r)
    (μ π πh : Measure H) [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    [IsProbabilityMeasure πh] (hInvariant : ulaLawStep U h πh = πh) (n : ℕ)
    (hGap : ∀ j : ℕ, wasserstein2 ((ulaLawStep U h)^[convexUlaBlockLength h * (j + 1)] π)
      ((ulaLawStep U h)^[convexUlaBlockLength h * j] π) ≤ ENNReal.ofReal (D * h * rate ^ j))
    (hLimit : Tendsto (fun j : ℕ ↦
      wasserstein2 ((ulaLawStep U h)^[convexUlaBlockLength h * j] π) πh) atTop (𝓝 0))
    (hMixStart : ∀ j : ℕ, wasserstein2 ((ulaLawStep U h)^[convexUlaBlockLength h * j] μ) πh ≤
      ENNReal.ofReal (A * Real.exp (-(r * j)))) :
    wasserstein2Real ((ulaLawStep U h)^[n] μ) π ≤
      (A * Real.exp r) * Real.exp (-(r / 2) * n * h) + D * h / (1 - rate) := by
  obtain ⟨hm, _, hTime⟩ := convex_ula_block_length_bounds hh hOne
  have hTransient := convex_ula_geometric_of_block_mixing U L hconv hU hLip hh hStep
    hA hr μ πh hInvariant (convexUlaBlockLength h) n hm hTime hMixStart
  have hBias := convex_ula_first_order_stationary_bias U L hLip hh.le hD hRate hRateOne
    π πh (convexUlaBlockLength h) hGap hLimit
  have := ulaLawStep_iterate_isProbability U L hLip h μ n
  have hBiasNonneg := div_nonneg (mul_nonneg hD hh.le) (sub_nonneg.mpr hRateOne.le)
  apply ENNReal.toReal_le_of_le_ofReal (add_nonneg (by positivity) hBiasNonneg)
  rw [ENNReal.ofReal_add (by positivity) hBiasNonneg]
  exact (WassersteinMixing.wasserstein2_triangle _ πh _).trans (add_le_add hTransient hBias)

end ULA.Convex
