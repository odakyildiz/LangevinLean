import UnadjustedLangevin.Convex.DiagRateData

set_option linter.style.header false

/-! # The first variation of the diagonal standard deviations -/

noncomputable section

open Filter
open scoped Topology

namespace ULA.Convex.Diagonal

variable {d : ℕ} {α : Fin d → ℝ}

private lemma coordinate_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun h : ℝ ↦ ((Real.sqrt (1 - a * h / 2))⁻¹ - 1) * (Real.sqrt a)⁻¹ / h)
      (𝓝[>] 0) (𝓝 (Real.sqrt a / 4)) := by
  let s (h : ℝ) := Real.sqrt (1 - a * h / 2)
  let f (h : ℝ) := a * (Real.sqrt a)⁻¹ / (2 * s h * (1 + s h))
  have hs : s 0 = 1 := by simp [s]
  have hA := Real.sqrt_pos.mpr ha
  have hf : ContinuousAt f 0 := by
    unfold f
    have hc : ContinuousAt s 0 := by unfold s; fun_prop
    exact continuousAt_const.div (by fun_prop) (by rw [hs]; norm_num)
  have hf₀ : f 0 = Real.sqrt a / 4 := by
    unfold f
    rw [hs]
    field_simp
    linarith only [Real.sq_sqrt ha.le]
  rw [← hf₀]
  apply (hf.tendsto.mono_left nhdsWithin_le_nhds).congr'
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hid.eventually_lt_const
    (show 0 < 2 / a by positivity)] with h hh hu
  have hh' : 0 < h := hh
  have ht : 0 < 1 - a * h / 2 := by linarith only [(lt_div_iff₀ ha).mp hu]
  have hp : 0 < s h := Real.sqrt_pos.mpr ht
  have ht' : (s h) ^ 2 = 1 - a * h / 2 := Real.sq_sqrt ht.le
  change f h = ((s h)⁻¹ - 1) * (Real.sqrt a)⁻¹ / h
  unfold f
  field_simp
  linarith only [ht']

/-- The diagonal bias is asymptotic to h times a quarter of the square
root of the trace of the precision matrix. -/
theorem bias_limit (ha : ∀ i, 0 < α i) :
    Tendsto (fun h : ℝ ↦ bias α h / h) (𝓝[>] 0) (𝓝 (slope α)) := by
  have hu := tendsto_finsetSum Finset.univ
    (fun i _ ↦ (coordinate_limit (ha i)).pow 2)
  have hs : Real.sqrt (∑ i, (Real.sqrt (α i) / 4) ^ 2) = slope α := by
    simp_rw [div_pow, Real.sq_sqrt (ha _).le, ← Finset.sum_div]
    rw [Real.sqrt_div (Finset.sum_nonneg fun i _ ↦ (ha i).le), Real.sqrt_sq (by norm_num)]
    rfl
  rw [← hs]
  apply hu.sqrt.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  unfold bias
  simp_rw [div_pow, ← Finset.sum_div]
  rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_sq hp.le]

end ULA.Convex.Diagonal
