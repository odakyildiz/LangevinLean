import UnadjustedLangevin.Convex.DiagRateCount

set_option linter.style.header false

/-! # Every asymptotically optimal step has the same leading scale -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ULA.Convex.Diagonal

variable {d : ℕ} [NeZero d] {α : Fin d → ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The stationary slope and the slowest active rate identify the step
and elapsed time separately for every asymptotically optimal family. -/
theorem optimal_scales (ha : ∀ i, 0 < α i) (c x : E) (h : ℝ → ℝ) (N : ℝ → ℕ)
    (hacc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < h ε ∧ ∀ n ≥ N ε,
      wasserstein2 ((ulaLawStep (potential α c) (h ε))^[n] (Measure.dirac x))
        (gibbsMeasure (potential α c)) ≤ ENNReal.ofReal ε)
    (hcount : Tendsto (fun ε ↦ ε * (N ε : ℝ) / Real.log (1 / ε))
      (𝓝[>] 0) (𝓝 (slope α / rate α c x))) :
    Tendsto (fun ε ↦ h ε / ε) (𝓝[>] 0) (𝓝 (1 / slope α)) ∧
    Tendsto (fun ε ↦ h ε * (N ε : ℝ) / Real.log (1 / ε))
      (𝓝[>] 0) (𝓝 (1 / rate α c x)) := by
  have hb := slope_pos ha
  have hr := rate_pos ha c x
  have hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 0 < h ε ∧ slope α * h ε ≤ ε ∧
      ∀ n ≥ N ε, error α c x (h ε) n ≤ ε := by
    filter_upwards [self_mem_nhdsWithin, hacc] with ε he hu
    exact ⟨he, hu.1, (successful_step ha hu.1 he hu.2).2⟩
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh : Tendsto h (𝓝[>] 0) (𝓝 0) := by
    have hu := hid.div_const (slope α)
    rw [zero_div] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · exact hp.mono (fun _ hl ↦ hl.2.1.le)
    · exact hp.mono (fun _ hl ↦ (le_div_iff₀' hb).mpr hl.2.2.1)
  have hs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, α j * h ε < 1 := by
    apply eventually_all.mpr
    intro j
    have hu := hh.const_mul (α j)
    rw [mul_zero] at hu
    exact hu.eventually_lt_const zero_lt_one
  obtain ⟨i, hi⟩ := slowest α c x
  let C := Real.log (multiplier (α i) (x i - c i))
  have ht : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have ht₀ := ht.eventually (eventually_gt_atTop 0)
  have h₁ := ((tendsto_const_nhds (x := (1 : ℝ))).sub (ht.const_div_atTop C)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (hh.const_mul (α i)))
  have hlo := h₁.div_const (rate α c x)
  rw [mul_zero, sub_zero, one_mul] at hlo
  have hhi := hcount.div_const (slope α)
  rw [show slope α / rate α c x / slope α = 1 / rate α c x by field_simp] at hhi
  have htime : Tendsto (fun ε ↦ h ε * (N ε : ℝ) / Real.log (1 / ε))
      (𝓝[>] 0) (𝓝 (1 / rate α c x)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hp, hs, ht₀] with ε he hsmall hlog
      have hT : 0 < Real.log (1 / ε) := hlog
      have hl := time_lower ha he.2.1 (fun j ↦ (hsmall j).le) he.1 he.2.2.2 i (hsmall i)
      rw [← hi] at hl
      change (1 - C / Real.log (1 / ε)) * (1 - α i * h ε) / rate α c x ≤ _
      field_simp
      unfold C
      linarith only [hl]
    · filter_upwards [hp, ht₀] with ε he hlog
      have hT : 0 < Real.log (1 / ε) := hlog
      change _ ≤ ε * (N ε : ℝ) / Real.log (1 / ε) / slope α
      field_simp
      linarith only [mul_le_mul_of_nonneg_right he.2.2.1 (Nat.cast_nonneg (α := ℝ) (N ε))]
  refine ⟨?_, htime⟩
  have hlim := htime.div hcount (div_pos hb hr).ne'
  rw [show 1 / rate α c x / (slope α / rate α c x) = 1 / slope α by field_simp] at hlim
  apply hlim.congr'
  filter_upwards [hcount.eventually_ne (div_pos hb hr).ne', ht₀] with ε hne hlog
  have hT : 0 < Real.log (1 / ε) := hlog
  have hN : (N ε : ℝ) ≠ 0 := by
    intro hz
    apply hne
    rw [hz, mul_zero, zero_div]
  have he : ε ≠ 0 := by
    intro hz
    apply hne
    rw [hz, zero_mul, zero_div]
  rw [Pi.div_apply]
  field_simp

/-- In particular, any choice of steps attaining the minimum has these limits. -/
theorem minimizing_scales (ha : ∀ i, 0 < α i) (c x : E) (h : ℝ → ℝ)
    (hacc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < h ε ∧
      ∀ n ≥ coldUlaOptimalCount (potential α c) x ε,
        wasserstein2 ((ulaLawStep (potential α c) (h ε))^[n] (Measure.dirac x))
          (gibbsMeasure (potential α c)) ≤ ENNReal.ofReal ε) :
    Tendsto (fun ε ↦ h ε / ε) (𝓝[>] 0) (𝓝 (1 / slope α)) ∧
    Tendsto (fun ε ↦ h ε * (coldUlaOptimalCount (potential α c) x ε : ℝ) /
      Real.log (1 / ε)) (𝓝[>] 0) (𝓝 (1 / rate α c x)) :=
  optimal_scales ha c x h _ hacc (count_limit ha c x)

end ULA.Convex.Diagonal
