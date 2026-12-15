import UnadjustedLangevin.Convex.AsymptoticCount
import UnadjustedLangevin.Convex.ResponseLimit

set_option linter.style.header false

/-! # Sharp cold-start coefficients using only finite ULA iterates -/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace ULA.Convex

private lemma clock_diverges {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    Tendsto (fun h ↦ (coldClock r a h : ℝ) * h) (𝓝[>] 0) atTop := by
  have ht : Tendsto (fun h : ℝ ↦ Real.log (1 / h)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  apply tendsto_atTop_mono' _ _ (ht.const_mul_atTop (div_pos ha hr))
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  have hceil := (div_le_iff₀ (mul_pos hr hp)).mp
    (Nat.le_ceil (a * Real.log (1 / h) / (r * h)))
  unfold coldClock
  rw [div_mul_eq_mul_div, div_le_iff₀ hr]
  linarith only [hceil]

private lemma crossing_change {A B : ℝ → ℕ → ℝ} {r : ℝ}
    (h : ColdCrossing A r)
    (he : ∀ a : ℝ, 0 < a → Tendsto (fun t ↦
      B t (coldClock r a t) / t - A t (coldClock r a t) / t) (𝓝[>] 0) (𝓝 0)) :
    ColdCrossing B r := by
  intro ζ hz hz₁
  obtain ⟨hl, hu⟩ := h ζ hz hz₁
  constructor
  · simpa only [add_sub_cancel] using hl.atTop_add (he _ (sub_pos.mpr hz₁))
  · simpa only [add_sub_cancel, add_zero] using hu.add (he _ (add_pos zero_lt_one hz))

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The two-time test gives the same answer against the invariant law
or against the target evolved for exactly as many ULA steps. -/
theorem A1.ula_crossing_iff {U : E → ℝ} (hu : A1 U) (x : E)
    (ν : ℝ → ProbabilityMeasure E)
    (hinv : ∀ᶠ h in 𝓝[>] (0 : ℝ), ulaLawStep U h (ν h) = ν h) {r : ℝ} (hr : 0 < r) :
    ColdCrossing (coldSeparation U x) r ↔
    ColdCrossing (fun h n ↦ wasserstein2Real
      ((ulaLawStep U h)^[n] (Measure.dirac x)) (ν h)) r := by
  have hclose (a : ℝ) (ha : 0 < a) : Tendsto (fun h ↦
      coldSeparation U x h (coldClock r a h) / h - wasserstein2Real
        ((ulaLawStep U h)^[coldClock r a h] (Measure.dirac x)) (ν h) / h) (𝓝[>] 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hd
    obtain ⟨T, _, htr⟩ := hu.ula_finite_response x ν hinv (δ / 2) (half_pos hd)
    filter_upwards [self_mem_nhdsWithin, htr,
      (clock_diverges hr ha).eventually (eventually_ge_atTop T)] with h hh he ht
    have hp : 0 < h := hh
    rw [Real.dist_eq, sub_zero, ← sub_div, abs_div, abs_of_pos hp]
    exact ((div_le_iff₀ hp).mpr (he.2 _ ht)).trans_lt (half_lt_self hd)
  constructor
  · intro h
    apply crossing_change h
    intro a ha
    simpa only [neg_sub, neg_zero] using (hclose a ha).neg
  · exact fun h ↦ crossing_change h hclose

/-- Exact optimal cost from the long-block response and the two-time
separation test. Both hypotheses involve finite applications of ULA. -/
theorem A1.ula_count_crossing_finite {U : E → ℝ} (hu : A1 U) (x : E)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hbias : ResponseLimit U b) (hmix : ColdCrossing (coldSeparation U x) r) :
    HasColdCoefficient U x (b / r) := by
  obtain ⟨ν, _, _, _, _, hev⟩ := hu.ula_bias_family
  have hinv := hev.mono (fun _ h ↦ h.1)
  exact hu.ula_count_crossing x ν hb hr hinv ((hu.ula_bias_limit_iff ν hinv b).mpr hbias)
    ((hu.ula_crossing_iff x ν hinv hr).mp hmix)

end ULA.Convex
