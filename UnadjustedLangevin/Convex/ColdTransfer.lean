import UnadjustedLangevin.Convex.RootMixing

set_option linter.style.header false

/-! # Transfer a uniform bound on fixed-step ULA to the Gibbs laws

For each positive tolerance, a common step and iteration count suffice
to bring both chains within that tolerance of their respective Gibbs laws.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace ULA.Convex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Transfer an error bound when the two endpoints move by at most δ. -/
theorem cold_transport_bound {μ μ' π π' : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hμ : wasserstein2 μ μ' ≤ ENNReal.ofReal δ)
    (hπ : wasserstein2 π π' ≤ ENNReal.ofReal δ)
    (hb : wasserstein2 μ' π' ≤ ENNReal.ofReal ε) :
    wasserstein2 μ π ≤ ENNReal.ofReal (ε + 2 * δ) := by
  have hπ' : wasserstein2 π' π ≤ ENNReal.ofReal δ :=
    (WassersteinMixing.wasserstein2_symm _ _).le.trans hπ
  refine (WassersteinMixing.wasserstein2_triangle μ μ' π).trans
    ((add_le_add hμ ((WassersteinMixing.wasserstein2_triangle μ' π' π).trans
      (add_le_add hb hπ'))).trans_eq ?_)
  rw [← ENNReal.ofReal_add hε hδ, ← ENNReal.ofReal_add hδ (add_nonneg hε hδ)]
  congr 1
  ring

/-- A bound on the distance between the two ULA laws at every iterate
persists between their Gibbs targets, with no change in the coefficient. -/
theorem cold_gibbs_comparison {U V : E → ℝ} {x : E} {A B r H A' B' r' H' δ : ℝ}
    [IsProbabilityMeasure (gibbsMeasure U)] [IsProbabilityMeasure (gibbsMeasure V)]
    {L L' : ℝ≥0} (hLip : LipschitzWith L (gradient U)) (hLip' : LipschitzWith L' (gradient V))
    (c₁ : RootControl U x A B r H) (c₂ : RootControl V x A' B' r' H')
    (hδ : 0 ≤ δ) (hcomp : ∀ h : ℝ, 0 < h → h ≤ H → ∀ n : ℕ,
      wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x))
        ((ulaLawStep V h)^[n] (Measure.dirac x)) ≤ ENNReal.ofReal δ) :
    wasserstein2 (gibbsMeasure U) (gibbsMeasure V) ≤ ENNReal.ofReal δ := by
  have ht : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (δ + 2 * ε)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal δ)) := by
    have hc : Continuous (fun ε : ℝ ↦ ENNReal.ofReal (δ + 2 * ε)) :=
      ENNReal.continuous_ofReal.comp (show Continuous (fun ε : ℝ ↦ δ + 2 * ε) by fun_prop)
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  obtain ⟨_, hB, _, hH, _⟩ := id c₁
  obtain ⟨_, hB', _, hH', _⟩ := id c₂
  let h := min (min H H') (min (ε / (2 * B)) (ε / (2 * B')))
  have hh : 0 < h := by unfold h; positivity
  have hh₁ : h ≤ H := (min_le_left _ _).trans (min_le_left _ _)
  have hh₂ : h ≤ H' := (min_le_left _ _).trans (min_le_right _ _)
  have h₁ : B * h < ε := by
    have he : h ≤ ε / (2 * B) := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [(le_div_iff₀ (by positivity)).mp he, hε]
  have h₂ : B' * h < ε := by
    have he : h ≤ ε / (2 * B') := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [(le_div_iff₀ (by positivity)).mp he, hε]
  let n := max (rootCount A B r ε h) (rootCount A' B' r' ε h)
  have hp := ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac x) n
  have hp' := ulaLawStep_iterate_isProbability V L' hLip' h (Measure.dirac x) n
  have hx := c₁.iteration hh hh₁ h₁ n (le_max_left _ _)
  have hy := c₂.iteration hh hh₂ h₂ n (le_max_right _ _)
  rw [WassersteinMixing.wasserstein2_symm] at hx hy
  exact cold_transport_bound hδ hε.le hx hy (hcomp h hh hh₁ n)

end ULA.Convex
