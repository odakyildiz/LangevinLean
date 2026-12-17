import UnadjustedLangevin.Convex.FiniteGrid
import UnadjustedLangevin.Convex.StepStability
import UnadjustedLangevin.Convex.FiniteEquivalent

set_option linter.style.header false

/-! # Bracketing the unrestricted optimum by finite tests in the original metric -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ULA.Convex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Rounding an optimal step produces a passing test at the optimal index. -/
theorem A1.ula_grid_complete {U : E → ℝ} (hu : A1 U) (x : E) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), coldUlaOptimalCount U x ε ∈ gridCounts U x ε := by
  obtain ⟨C, H, hC, hH, hw⟩ := hu.ula_step_stability_lip x
  obtain ⟨c, D, e, hc, _, he, hstep⟩ := hu.ula_step_window x 1 zero_lt_one
  obtain ⟨_, hleast, _, B, u, _, _, hu₀, _, hb⟩ := hu.ula_bounds x
  obtain ⟨_, hd, ⟨L, _, hl⟩, hz⟩ := hu
  have := isProbabilityMeasure_gibbs_of_finite_partition U hd.continuous hz
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hid.eventually_le_const he, hid.eventually_le_const hu₀,
    grid_round (D := D) hc, grid_round_error hc hC, grid_small hH, grid_long B]
      with ε hε he' hu' hgr hg hs hlong
  have he₀ : 0 < ε := hε
  let N := coldUlaOptimalCount U x ε
  obtain ⟨h, hh, hacc⟩ := (hleast ε he₀).1
  obtain ⟨hc₀, hd₀⟩ := hstep ε he₀ he' h hh N hacc (by simp [N])
  obtain ⟨j, hj, hj₀, hdiff⟩ := hgr h hc₀ hd₀
  obtain ⟨hp, hm⟩ := hs j hj
  have hn : N ≤ gridLast ε := Nat.cast_le.mp ((hb ε he₀ hu').2.trans hlong)
  refine ⟨hn, j, hj, iSup₂_le fun n hi ↦ ?_⟩
  obtain ⟨hn₀, hn₁⟩ := Finset.mem_Icc.mp hi
  rw [max_eq_right hn] at hn₁
  have ht := hw h _ hh (hj₀.trans hm) hp hm n
  have := ulaLawStep_iterate_isProbability U L hl h (Measure.dirac x) n
  have := ulaLawStep_iterate_isProbability U L hl (j * ε ^ 4) (Measure.dirac x) n
  rw [ENNReal.ofReal_add he₀.le (by positivity), add_comm]
  refine (WassersteinMixing.wasserstein2_triangle _ ((ulaLawStep U h)^[n] (Measure.dirac x))
    _).trans (add_le_add ?_ (hacc n hn₀))
  rw [WassersteinMixing.wasserstein2_symm]
  exact ht.trans (ENNReal.ofReal_le_ofReal (hg _ _ hc₀ hdiff n hn₁))

private theorem grid_shift :
    Tendsto (fun ε : ℝ ↦ ε - ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using hid.sub (hid.pow 2), ?_⟩
  filter_upwards [self_mem_nhdsWithin, hid.eventually_lt_const zero_lt_one] with ε hε he
  have hp : 0 < ε := hε
  exact show 0 < ε - ε ^ 2 by nlinarith [mul_pos hp (sub_pos.mpr he)]

/-- The reduced tolerance gives an actual grid step that attains the desired
accuracy at every subsequent iterate of the unmodified chain. -/
theorem A1.ula_grid_step {U : E → ℝ} (hu : A1 U) (x : E) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsLeast (gridCounts U x ε) (gridCount U x ε) ∧
      gridCount U x ε ≤ coldUlaOptimalCount U x ε ∧
      ∃ j ∈ gridSteps (ε - ε ^ 2), 0 < (j : ℝ) * (ε - ε ^ 2) ^ 4 ∧
        ∀ n ≥ gridCount U x (ε - ε ^ 2),
          wasserstein2 ((ulaLawStep U (j * (ε - ε ^ 2) ^ 4))^[n] (Measure.dirac x))
            (gibbsMeasure U) ≤ ENNReal.ofReal ε := by
  have hc := hu.ula_grid_complete x
  have hm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsLeast (gridCounts U x ε) (gridCount U x ε) := by
    filter_upwards [hc] with ε he
    exact ⟨Nat.sInf_mem ⟨_, he⟩, fun _ hn ↦ Nat.sInf_le hn⟩
  filter_upwards [self_mem_nhdsWithin, hc, hm, grid_shift.eventually hm,
    grid_shift.eventually (hu.ula_grid_sound x), grid_shift.eventually (grid_small zero_lt_one),
    grid_shift.eventually self_mem_nhdsWithin] with ε hε ht hl hl' hw hs hp
  have he : 0 < ε := hε
  obtain ⟨_, j, hj, hg⟩ := hl'.1
  refine ⟨hl, hl.2 ht, j, hj, (hs j hj).1, fun n hn ↦ ?_⟩
  have hle : ε - ε ^ 2 + (ε - ε ^ 2) ^ 2 ≤ ε := by
    have hpos : 0 < ε - ε ^ 2 := hp
    linarith only [pow_le_pow_left₀ hpos.le (sub_le_self ε (sq_nonneg ε)) 2]
  refine le_trans ?_ ((hw _ j hj hg).trans (ENNReal.ofReal_le_ofReal hle))
  exact le_iSup₂_of_le n hn le_rfl

/-- A finite set of fixed steps and a finite interval of iterates bracket the
minimum over all positive steps and the infinite time horizon under A1 alone. -/
theorem A1.ula_grid_bounds {U : E → ℝ} (hu : A1 U) (x : E) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      gridCount U x ε ≤ coldUlaOptimalCount U x ε ∧
      coldUlaOptimalCount U x ε ≤ gridCount U x (ε - ε ^ 2) := by
  filter_upwards [self_mem_nhdsWithin, hu.ula_grid_step x] with ε hε ht
  obtain ⟨j, _, hj, hg⟩ := ht.2.2
  exact ⟨ht.2.1, ((hu.ula_bounds x).2.1 ε hε).2 ⟨_, hj, hg⟩⟩

/-- Existence and value of the leading coefficient are exactly the same
for the finite tests and for the original ULA complexity. -/
theorem A1.ula_grid_limit_iff {U : E → ℝ} (hu : A1 U) (x : E) (a : ℝ) :
    HasColdCoefficient U x a ↔
    Tendsto (fun ε ↦ ε * (gridCount U x ε : ℝ) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 a) := by
  have hg := hu.ula_grid_bounds x
  exact cold_limit_iff_of_counts (P := gridCount U x) (N := coldUlaOptimalCount U x)
    (hg.mono fun _ he ↦ he.1) (hg.mono fun _ he ↦ he.2)

/-- Both sharp asymptotic constants agree, even if the normalized count
fails to converge. No assertion of convergence is used. -/
theorem A1.ula_grid_extrema {U : E → ℝ} (hu : A1 U) (x : E) :
    let f := fun ε ↦ ε * (coldUlaOptimalCount U x ε : ℝ) / Real.log (1 / ε)
    let g := fun ε ↦ ε * (gridCount U x ε : ℝ) / Real.log (1 / ε)
    liminf f (𝓝[>] 0) = liminf g (𝓝[>] 0) ∧ limsup f (𝓝[>] 0) = limsup g (𝓝[>] 0) := by
  have hg := hu.ula_grid_bounds x
  refine cold_extrema_of_counts (P := gridCount U x) (N := coldUlaOptimalCount U x)
    (hg.mono fun _ he ↦ he.1) (hg.mono fun _ he ↦ he.2) ?_
  obtain ⟨_, B, e, _, hb, he, _, hu'⟩ := (hu.ula_bounds x).2.2
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  refine ⟨2 * B, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hid.eventually_le_const he,
    ht.eventually (eventually_ge_atTop 1)] with ε hε he₀ hl
  have hp : 0 < ε := hε
  rw [div_le_iff₀ (zero_lt_one.trans_le hl)]
  linarith only [(le_div_iff₀ hp).mp (hu' ε hp he₀).2, mul_le_mul_of_nonneg_left hl hb.le]

end ULA.Convex
