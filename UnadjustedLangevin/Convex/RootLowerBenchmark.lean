import UnadjustedLangevin.Convex.RootLowerNumeric
import UnadjustedLangevin.Convex.RootBenchmark
import UnadjustedLangevin.Convex.ColdMeanBound
import UnadjustedLangevin.Convex.ColdScoreCap

set_option linter.style.header false

/-! # Applying the A1 lower bounds to the shifted unit Gaussian

Only the A1 estimates, the target scale and the residual coefficient enter
these counts. No distributional formula for the iterates is used.
-/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

local notation "E" => EuclideanSpace ℝ (Fin 1)

private lemma unit_flat_grad (c z : E) : gradient (displacedFlatPotential 1 c) z = z - c := by
  obtain ⟨_, _, _, _, _, hg⟩ := displaced_flat_data (α := 1) ⟨zero_lt_one, le_rfl⟩ c
  exact (hg z).trans (one_smul ℝ _)

private lemma unit_flat_residual (c z : E) :
    ‖gradient (displacedFlatPotential 1 c) z - ((1 : ℝ≥0) : ℝ) • (z - c)‖ ≤ 0 * ‖z - c‖ := by
  simp [unit_flat_grad]

/-- The virial identity and the distribution-free spread bound determine
both the RMS distance and the mean displacement under the target. -/
theorem unit_flat_scale (c : E) :
    let π := gibbsMeasure (displacedFlatPotential 1 c)
    Real.sqrt (∫ z, ‖z - c‖ ^ 2 ∂π) = 1 ∧ ‖∫ z, z - c ∂π‖ = 0 := by
  intro π
  obtain ⟨hc, hd, hl, hz, _⟩ := unit_flat_inputs c
  have : IsProbabilityMeasure π := isProbabilityMeasure_gibbs_of_finite_partition _ hd.continuous hz
  have hv := convex_gibbs_integral_radial_score _ 1 hc hd hl hz c (by simp [unit_flat_grad])
  simp only [unit_flat_grad, real_inner_self_eq_norm_sq, finrank_euclideanSpace_fin,
    Nat.cast_one] at hv
  change (∫ z, ‖z - c‖ ^ 2 ∂π) = 1 at hv
  refine ⟨by rw [hv, Real.sqrt_one], ?_⟩
  let X (z : E) := z - c
  let m := ∫ z, X z ∂π
  have hm : MemLp X 2 π := (memLp_two_iff_integrable_sq_norm (by unfold X; fun_prop)).mpr
    (convex_gibbs_integrable_norm_pow _ hd.continuous hc hz c 2)
  have hi := hm.integrable (by norm_num)
  have hj : Integrable (fun z ↦ 2 * ⟪m, X z⟫) π := (hi.const_inner m).const_mul 2
  have hk : Integrable (fun z ↦ ‖m‖ ^ 2 - 2 * ⟪m, X z⟫) π := (integrable_const _).sub hj
  have hs := convex_gibbs_spread _ 1 (by norm_num) hc hd hl hz (c + m)
  simp only [finrank_euclideanSpace_fin, Nat.cast_one, NNReal.coe_one, div_one] at hs
  have he : ∀ z, ‖z - (c + m)‖ ^ 2 = ‖m‖ ^ 2 - 2 * ⟪m, X z⟫ + ‖X z‖ ^ 2 := by
    intro z
    rw [← norm_sub_sq_real, norm_sub_rev m (X z), sub_add_eq_sub_sub]
  simp_rw [he] at hs
  rw [integral_add hk hm.norm.integrable_sq, integral_sub (integrable_const _) hj,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_inner hi] at hs
  change 1 ≤ ‖m‖ ^ 2 - 2 * ⟪m, m⟫ + (∫ z, ‖z - c‖ ^ 2 ∂π) at hs
  rw [real_inner_self_eq_norm_sq, hv] at hs
  change ‖m‖ = 0
  nlinarith only [hs, sq_nonneg ‖m‖]

private lemma unit_flat_success (c x : E) {ε : ℝ} (hε : 0 < ε) :
    let U := displacedFlatPotential 1 c
    let N := coldUlaOptimalCount U x ε
    ∃ h : ℝ, 0 < h ∧ ∀ n ≥ N,
      wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        ENNReal.ofReal ε := by
  obtain ⟨hc, hd, hl, hz, _⟩ := unit_flat_inputs c
  exact (coldUlaOptimalCount_isLeast 1 _ 1 (by norm_num) hc hd hl hz x hε).1

/-- Uniform lower coefficient on the entire interval ending at 0.01. -/
theorem unit_flat_lower (c x : E) (hx : ‖x - c‖ = 1) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 0.01 →
      0.201262406 * (1 + Real.log (1 / ε)) / ε ≤
        (coldUlaOptimalCount (displacedFlatPotential 1 c) x ε : ℝ) := by
  intro ε hε he
  obtain ⟨hc, hd, hl, hz, hm⟩ := unit_flat_inputs c
  obtain ⟨h, hh, hacc⟩ := unit_flat_success c x hε
  obtain ⟨hR, hm'⟩ := unit_flat_scale c
  have hb := convex_ula_cold_mean_bound _ 1 (by norm_num) hc hd hl hz c hm x 0
    le_rfl (unit_flat_residual c)
  simp only [finrank_euclideanSpace_fin, Nat.cast_one, NNReal.coe_one, hR, hm', hx] at hb
  have hr := hb 0.01 0 (by norm_num) (by norm_num [coldWindow, coldStepSlope])
    (by norm_num [coldStepSlope]) (by norm_num) le_rfl ε hε he (by simp) h hh _ hacc
  rw [show coldStepSlope 1 1 1 = 4 by norm_num [coldStepSlope]] at hr
  have hg : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr (by linarith))
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right root_mean_slope
      (by positivity : 0 ≤ 1 + Real.log (1 / ε))) hε.le).trans hr

private lemma unit_flat_window (c x : E) {h : ℝ} (hh : 0 < h) (N : ℕ)
    (hacc : ∀ n ≥ N, wasserstein2
      ((ulaLawStep (displacedFlatPotential 1 c) h)^[n] (Measure.dirac x))
      (gibbsMeasure (displacedFlatPotential 1 c)) ≤ ENNReal.ofReal 0.01) :
    h ≤ 4 * 0.01 ∧ 0.49005 ≤ (N : ℝ) * h := by
  obtain ⟨hc, hd, hl, hz, hm⟩ := unit_flat_inputs c
  have hw := (convex_ula_cold_window _ 1 (by norm_num) hc hd hl hz c hm x).2.2.2.2
  simp only [finrank_euclideanSpace_fin, Nat.cast_one, NNReal.coe_one,
    (unit_flat_scale c).1] at hw
  obtain ⟨hb, _, htime⟩ := hw 0.01 (by norm_num) (by norm_num [coldWindow, coldStepSlope])
    h hh N hacc
  exact ⟨by norm_num [coldStepSlope] at hb ⊢; exact hb,
    by norm_num [coldFloor] at htime ⊢; exact htime⟩

/-- The step ceiling and the spread estimate alone force at least 13 steps. -/
theorem unit_flat_floor_count (c x : E) :
    13 ≤ coldUlaOptimalCount (displacedFlatPotential 1 c) x 0.01 := by
  let N := coldUlaOptimalCount (displacedFlatPotential 1 c) x 0.01
  obtain ⟨h, hh, hacc⟩ := unit_flat_success c x (by norm_num : (0 : ℝ) < 0.01)
  obtain ⟨hb, ht⟩ := unit_flat_window c x hh N hacc
  have hn : (12 : ℝ) < N := by
    linarith only [ht, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg N)]
  exact_mod_cast hn

/-- The mean and the second-moment cap give a stronger bound at the endpoint. -/
theorem unit_flat_lower_count (c x : E) (hx : ‖x - c‖ = 1) :
    115 ≤ coldUlaOptimalCount (displacedFlatPotential 1 c) x 0.01 := by
  let N := coldUlaOptimalCount (displacedFlatPotential 1 c) x 0.01
  obtain ⟨hc, hd, hl, hz, hm⟩ := unit_flat_inputs c
  obtain ⟨h, hh, hacc⟩ := unit_flat_success c x (by norm_num : (0 : ℝ) < 0.01)
  have hb := (unit_flat_window c x hh N hacc).1
  have hs := convex_ula_cold_score_cap _ 1 hc hd hl hz c hm x hh
    (by norm_num; linarith only [hb]) (by norm_num : (0 : ℝ) < 0.01) N hacc
  obtain ⟨hR, hm'⟩ := unit_flat_scale c
  simp only [finrank_euclideanSpace_fin, Nat.cast_one, NNReal.coe_one, hR, one_mul, mul_one] at hs
  have hw := convex_ula_cold_mean_window _ 1 (by norm_num) hc hd hl hz c hm x 0
    le_rfl (unit_flat_residual c)
  simp only [finrank_euclideanSpace_fin, Nat.cast_one, NNReal.coe_one, hR, hm', hx] at hw
  have hg := hw 0.01 (by norm_num) (by norm_num [coldWindow, coldStepSlope]) h hh N hacc
  refine root_mean_sharp_115 (h := h) N ?_ ?_
  · rw [show (1 : ℝ) + 0.01 = 1.01 by norm_num] at hs
    exact hs
  · simpa only [mul_one, zero_div, zero_mul, add_zero] using hg

end ULA.Convex
