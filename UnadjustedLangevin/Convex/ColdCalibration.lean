import UnadjustedLangevin.Convex.ColdReference
import UnadjustedLangevin.Convex.ColdIsotropicCount
import UnadjustedLangevin.Convex.RootGaussianCheck
import UnadjustedLangevin.Convex.RootReference
import UnadjustedLangevin.Convex.RootJointBenchmark
import UnadjustedLangevin.Convex.RootQuarter

set_option linter.style.header false

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ULA.Convex

local notation "E" => EuclideanSpace ℝ (Fin 1)

/-- For every one-dimensional target with unit smoothness bound and unit
displacement the comparison cost is additive in the requested tolerance.
There is no requirement that the residual be small. -/
theorem convex_ula_unit_reference (U : E → ℝ) (hconv : ConvexOn ℝ univ U)
    (hU : Differentiable ℝ U) (hLip : LipschitzWith 1 (gradient U))
    (hZ : gibbsPartition U ≠ ⊤) (c : E) (hm : IsMinOn U univ c)
    (η b : ℝ) (hη : 0 < η) (hb : 0 ≤ b) (hη' : η ≤ 6)
    (htail : ∀ z, η * ‖z - c‖ - b ≤ U z - U c) (x : E) (hx : ‖x - c‖ = 1)
    (β : ℝ) (hβ : 0 ≤ β) (hres : ∀ z, ‖gradient U z - (z - c)‖ ≤ β * ‖z - c‖) :
    let w := coldAllowance 1 η b c x β
    (∀ s : ℝ, 0 < s → s ≤ 0.01 →
      (coldUlaOptimalCount U x (s + w) : ℝ) ≤ 0.27 * (1 + Real.log (1/s)) / s) ∧
      coldUlaOptimalCount U x (0.01 + w) ≤ 150 := by
  intro w
  have hH : 1 / 4 ≤ rootMaxStep 1 η := by
    unfold rootMaxStep rootExponent
    refine le_min (by norm_num) (le_min ?_ (by norm_num))
    rw [le_div_iff₀ (by positivity)]
    linarith only [hη']
  have hres' : ∀ z, ‖gradient U z - (↑(1 : ℝ≥0) : ℝ) • (z - c)‖ ≤ β * ‖z - c‖ := by
    simpa using hres
  have tr := @convex_ula_cold_reference 1 _ U 1 (by norm_num) hconv hU hLip hZ c hm
    η b hη hb htail x β hβ hres'
  constructor
  · intro s hs hs'
    obtain ⟨h, hh, hle, N, hN, ha⟩ := unit_reference_steps c x hx s hs hs'
    have hvalid : coldUlaOptimalCount U x (s + w) ≤ N :=
      tr hh (hle.trans hH) hs.le le_rfl N (by simpa using ha)
    exact (Nat.cast_le.mpr hvalid).trans hN
  · exact tr (by norm_num : (0 : ℝ) < 0.03628) (by linarith) (by norm_num : (0:ℝ) ≤ 0.01)
      le_rfl 150 (by simpa using unit_reference_150 c x hx)

/-- Both uniform coefficients and the finite count after evaluating the
residual at zero, with the same slope and intercept as in the baseline. -/
theorem unit_flat_interval (c x : E) (hx : ‖x - c‖ = 1) :
    let U := displacedFlatPotential 1 c
    (∀ ε : ℝ, 0 < ε → ε ≤ 0.01 →
      0.25 * (1 + Real.log (1 / ε)) / ε ≤ (coldUlaOptimalCount U x ε : ℝ) ∧
      (coldUlaOptimalCount U x ε : ℝ) ≤ 0.27 * (1 + Real.log (1 / ε)) / ε) ∧
    coldUlaOptimalCount U x 0.01 = 150 := by
  intro U
  obtain ⟨hc, hu, hl, hz, hm, hg⟩ :=
    displaced_flat_data (α := 1) ⟨zero_lt_one, le_rfl⟩ c
  have ht (z : E) : 4 * ‖z - c‖ - 8 ≤ U z - U c := by
    unfold U displacedFlatPotential
    rw [sub_self, norm_zero]
    linarith only [sq_nonneg (‖z - c‖ - 4)]
  have hr (z : E) : ‖gradient U z - (z - c)‖ ≤ 0 * ‖z - c‖ := by
    simp only [U, hg, one_smul, sub_self, norm_zero, zero_mul, le_refl]
  have h := convex_ula_unit_reference U hc hu hl hz c hm 4 8
    (by norm_num) (by norm_num) (by norm_num) ht x hx 0 le_rfl hr
  simp only [coldAllowance, zero_div, zero_mul, mul_zero, add_zero] at h
  exact ⟨fun ε hε he ↦ ⟨unit_flat_quarter c x hx ε hε he, h.1 ε hε he⟩,
    le_antisymm h.2 (unit_flat_joint_count c x hx)⟩

/-- Integer consequences of just the two uniform coefficients, before
using the separate tests at the endpoint. -/
theorem unit_flat_interval_count (c x : E) (hx : ‖x - c‖ = 1) :
    let N := coldUlaOptimalCount (displacedFlatPotential 1 c) x 0.01
    141 ≤ N ∧ N ≤ 151 := by
  intro N
  obtain ⟨hl, hu⟩ := (unit_flat_interval c x hx).1 0.01 (by norm_num) le_rfl
  have lo : (140 : ℝ) < N := by
    exact lt_of_lt_of_le (b := 0.25 * 5.60517 / 0.01) (by norm_num)
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left root_numerical_log.2.1
        (by norm_num : (0 : ℝ) ≤ 0.25)) (by norm_num : (0 : ℝ) ≤ 0.01)).trans hl)
  have hi : (N : ℝ) < 152 := by
    exact lt_of_le_of_lt (b := 0.27 * 5.60518 / 0.01)
      (hu.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left root_numerical_log.2.2
        (by norm_num : (0 : ℝ) ≤ 0.27)) (by norm_num : (0 : ℝ) ≤ 0.01))) (by norm_num)
  have hlo : 140 < N := by exact_mod_cast lo
  have hhi : N < 152 := by exact_mod_cast hi
  omega

/-- The concrete N(1,1) benchmark. The equality is derived from the
general moment test and the upper comparison. The last clause exhibits
one fixed step controlling every subsequent iterate. -/
theorem unit_gaussian_from_zero :
    let c : E := EuclideanSpace.single 0 1
    let U := displacedFlatPotential 1 c
    coldWindow 1 1 (coldRadius U c) = 0.25 ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 0.01 →
      0.25 * (1 + Real.log (1 / ε)) / ε ≤ (coldUlaOptimalCount U 0 ε : ℝ) ∧
      (coldUlaOptimalCount U 0 ε : ℝ) ≤ 0.27 * (1 + Real.log (1 / ε)) / ε) ∧
    coldUlaOptimalCount U 0 0.01 = 150 ∧ ∀ n ≥ 150,
      wasserstein2 ((ulaLawStep U 0.03628)^[n] (Measure.dirac 0))
        (gibbsMeasure U) ≤ ENNReal.ofReal 0.01 := by
  intro c U
  have hx : ‖(0 : E) - c‖ = 1 := by
    rw [zero_sub, norm_neg]
    simpa only [norm_one] using PiLp.norm_single 2 (fun _ : Fin 1 ↦ ℝ) 0 (1 : ℝ)
  obtain ⟨h, hN⟩ := unit_flat_interval c 0 hx
  refine ⟨?_, h, hN, unit_reference_150 c 0 hx⟩
  have hR : coldRadius U c = 1 := (unit_flat_scale c).1
  rw [hR]
  norm_num [coldWindow, coldStepSlope]

/-- The lower coefficient is the largest one valid throughout this
interval. The limit rules out any increase, however small. -/
theorem unit_gaussian_lower_optimal :
    let U := displacedFlatPotential 1 (EuclideanSpace.single (0 : Fin 1) 1)
    IsGreatest {a : ℝ | ∀ ε : ℝ, 0 < ε → ε ≤ 0.01 →
      a * (1 + Real.log (1 / ε)) / ε ≤ (coldUlaOptimalCount U 0 ε : ℝ)} 0.25 := by
  intro U
  refine ⟨fun ε he hu ↦ (unit_gaussian_from_zero.2.1 ε he hu).1, ?_⟩
  intro a ha
  by_cases h : 0 < a
  · have hc : ‖(EuclideanSpace.single 0 1 : E)‖ = 1 := by
      simpa only [norm_one] using PiLp.norm_single 2 (fun _ : Fin 1 ↦ ℝ) 0 (1 : ℝ)
    have hl := coldIsotropic_limit zero_lt_one _ hc
    rw [Nat.cast_one, Real.sqrt_one, div_one, show (1 : ℝ) / 4 = 0.25 by norm_num] at hl
    refine ge_of_tendsto hl ?_
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,
      hid.eventually_le_const (show (0 : ℝ) < 0.01 by norm_num)] with ε he hu
    have hp : 0 < ε := he
    have he' : ε ≤ 0.01 := hu
    have hlog := Real.log_pos ((one_lt_div hp).mpr (show ε < 1 by linarith))
    rw [le_div_iff₀ hlog]
    change a * Real.log (1 / ε) ≤ ε * (coldUlaOptimalCount U 0 ε : ℝ)
    linarith only [(div_le_iff₀ hp).mp (ha ε hp he'), h]
  · linarith

/-- Every uniform upper coefficient must pay for the exact endpoint cost.
In particular the verified 0.27 is within 0.9 percent of the best possible. -/
theorem unit_gaussian_upper_near_optimal :
    let U := displacedFlatPotential 1 (EuclideanSpace.single (0 : Fin 1) 1)
    ∀ b : ℝ, (∀ ε : ℝ, 0 < ε → ε ≤ 0.01 →
      (coldUlaOptimalCount U 0 ε : ℝ) ≤ b * (1 + Real.log (1 / ε)) / ε) →
      0.2676 ≤ b ∧ 0.27 ≤ 1.009 * b := by
  intro U b hb
  have hu := hb 0.01 (by norm_num) le_rfl
  have hN : coldUlaOptimalCount U 0 0.01 = 150 := unit_gaussian_from_zero.2.2.1
  rw [hN, le_div_iff₀ (by norm_num : (0 : ℝ) < 0.01)] at hu
  push_cast at hu
  have lo : 0.2676 ≤ b := by
    by_contra! h
    have hp : 0 < 1 + Real.log (1 / 0.01) := by linarith only [root_numerical_log.2.1]
    linarith only [hu, mul_lt_mul_of_pos_right h hp, root_numerical_log.2.2]
  exact ⟨lo, by linarith only [lo]⟩

end ULA.Convex
