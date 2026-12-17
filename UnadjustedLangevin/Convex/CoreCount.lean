import UnadjustedLangevin.Convex.CoreResidual
import UnadjustedLangevin.Convex.RootLowerBenchmark
import UnadjustedLangevin.Convex.RootGaussianCheck
import UnadjustedLangevin.Convex.HuberTarget

set_option linter.style.header false

/-! # Exact cold evaluation count for targets with a quadratic core

The comparison applies to all steps that could attain the tolerance.
The noise at a single update excludes all larger steps.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

local notation "E" => EuclideanSpace ℝ (Fin 1)

private theorem core_step {U : E → ℝ} {x c : E} (hu : A1 U) (he : UnitCore U c)
    (hp : wasserstein2 (gibbsMeasure U) (gibbsMeasure (displacedFlatPotential 1 c)) ≤
      ENNReal.ofReal 0.000001) {h : ℝ} (hh : 0 < h)
    (hacc : ∀ n ≥ 149, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x))
      (gibbsMeasure U) ≤ ENNReal.ofReal 0.01) : h ≤ 3 / 4 := by
  let V := displacedFlatPotential 1 c
  let μ (n : ℕ) := (ulaLawStep U h)^[n] (Measure.dirac x)
  obtain ⟨_, hd, ⟨L, _, hl⟩, hz⟩ := hu
  obtain ⟨hc, hd', _, hz', _⟩ := unit_flat_inputs c
  have := isProbabilityMeasure_gibbs_of_finite_partition U hd.continuous hz
  have := isProbabilityMeasure_gibbs_of_finite_partition V hd'.continuous hz'
  have hpr (n : ℕ) : IsProbabilityMeasure (μ n) :=
    ulaLawStep_iterate_isProbability U L hl h _ n
  have hm : MemLp (fun z ↦ z-c) 2 (gibbsMeasure V) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (convex_gibbs_integrable_norm_pow V hd'.continuous hc hz' c 2)
  have hgood (n : ℕ) (hn : 149 ≤ n) :
      MemLp (fun z ↦ z-c) 2 (μ n) ∧ (∫ z, ‖z-c‖^2 ∂μ n) ≤ (1+0.010001)^2 := by
    have ht : wasserstein2 (μ n) (gibbsMeasure V) ≤ ENNReal.ofReal 0.010001 := by
      refine (WassersteinMixing.wasserstein2_triangle _ (gibbsMeasure U) _).trans
        ((add_le_add (hacc n hn) hp).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hh' := moment_of_accuracy c hm (by norm_num : (0 : ℝ) < 0.010001) ht
    rw [show Real.sqrt (∫ z, ‖z-c‖^2 ∂gibbsMeasure V) = 1 from (unit_flat_scale c).1] at hh'
    exact hh'
  have hcrit : gradient U c = 0 := by
    have e := he c
    simp only [sub_self, min_eq_left (by norm_num : (0 : ℝ) ≤ 10),
      max_eq_left (by norm_num : (-10 : ℝ) ≤ 0)] at e
    ext i
    fin_cases i
    exact le_antisymm e.2 e.1
  have hnoise := (convex_ula_radial_moment_step U L hl c hcrit h hh (μ 149)
    (hgood 149 le_rfl).1).1
  rw [finrank_euclideanSpace_fin, Nat.cast_one, mul_one] at hnoise
  have ht := (hgood (149+1) (by decide)).2
  change (∫ z, ‖z-c‖^2 ∂(ulaLawStep U h)^[149+1] (Measure.dirac x)) ≤ _ at ht
  rw [Function.iterate_succ_apply'] at ht
  change 2*h ≤ (∫ z, ‖z-c‖^2 ∂ulaLawStep U h ((ulaLawStep U h)^[149] (Measure.dirac x))) at hnoise
  linarith only [hnoise, ht]

/-- A local equality of gradients on a fixed interval suffices for an
exact count over all positive fixed steps, irrespective of the tails. -/
theorem unit_core_count {U : E → ℝ} (hu : A1 U) (c x : E)
    (hx : ‖x - c‖ = 1) (hc : UnitCore U c) :
    coldUlaOptimalCount U x 0.01 = 150 ∧ ∀ n ≥ 150,
      wasserstein2 ((ulaLawStep U 0.03628)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        ENNReal.ofReal 0.01 := by
  obtain ⟨hconv, hd, ⟨L, hL, hl⟩, hz⟩ := hu
  have ht := A1.ula_rms_transfer (U := U) ⟨hconv, hd, ⟨L, hL, hl⟩, hz⟩ c x 1
    (by norm_num) (M := 0.000001) (H := 3 / 4) (by norm_num) (by norm_num)
    (by norm_num) (fun _ hh he n ↦ by
      simpa using hc.rms hl (by linarith only [hx] : ‖x-c‖ ≤ 5) hh he n)
  simp only [NNReal.coe_one, div_one] at ht
  have hw (n : ℕ) (hn : n ≥ 150) :
      wasserstein2 ((ulaLawStep U 0.03628)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        ENNReal.ofReal 0.01 := by
    refine ((ht.2 0.03628 (by norm_num) (by norm_num) n 0.009998 (by norm_num)).1
      (unit_reference_150_margin c x hx n hn)).trans (ENNReal.ofReal_le_ofReal (by norm_num))
  have hleast := coldUlaOptimalCount_isLeast 1 U L hL hconv hd hl hz x
    (show (0 : ℝ) < 0.01 by norm_num)
  refine ⟨le_antisymm (hleast.2 ⟨0.03628, by norm_num, hw⟩) ?_, hw⟩
  by_contra! hlt
  obtain ⟨h, hh, he⟩ := hleast.1
  have hgood := fun n (hn : n ≥ 149) ↦ he n (by omega)
  have hcap := core_step ⟨hconv, hd, ⟨L, hL, hl⟩, hz⟩ hc ht.1 hh hgood
  apply unit_reference_149_margin c x hx
  refine ⟨h, hh, fun n hn ↦ ?_⟩
  exact ((ht.2 h hh hcap n 0.01 (by norm_num)).2 (hgood n hn)).trans
    (ENNReal.ofReal_le_ofReal (by norm_num))

/-- A non-Gaussian example with exactly linear tails and no positive
global strong convexity constant, from the prescribed point zero. -/
theorem huber_from_zero :
    let c : E := EuclideanSpace.single 0 1
    let U := huberPotential c
    A1 U ∧ (∀ m : ℝ, 0 < m → ¬ StrongConvexOn univ m U) ∧
    coldUlaOptimalCount U 0 0.01 = 150 ∧ ∀ n ≥ 150,
      wasserstein2 ((ulaLawStep U 0.03628)^[n] (Measure.dirac 0)) (gibbsMeasure U) ≤
        ENNReal.ofReal 0.01 := by
  intro c U
  obtain ⟨hu, _, _, hg⟩ := huber_data c
  have hx : ‖(0 : E) - c‖ = 1 := by
    simp [c]
  refine ⟨hu, fun _ hm ↦ huber_not_stronglyConvex c hm, unit_core_count hu c 0 hx ?_⟩
  intro z
  rw [hg]
  constructor
  · rw [min_comm]
    exact le_max_right _ _
  · exact max_le (le_max_right _ _) ((min_le_right _ _).trans (le_max_left _ _))

end ULA.Convex
