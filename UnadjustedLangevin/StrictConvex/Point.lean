import UnadjustedLangevin.StrictConvex.Count
import UnadjustedLangevin.StrictConvex.Rounding

set_option linter.style.header false

/-! # ULA from an arbitrary deterministic point

The initial distance enters the transient linearly. After inversion it appears
only in the logarithm, with the same step for every starting point.
-/

noncomputable section
open MeasureTheory ULA.Convex
open scoped ENNReal NNReal

namespace ULA.StrictConvex

variable {d : ℕ} [NeZero d] {U : EuclideanSpace ℝ (Fin d) → ℝ}
  {c : EuclideanSpace ℝ (Fin d)} {L : ℝ≥0} {m R ε : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Separate the actual initial displacement from the geometric constants. -/
private theorem startFactor_le (L : ℝ≥0) {m R K : ℝ} (hm : 0 < m) (hK : 0 ≤ K) :
    startFactor L m R K ≤ startFactor L m R 1 * (1 + K) := by
  have hS : 0 ≤ spread m R := by unfold spread; positivity
  have hs : K ^ 2 + spread m R ≤ (1 ^ 2 + spread m R) * (1 + K) ^ 2 := by
    nlinarith only [hK, mul_nonneg hS hK, mul_nonneg hS (sq_nonneg K)]
  have h := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h
  unfold startFactor
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (by norm_num : (0 : ℝ) ≤ 2)) (Real.exp_nonneg _)).trans_eq (by ring)

/-- Two-sided stationary bias and exponential convergence for every initial point. -/
theorem Regular.point_bounds (p : Regular U c L m R) {h : ℝ}
    (hh : 0 < h) (hle : h ≤ rootMaxStep L 1) :
    ∃ ν : ProbabilityMeasure E, ulaLawStep U h ν = ν ∧
      (∀ ρ : ProbabilityMeasure E, ulaLawStep U h ρ = ρ → ρ = ν) ∧
      ENNReal.ofReal (biasLower L m R * Real.sqrt d * h) ≤ wasserstein2 ν (gibbsMeasure U) ∧
      wasserstein2 ν (gibbsMeasure U) ≤ ENNReal.ofReal (biasUpper L m R * Real.sqrt d * h) ∧
      ∀ (x₀ : E) (n : ℕ),
        wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x₀)) ν ≤
          ENNReal.ofReal (startFactor L m R 1 * (Real.sqrt d + ‖x₀ - c‖) *
            Real.exp (-(rate L m R * n * h))) := by
  obtain ⟨ν, hi, hu, hl, hb, hx⟩ := p.bounds hh hle
  refine ⟨ν, hi, hu, hl, hb, fun x₀ n ↦ ?_⟩
  have hd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have hk : 0 ≤ ‖x₀ - c‖ / Real.sqrt d := by positivity
  refine (hx _ hk x₀ (by rw [div_mul_cancel₀ _ hd.ne']) n).trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  refine (mul_le_mul_of_nonneg_right (startFactor_le L p.curvature hk) hd.le).trans_eq ?_
  rw [mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hd.ne']

/-- A single step independent of the starting point controls the full tail.
The rounded count has a coefficient depending only on L, m and R. -/
theorem Regular.sufficient_from_point (p : Regular U c L m R) (x₀ : E)
    (he : 0 < ε) (he' : ε ≤ Real.sqrt d) :
    let A := startFactor L m R 1
    let B := biasUpper L m R
    let h := min (rootMaxStep L 1) (ε / (2 * (B * Real.sqrt d)))
    let N := rootCount (A * (Real.sqrt d + ‖x₀ - c‖)) (B * Real.sqrt d) (rate L m R) ε h
    0 < h ∧ coldUlaTailError U x₀ h N ≤ ENNReal.ofReal ε ∧
      coldUlaOptimalCount U x₀ ε ≤ N ∧
      (N : ℝ) ≤ countFactor L m R 1 * (Real.sqrt d / ε) *
        (1 + Real.log ((Real.sqrt d + ‖x₀ - c‖) / ε)) := by
  intro A B h N
  obtain ⟨_, hB, hA, hr, hH⟩ := p.constants 1
  have hd := he.trans_le he'
  have hh : 0 < h := lt_min hH (by unfold B; positivity)
  have hs : B * Real.sqrt d * h < ε := by
    have ht : h ≤ ε / (2 * (B * Real.sqrt d)) := min_le_right _ _
    linarith only [(le_div_iff₀ (by unfold B; positivity)).mp ht, he]
  obtain ⟨ν, _, _, _, hb, hx⟩ := p.point_bounds hh (min_le_left _ _)
  have := isProbabilityMeasure_gibbs_of_finite_partition U p.diff.continuous p.finite
  have ha (n : ℕ) (hn : N ≤ n) :
      wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x₀)) (gibbsMeasure U) ≤
        ENNReal.ofReal ε := by
    have := ulaLawStep_iterate_isProbability U L p.smooth h (Measure.dirac x₀) n
    have hA' := mul_pos hA (add_pos_of_pos_of_nonneg hd (norm_nonneg (x₀ - c)))
    have hc := (rootCount_le_iff hA' hr hh hs n).mp hn
    refine (WassersteinMixing.wasserstein2_triangle _ (ν : Measure E) _).trans
      ((add_le_add (hx x₀ n) hb).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hc
  exact ⟨hh, iSup₂_le ha, Nat.sInf_le (show N ∈ coldUlaCounts U x₀ ε from ⟨h, hh, ha⟩),
    point_count_bound hA hB hr hH he he' (norm_nonneg (x₀ - c))⟩

/-- The actual distance to the minimizer appears only inside the logarithm. -/
theorem Regular.count_from_point (p : Regular U c L m R) (x₀ : E)
    (he : 0 < ε) (he' : ε ≤ Real.sqrt d) :
    (coldUlaOptimalCount U x₀ ε : ℝ) ≤ countFactor L m R 1 * (Real.sqrt d / ε) *
      (1 + Real.log ((Real.sqrt d + ‖x₀ - c‖) / ε)) := by
  obtain ⟨_, _, hN, hu⟩ := p.sufficient_from_point x₀ he he'
  exact (Nat.cast_le.mpr hN).trans hu

end ULA.StrictConvex
