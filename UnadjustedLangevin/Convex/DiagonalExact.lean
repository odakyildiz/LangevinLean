import UnadjustedLangevin.Convex.DiagonalBias
import UnadjustedLangevin.Convex.DiagonalTransport
import UnadjustedLangevin.Convex.DiagonalStep

set_option linter.style.header false

/-! # Exact diagonal errors in the original ULA kernel -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace ULA.Convex.Diagonal

variable {d : ℕ} {α : Fin d → ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

open Filter
open scoped Topology

variable [NeZero d]

/-- At every time, the squared distance is the sum of the coordinate mean
and standard deviation errors squared. -/
theorem error_eq (ha : ∀ i, 0 < α i) (c x : E) {h : ℝ} (hh : 0 < h)
    (hs : ∀ i, α i * h < 2) (n : ℕ) :
    wasserstein2 ((ulaLawStep (potential α c) h)^[n] (Measure.dirac x))
      (gibbsMeasure (potential α c)) = ENNReal.ofReal (error α c x h n) := by
  rw [iterate_law ha c x hh hs n, gibbs_eq ha c, distance _ _
    (fun i ↦ by unfold iterateScale stationaryScale; positivity)
    (fun i ↦ by unfold targetScale; positivity)]
  unfold error
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  change (c i + (1 - α i * h) ^ n * (x i - c i) - c i) ^ 2 +
    (iterateScale α h n i - targetScale α i) ^ 2 = _
  rw [add_sub_cancel_left]
  unfold iterateScale stationaryScale targetScale
  ring

/-- Stationary W₂ bias for the explicit invariant Gaussian. -/
theorem bias_eq (ha : ∀ i, 0 < α i) (c : E) (h : ℝ) :
    wasserstein2 (law c (stationaryScale α h)) (gibbsMeasure (potential α c)) =
      ENNReal.ofReal (bias α h) := by
  rw [gibbs_eq ha c, distance _ _ (fun i ↦ by unfold stationaryScale; positivity)
    (fun i ↦ by unfold targetScale; positivity)]
  unfold bias
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  unfold stationaryScale targetScale
  ring

/-- First-order bias under the actual stationary law. The law is invariant
throughout the stability interval by `invariant`. -/
theorem stationary_limit (ha : ∀ i, 0 < α i) (c : E) :
    Tendsto (fun h : ℝ ↦ wasserstein2Real (law c (stationaryScale α h))
      (gibbsMeasure (potential α c)) / h) (𝓝[>] 0) (𝓝 (slope α)) := by
  apply (bias_limit ha).congr'
  filter_upwards with h
  unfold wasserstein2Real
  rw [bias_eq ha c, ENNReal.toReal_ofReal (show 0 ≤ bias α h from Real.sqrt_nonneg _)]

end ULA.Convex.Diagonal
