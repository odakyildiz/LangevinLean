import UnadjustedLangevin.Convex.ResponseLimit
import UnadjustedLangevin.Convex.AsymptoticCount

set_option linter.style.header false

/-! # Leading cold complexity from finite-time laws of the original kernel -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ULA.Convex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The two tests only involve finite iterates. The minimum in the conclusion
is taken over all positive fixed steps, with accuracy required forever. -/
theorem A1.ula_count_from_finite {U : E → ℝ} (hu : A1 U) (x : E) {b r : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hf : ResponseLimit U b)
    (hs : ColdTransient (coldSeparation U x) r) : HasColdCoefficient U x (b / r) := by
  obtain ⟨ν, _, _, _, _, he⟩ := hu.ula_bias_family
  have hi := he.mono fun _ h ↦ h.1
  exact hu.ula_count_limit x ν hb hr hi ((hu.ula_bias_limit_iff ν hi b).mpr hf)
    ((hu.ula_transient_iff x ν hi r).mp hs)

/-- Even when the finite-time limits are not known explicitly, existence
along unbounded times suffices to determine the count coefficient. -/
theorem A1.ula_count_from_block_limits {U : E → ℝ} (hu : A1 U) (x : E) {r : ℝ}
    (hr : 0 < r)
    (hf : ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ ∃ a : ℝ,
      Tendsto (blockResponse U t) (𝓝[>] 0) (𝓝 a))
    (hs : ColdTransient (coldSeparation U x) r) :
    ∃ b : ℝ, 0 < b ∧ ResponseLimit U b ∧ HasColdCoefficient U x (b / r) := by
  obtain ⟨b, hb, he, _⟩ := hu.ula_bias_of_block_limits hf
  exact ⟨b, hb, he, hu.ula_count_from_finite x hb hr he hs⟩

end ULA.Convex
