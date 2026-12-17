import UnadjustedLangevin.Convex.ResponseCount
import UnadjustedLangevin.Convex.DiagonalTransient
import UnadjustedLangevin.Convex.DiagonalTransientBlock

set_option linter.style.header false

/-! # Verification of both finite-time tests for general Gaussian precision -/

noncomputable section
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace

namespace ULA.Convex.Gaussian

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}

/-- The two tests in the general count criterion have the predicted
constants in the original coordinates. No trajectory is initialized at
a sample from the numerical invariant distribution. -/
theorem finite_criteria (hs : H.IsSymmetric) (hp : ∀ z, z ≠ 0 → 0 < ⟪H z, z⟫) (c x : E) :
    let b := Real.sqrt (LinearMap.trace ℝ E H) / 4
    let r := coldRate hs c x
    ResponseLimit (quadratic H c) b ∧ ColdTransient (coldSeparation (quadratic H c) x) r ∧
    HasColdCoefficient (quadratic H c) x (b / r) := by
  intro b r
  have hu := quadratic_a1 hs hp c
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  let ν (h : ℝ) : ProbabilityMeasure E := ⟨stationary hs c h, inferInstance⟩
  have hi : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ulaLawStep (quadratic H c) h (ν h) = ν h := by
    have he : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i, precision hs i * h < 2 := by
      apply eventually_all.mpr
      intro i
      have hi := precision_pos hs hp i
      filter_upwards [hid.eventually_lt_const (show 0 < 2 / precision hs i by positivity)]
        with h hh
      exact (lt_div_iff₀' hi).mp hh
    filter_upwards [self_mem_nhdsWithin, he] with h hh he
    exact stationary_invariant hs hp c hh he
  have hr : 0 < r := Diagonal.rate_pos (precision_pos hs hp) _ _
  have hb : 0 < b := (Diagonal.slope_pos (precision_pos hs hp)).trans_eq (trace_slope hs)
  have h₁ : ResponseLimit (quadratic H c) b :=
    (hu.ula_bias_limit_iff ν hi b).mp (bias_limit hs hp c)
  have h₂ : ColdTransient (coldSeparation (quadratic H c) x) r :=
    (hu.ula_transient_iff x ν hi r).mpr (cold_transient hs hp c x)
  exact ⟨h₁, h₂, hu.ula_count_from_finite x hb hr h₁ h₂⟩

end ULA.Convex.Gaussian
