import UnadjustedLangevin.Convex.DiagonalFrame
import UnadjustedLangevin.Convex.DiagRateCount
import Mathlib.Analysis.InnerProductSpace.Trace

set_option linter.style.header false

/-! # Exact leading constants for any positive definite Gaussian precision

The symmetric spectral theorem supplies the orthogonal coordinates from the
precision operator. A nonzero initial displacement along an eigenvector costs
one relaxation time in that mode. Zero displacement leaves a variance error,
whose exponential rate is twice the eigenvalue.
-/

noncomputable section

open MeasureTheory Filter WassersteinMixing
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex.Gaussian

open Diagonal

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}

/-- The Gaussian potential in the original coordinates. -/
def quadratic (H : E →ₗ[ℝ] E) (c z : E) := ⟪H (z - c), z - c⟫ / 2

/-- Eigenvalues with multiplicities. -/
def precision (hs : H.IsSymmetric) := hs.eigenvalues finrank_euclideanSpace_fin

/-- Orthogonal coordinates supplied by the symmetric spectral theorem. -/
def axes (hs : H.IsSymmetric) : E ≃ₗᵢ[ℝ] E :=
  (hs.eigenvectorBasis finrank_euclideanSpace_fin).repr

/-- The exact exponential rate governing the leading count. -/
def coldRate [NeZero d] (hs : H.IsSymmetric) (c x : E) :=
  rate (precision hs) (axes hs c) (axes hs x)

lemma precision_pos (hs : H.IsSymmetric) (hp : ∀ z, z ≠ 0 → 0 < ⟪H z, z⟫)
    (i : Fin d) : 0 < precision hs i := by
  let b := hs.eigenvectorBasis finrank_euclideanSpace_fin
  have h₁ : ‖b i‖ = 1 := b.orthonormal.1 i
  have hz : b i ≠ 0 := norm_pos_iff.mp (h₁ ▸ zero_lt_one)
  have hev : H (b i) = precision hs i • b i := by
    simp [precision, b]
  have h := hp (b i) hz
  rwa [hev, real_inner_smul_left, real_inner_self_eq_norm_sq, h₁, one_pow, mul_one] at h

lemma trace_slope (hs : H.IsSymmetric) :
    slope (precision hs) = Real.sqrt (LinearMap.trace ℝ E H) / 4 := by
  have he : LinearMap.trace ℝ E H = ∑ i, precision hs i := by
    simpa [precision] using hs.trace_eq_sum_eigenvalues finrank_euclideanSpace_fin
  rw [he]
  rfl

/-- The coordinate change acts on both the center and the argument. -/
theorem quadratic_eq (hs : H.IsSymmetric) (c : E) :
    quadratic H c = potential (precision hs) (axes hs c) ∘ axes hs := by
  funext z
  have hev (i : Fin d) :
      axes hs (H (z - c)) i = precision hs i * axes hs (z - c) i := by
    simpa [precision, axes] using
      hs.eigenvectorBasis_apply_self_apply finrank_euclideanSpace_fin (z - c) i
  rw [quadratic, ← (axes hs).inner_map_map, PiLp.inner_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [hev, Real.inner_apply, map_sub, PiLp.sub_apply]
  ring

/-- The stationary Gaussian with the ULA variances in the eigenbasis. -/
def stationary (hs : H.IsSymmetric) (c : E) (h : ℝ) :=
  (law (axes hs c) (stationaryScale (precision hs) h)).map (axes hs).symm

instance stationary_probability (hs : H.IsSymmetric) (c : E) (h : ℝ) :
    IsProbabilityMeasure (stationary hs c h) := by
  exact (Measure.isProbabilityMeasure_map_iff
    (axes hs).symm.continuous.measurable.aemeasurable).mpr inferInstance

variable [NeZero d]

/-- Every symmetric positive definite precision gives an A1 potential. -/
theorem quadratic_a1 (hs : H.IsSymmetric) (hp : ∀ z, z ≠ 0 → 0 < ⟪H z, z⟫) (c : E) :
    A1 (quadratic H c) := by
  rw [quadratic_eq hs]
  exact rotate_a1 (admissible (precision_pos hs hp) _) _

/-- Exact error at every stable step and every finite iterate, in the original
Euclidean units. -/
theorem quadratic_error (hs : H.IsSymmetric) (hp : ∀ z, z ≠ 0 → 0 < ⟪H z, z⟫) (c x : E)
    {h : ℝ} (hh : 0 < h) (hstable : ∀ i, precision hs i * h < 2) (n : ℕ) :
    wasserstein2 ((ulaLawStep (quadratic H c) h)^[n] (Measure.dirac x))
      (gibbsMeasure (quadratic H c)) =
        ENNReal.ofReal (error (precision hs) (axes hs c) (axes hs x) h n) := by
  rw [quadratic_eq hs, rotate_error (admissible (precision_pos hs hp) _)]
  exact error_eq (precision_pos hs hp) _ _ hh hstable n

/-- The stated law is invariant for the original fixed-step ULA update. -/
theorem stationary_invariant (hs : H.IsSymmetric) (hp : ∀ z, z ≠ 0 → 0 < ⟪H z, z⟫) (c : E)
    {h : ℝ} (hh : 0 < h) (hstable : ∀ i, precision hs i * h < 2) :
    ulaLawStep (quadratic H c) h (stationary hs c h) = stationary hs c h := by
  obtain ⟨_, hd, ⟨L, _, hl⟩, _⟩ := admissible (precision_pos hs hp) (axes hs c)
  rw [quadratic_eq hs]
  have he := ulaLawStep_map_isometry (axes hs).symm _ hd L hl h
    (law (axes hs c) (stationaryScale (precision hs) h))
  rw [invariant (precision_pos hs hp) _ hh hstable] at he
  exact he.symm

/-- The leading coefficient of the stationary W₂ bias is √trace(H)/4. -/
theorem bias_limit (hs : H.IsSymmetric) (hp : ∀ z, z ≠ 0 → 0 < ⟪H z, z⟫) (c : E) :
    Tendsto (fun h : ℝ ↦ wasserstein2Real (stationary hs c h)
      (gibbsMeasure (quadratic H c)) / h) (𝓝[>] 0)
      (𝓝 (Real.sqrt (LinearMap.trace ℝ E H) / 4)) := by
  rw [← trace_slope hs, quadratic_eq hs]
  have hg : (gibbsMeasure (potential (precision hs) (axes hs c))).map (axes hs).symm =
      gibbsMeasure (potential (precision hs) (axes hs c) ∘ axes hs) :=
    gibbsMeasure_map_isometry _ _
  simp_rw [← hg, stationary, wasserstein2Real_map_isometry]
  exact Diagonal.stationary_limit (precision_pos hs hp) _

/-- Sharp cold iteration asymptotics with the bias and the active mode
computed directly from a symmetric positive definite precision. -/
theorem count_limit (hs : H.IsSymmetric) (hp : ∀ z, z ≠ 0 → 0 < ⟪H z, z⟫) (c x : E) :
    Tendsto (fun ε : ℝ ↦ ε * (coldUlaOptimalCount (quadratic H c) x ε : ℝ) /
      Real.log (1 / ε)) (𝓝[>] 0)
      (𝓝 (Real.sqrt (LinearMap.trace ℝ E H) / 4 / coldRate hs c x)) := by
  simp_rw [← trace_slope hs, quadratic_eq hs, rotate_count (admissible (precision_pos hs hp) _)]
  exact Diagonal.count_limit (precision_pos hs hp) _ _

end ULA.Convex.Gaussian
