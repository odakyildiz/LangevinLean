import UnadjustedLangevin.Convex.DiagonalExact
import WassersteinMixing.IsometryTransport

set_option linter.style.header false

/-! # Orthogonal changes of coordinates for cold-start ULA under A1 -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace ULA.Convex.Diagonal

variable {d : ℕ} {α : Fin d → ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

open WassersteinMixing

/-- Orthogonal changes of coordinates preserve the assumptions, including
the Lipschitz constant and the exact partition function. -/
theorem rotate_a1 {U : E → ℝ} (hU : A1 U) (R : E ≃ₗᵢ[ℝ] E) :
    A1 (U ∘ R) := by
  obtain ⟨hc, hd, ⟨L, hL, hl⟩, hz⟩ := hU
  refine ⟨?_, hd.comp R.symm.symm.toContinuousLinearEquiv.differentiable,
    ⟨L, hL, ?_⟩, ?_⟩
  · exact hc.comp_linearMap R.toLinearEquiv.toLinearMap
  · have hg (z : E) : gradient (U ∘ R) z = R.symm (gradient U (R z)) :=
      gradient_comp_isometry R.symm U hd z
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [hg x, hg y, R.symm.isometry.dist_eq, ← R.isometry.dist_eq x y]
    exact hl.dist_le_mul _ _
  · exact (gibbsPartition_comp_isometry R.symm U).trans_ne hz

/-- Every finite ULA trajectory law is the pushforward of its coordinate law. -/
theorem rotate_iterate {U : E → ℝ} (hU : A1 U) (R : E ≃ₗᵢ[ℝ] E) (x : E) (h : ℝ)
    (n : ℕ) :
    ((ulaLawStep (U ∘ R) h)^[n] (Measure.dirac x)) =
      ((ulaLawStep U h)^[n] (Measure.dirac (R x))).map R.symm := by
  obtain ⟨_, hd, ⟨L, _, hl⟩, _⟩ := hU
  induction n with
  | zero => simp [Measure.map_dirac]
  | succ n ih =>
    have := ulaLawStep_iterate_isProbability U L hl h (Measure.dirac (R x)) n
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ulaLawStep_map_isometry R.symm U hd L hl, ih]
    rfl

/-- Cold-start errors are invariant for all step sizes, including unstable ones. -/
theorem rotate_error {U : E → ℝ} (hU : A1 U) (R : E ≃ₗᵢ[ℝ] E) (x : E) (h : ℝ) (n : ℕ) :
    wasserstein2 ((ulaLawStep (U ∘ R) h)^[n] (Measure.dirac x)) (gibbsMeasure (U ∘ R)) =
      wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac (R x))) (gibbsMeasure U) := by
  have hg : (gibbsMeasure U).map R.symm = gibbsMeasure (U ∘ R) := gibbsMeasure_map_isometry _ U
  rw [rotate_iterate hU, ← hg, wasserstein2_map_isometry]

/-- Orthogonal changes preserve the least count, optimizing over all fixed steps. -/
theorem rotate_count {U : E → ℝ} (hU : A1 U) (R : E ≃ₗᵢ[ℝ] E) (x : E) (ε : ℝ) :
    coldUlaOptimalCount (U ∘ R) x ε = coldUlaOptimalCount U (R x) ε := by
  unfold coldUlaOptimalCount coldUlaCounts
  simp only [rotate_error hU]

end ULA.Convex.Diagonal
