import UnadjustedLangevin.Convex.ColdComparison
import UnadjustedLangevin.Convex.ColdOrbit
import UnadjustedLangevin.Convex.ColdTransfer
import UnadjustedLangevin.Convex.ColdMatching
import UnadjustedLangevin.Convex.ColdIsotropicTail

set_option linter.style.header false

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Residual allowance for an affine approximation to the gradient.
The choice β=L is always valid, even with linear tails. -/
def coldAllowance (L : ℝ≥0) (η b : ℝ) (c x : E) (β : ℝ) : ℝ :=
  2 * (β / (L : ℝ) * coldOrbitRadius (rootA d L η b) c x)

/-- The same explicit allowance works in both directions and at all times.
The reference process is used only to bound the original ULA law. -/
theorem convex_ula_cold_compare (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (hm : IsMinOn U univ c) (η b : ℝ) (hη : 0 < η) (hb : 0 ≤ b)
    (htail : ∀ z, η * ‖z - c‖ - b ≤ U z - U c) (x : E)
    (β : ℝ) (hβ : 0 ≤ β) (hres : ∀ z, ‖gradient U z - (L : ℝ) • (z - c)‖ ≤ β * ‖z - c‖) :
    let V := displacedFlatPotential (L : ℝ) c
    let w := coldAllowance L η b c x β
    ∀ h : ℝ, 0 < h → h ≤ rootMaxStep L η → ∀ n : ℕ, ∀ ε : ℝ, 0 ≤ ε →
      (wasserstein2 ((ulaLawStep V h)^[n] (Measure.dirac x)) (gibbsMeasure V) ≤
        ENNReal.ofReal ε →
        wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
          ENNReal.ofReal (ε + w)) ∧
      (wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        ENNReal.ofReal ε →
        wasserstein2 ((ulaLawStep V h)^[n] (Measure.dirac x)) (gibbsMeasure V) ≤
          ENNReal.ofReal (ε + w)) := by
  intro V w
  obtain ⟨hv, hvd, hvl, hvZ, hvm, _⟩ := displaced_flat_data_of_le (L := L) hL le_rfl c
  have := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have := isProbabilityMeasure_gibbs_of_finite_partition V hvd.continuous hvZ
  let M := coldOrbitRadius (rootA d L η b) c x
  let δ := β / (L : ℝ) * M
  have hM : 0 ≤ M := le_max_of_le_right (zero_le_one.trans (one_le_harrisRadius _))
  have hδ : 0 ≤ δ := mul_nonneg (div_nonneg hβ hL.le) hM
  have hcomp (h : ℝ) (hh : 0 < h) (hle : h ≤ rootMaxStep L η) (n : ℕ) :
      wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x))
        ((ulaLawStep V h)^[n] (Measure.dirac x)) ≤ ENNReal.ofReal δ := by
    have hcap : h ≤ 1 / (4 * (L : ℝ)) :=
      hle.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hs : h * (L : ℝ) ≤ 1 := by
      linarith only [(le_div_iff₀ (by positivity : 0 < 4 * (L:ℝ))).mp hcap]
    exact cold_comparison U L hL hLip c x hh hs hβ hres hM
      (convex_ula_cold_orbit U L hconv hU hLip c hm η b hη hb htail x hh hle) n
  have hu := convex_ula_tail_control U L hL hconv hU hLip hZ c hm η b hη hb htail x
  have hv' := convex_ula_sublevel_control V L hL hv hvd hvl hvZ c hvm 1 zero_lt_one x
  have hπ := cold_gibbs_comparison hLip hvl hu hv' hδ hcomp
  intro h hh hle n ε he
  have := ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac x) n
  have := ulaLawStep_iterate_isProbability V L hvl h (Measure.dirac x) n
  have hμ := hcomp h hh hle n
  refine ⟨cold_transport_bound he hδ hμ hπ, ?_⟩
  rw [WassersteinMixing.wasserstein2_symm] at hμ hπ
  exact cold_transport_bound he hδ hμ hπ

/-- Convert any affordable reference step into an evaluation bound at
the requested absolute tolerance. -/
theorem convex_ula_cold_reference (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (hm : IsMinOn U univ c) (η b : ℝ) (hη : 0 < η) (hb : 0 ≤ b)
    (htail : ∀ z, η * ‖z - c‖ - b ≤ U z - U c) (x : E)
    (β : ℝ) (hβ : 0 ≤ β) (hres : ∀ z, ‖gradient U z - (L : ℝ) • (z - c)‖ ≤ β * ‖z - c‖)
    {h ε s : ℝ} (hh : 0 < h) (hle : h ≤ rootMaxStep L η) (hs : 0 ≤ s)
    (ha : s + coldAllowance L η b c x β ≤ ε) (N : ℕ)
    (hn : ∀ n ≥ N, wasserstein2
      ((ulaLawStep (displacedFlatPotential (L : ℝ) c) h)^[n] (Measure.dirac x))
      (gibbsMeasure (displacedFlatPotential (L : ℝ) c)) ≤ ENNReal.ofReal s) :
    coldUlaOptimalCount U x ε ≤ N := by
  have tr := convex_ula_cold_compare U L hL hconv hU hLip hZ c hm η b hη hb htail x β hβ hres
  exact Nat.sInf_le (s := coldUlaCounts U x ε)
    ⟨h, hh, fun n hn' ↦ ((tr h hh hle n s hs).1 (hn n hn')).trans (ENNReal.ofReal_le_ofReal ha)⟩

end ULA.Convex
