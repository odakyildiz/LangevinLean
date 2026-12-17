import UnadjustedLangevin.Convex.ColdUpper

set_option linter.style.header false

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The upper coefficient for a radial affine bound, with a freely chosen
bias share θ. Only the transient prefactor depends on the prescribed start. -/
def coldUpperFactor (p : RootData) (c x : E) (e θ : ℝ) : ℝ :=
  coldUpper (rootMixStart p.a c x) p.bias (rootMixRate p.a p.H) p.H e θ

/-- The whole interval is determined by the target, including its right endpoint.
The radius and gradient Lipschitz constant enter the lower coefficient explicitly.
Any positive sublevel supplies the input for the upper estimate. -/
theorem convex_ula_cold_explicit (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (hm : IsMinOn U univ c) (x : E)
    (b θ : ℝ) (hb : 0 < b) (ht : 0 < θ) (ht₁ : θ < 1) :
    let e := coldWindow d L (coldRadius U c)
    let lo := coldLowerFactor U L c x e
    let hi := coldUpperFactor (sublevelData U L c b) c x e θ
    0 < e ∧ e ≤ 1 ∧ 0 < lo ∧ 0 < hi ∧ ∀ ε : ℝ, 0 < ε → ε ≤ e →
      lo * (1 + Real.log (1 / ε)) / ε ≤ (coldUlaOptimalCount U x ε : ℝ) ∧
      (coldUlaOptimalCount U x ε : ℝ) ≤ hi * (1 + Real.log (1 / ε)) / ε := by
  intro e lo hi
  have hlower := convex_ula_cold_lower_explicit U L hL hconv hU hLip hZ c hm x
  rw [finrank_euclideanSpace_fin] at hlower
  obtain ⟨_, he, he₁, hlo, hl⟩ := hlower
  have ctrl := convex_ula_sublevel_control U L hL hconv hU hLip hZ c hm b hb x
  obtain ⟨hhi, hu⟩ := ctrl.uniform he he₁ ht ht₁
  refine ⟨he, he₁, hlo, hhi, ?_⟩
  intro ε hε he'
  have hleast := coldUlaOptimalCount_isLeast d U L hL hconv hU hLip hZ x hε
  obtain ⟨h, hh, hacc⟩ := hleast.1
  obtain ⟨N, hN, hbnd⟩ := hu ε hε he'
  exact ⟨(hl ε hε he' h hh _ hacc).2, (Nat.cast_le.mpr (hleast.2 hN)).trans hbnd⟩

end ULA.Convex
