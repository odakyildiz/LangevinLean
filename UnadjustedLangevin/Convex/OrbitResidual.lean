import UnadjustedLangevin.Convex.ColdReference
import UnadjustedLangevin.Convex.ColdTheorem

set_option linter.style.header false

/-! # Transfer of persistent accuracy by a mean-square gradient estimate -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace ULA.Convex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A mean square residual bound along the prescribed orbit gives a
two-sided transfer at every iterate, including the initial point. The
reference precision is independent of the gradient Lipschitz bound. -/
theorem A1.ula_rms_transfer {U : E → ℝ} (hu : A1 U) (c x : E)
    (α : ℝ≥0) (ha : 0 < (α : ℝ)) {M H : ℝ} (hM : 0 ≤ M) (hH : 0 < H)
    (hstep : H * (α : ℝ) ≤ 1)
    (hres : ∀ h : ℝ, 0 < h → h ≤ H → ∀ i : ℕ,
      eLpNorm (fun z ↦ (α : ℝ) • (z - c) - gradient U z) 2
        ((ulaLawStep U h)^[i] (Measure.dirac x)) ≤ ENNReal.ofReal M) :
    let V := displacedFlatPotential (α : ℝ) c
    let δ := M / (α : ℝ)
    wasserstein2 (gibbsMeasure U) (gibbsMeasure V) ≤ ENNReal.ofReal δ ∧
    ∀ h : ℝ, 0 < h → h ≤ H → ∀ n : ℕ, ∀ ε : ℝ, 0 ≤ ε →
      (wasserstein2 ((ulaLawStep V h)^[n] (Measure.dirac x)) (gibbsMeasure V) ≤
        ENNReal.ofReal ε →
        wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
          ENNReal.ofReal (ε + 2 * δ)) ∧
      (wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        ENNReal.ofReal ε →
        wasserstein2 ((ulaLawStep V h)^[n] (Measure.dirac x)) (gibbsMeasure V) ≤
          ENNReal.ofReal (ε + 2 * δ)) := by
  intro V δ
  obtain ⟨hconv, hU, ⟨L, hL, hLip⟩, hZ⟩ := hu
  obtain ⟨y, hm⟩ := convex_gibbs_exists_minimizer U hU.continuous hconv hZ
  obtain ⟨hv, hd, hl, hz, hvm, _⟩ := displaced_flat_data_of_le (L := α) ha le_rfl c
  have := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have := isProbabilityMeasure_gibbs_of_finite_partition V hd.continuous hz
  have hδ : 0 ≤ δ := div_nonneg hM ha.le
  have hc (h : ℝ) (hh : 0 < h) (hle : h ≤ H) (n : ℕ) :
      wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x))
        ((ulaLawStep V h)^[n] (Measure.dirac x)) ≤ ENNReal.ofReal δ := by
    have hs := (mul_le_mul_of_nonneg_right hle ha.le).trans hstep
    refine (cold_comparison_rms_gradient U α ha hLip c x hh hs hM (hres h hh hle) n).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_of_le_one_left hδ (sub_le_self _ (pow_nonneg (sub_nonneg.mpr hs) n))
  have hv' := convex_ula_sublevel_control V α ha hv hd hl hz c hvm 1 zero_lt_one x
  let p := sublevelData U L y 1
  obtain ⟨hA, hB, hr, ht, he⟩ := convex_ula_sublevel_control U L hL hconv hU hLip hZ
    y (fun z _ ↦ hm z) 1 zero_lt_one x
  have ht' : RootControl U x (rootMixStart p.a y x) p.bias (rootMixRate p.a p.H)
      (min H p.H) :=
    ⟨hA, hB, hr, lt_min hH ht, fun h hh hle ↦ he h hh (hle.trans (min_le_right _ _))⟩
  have hπ := cold_gibbs_comparison hLip hl ht' hv' hδ
    (fun h hh hle ↦ hc h hh (hle.trans (min_le_left _ _)))
  refine ⟨hπ, ?_⟩
  intro h hh hle n ε hε
  have := ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac x) n
  have := ulaLawStep_iterate_isProbability V α hl h (Measure.dirac x) n
  have hμ := hc h hh hle n
  refine ⟨cold_transport_bound hε hδ hμ hπ, ?_⟩
  rw [WassersteinMixing.wasserstein2_symm] at hμ hπ
  exact cold_transport_bound hε hδ hμ hπ

end ULA.Convex
