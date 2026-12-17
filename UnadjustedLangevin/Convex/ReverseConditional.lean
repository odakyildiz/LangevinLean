import WassersteinMixing.ConditionalIndependentAverage
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Conditional centering with an independent future -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace ULA.Convex

variable {Ω A E F : Type*} [m₀ : MeasurableSpace Ω]
  [NormedAddCommGroup A] [mA : MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  [mF : MeasurableSpace F]

/-- If a past variable has zero conditional mean given the current state,
revealing an input independent of the whole past preserves that mean. -/
theorem condExp_zero_with_independent_input
    (P : Measure Ω) [IsProbabilityMeasure P] (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (X : Ω → A) (D : Ω → E) (Fut : Ω → F)
    (hXm : Measurable[m₀] X) (hX : AEStronglyMeasurable[m] X P) (hD : AEStronglyMeasurable[m] D P)
    (hF : Measurable[m₀] Fut) (hi : Indep (mF.comap Fut) m P)
    (hDi : Integrable D P) (hZero : P[D | mA.comap X] =ᵐ[P] 0) :
    P[D | mA.comap X ⊔ mF.comap Fut] =ᵐ[P] 0 := by
  letI : MeasurableSpace Ω := m₀
  let X' := hX.mk X
  let D' := hD.mk D
  have hX' : Measurable[m] X' := hX.stronglyMeasurable_mk.measurable
  have hD' : StronglyMeasurable[m] D' := hD.stronglyMeasurable_mk
  let ν := P.map Fut
  letI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  have hState : mA.comap X ≤ m₀ := hXm.comap_le
  have hSup : mA.comap X ⊔ mF.comap Fut ≤ m₀ := sup_le hState hF.comap_le
  refine (ae_eq_condExp_of_forall_setIntegral_eq hSup hDi (fun _ _ _ ↦ integrableOn_zero)
    (fun s hs _ ↦ ?_) stronglyMeasurable_zero.aestronglyMeasurable).symm
  rw [← MeasurableSpace.comap_prodMk X Fut] at hs
  obtain ⟨s', hs', rfl⟩ := hs
  let H : (A × E) × F → E :=
    fun p ↦ s'.indicator (fun _ ↦ p.1.2) (p.1.1, p.2)
  have hH : StronglyMeasurable H := by
    have hmeas : Measurable (fun p : (A × E) × F ↦ (p.1.1, p.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    exact measurable_fst.snd.stronglyMeasurable.indicator (hmeas hs')
  let r : A → ℝ := fun x ↦ ν.real (Prod.mk x ⁻¹' s')
  have hr : Measurable r := (measurable_measure_prodMk_left hs').ennreal_toReal
  have hrBound (x : A) : ‖r x‖ ≤ 1 := by
    dsimp only [r, Measure.real]
    rw [Real.norm_of_nonneg (ENNReal.toReal_nonneg)]
    exact measureReal_le_one
  have hRMeas : AEStronglyMeasurable[mA.comap X] (r ∘ X) P :=
    (hr.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable.aestronglyMeasurable
  have hRi : Integrable (fun ω ↦ r (X ω) • D ω) P := by
    refine hDi.norm.mono' ((hr.comp hXm).aestronglyMeasurable.smul hDi.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun ω ↦ by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hrBound (X ω))
  have hRZero : ∫ ω, r (X ω) • D ω ∂P = 0 := by
    calc
      _ = ∫ ω, P[(r ∘ X) • D | mA.comap X] ω ∂P := (integral_condExp hState).symm
      _ = ∫ _ : Ω, (0 : E) ∂P := integral_congr_ae (by
        filter_upwards [condExp_smul_of_aestronglyMeasurable_left hRMeas hRi hDi, hZero]
          with ω hω hz
        rw [hω]
        change r (X ω) • P[D | mA.comap X] ω = 0
        rw [show P[D | mA.comap X] ω = 0 from hz, smul_zero])
      _ = _ := integral_zero _ _
  have hHideal : (fun ω ↦ H ((X' ω, D' ω), Fut ω)) =ᵐ[P]
      ((fun ω ↦ (X ω, Fut ω)) ⁻¹' s').indicator D := by
    filter_upwards [hX.ae_eq_mk, hD.ae_eq_mk] with ω hx hd
    change X ω = X' ω at hx
    change D ω = D' ω at hd
    change s'.indicator (fun _ ↦ D' ω) (X' ω, Fut ω) = _
    rw [← hx, ← hd]
    rfl
  have hHi : Integrable (fun ω ↦ H ((X' ω, D' ω), Fut ω)) P :=
    (hDi.indicator ((hXm.prodMk hF) hs')).congr hHideal.symm
  have hc := WassersteinMixing.condExp_independent_input_average m P hm
    (fun ω ↦ (X' ω, D' ω)) Fut (hX'.prodMk hD'.measurable) hF hi H hH hHi
  have hC : P[(fun ω ↦ H ((X' ω, D' ω), Fut ω)) | m] =ᵐ[P] fun ω ↦ r (X ω) • D ω := by
    refine hc.trans ?_
    filter_upwards [hX.ae_eq_mk, hD.ae_eq_mk] with ω hx hd
    change X ω = X' ω at hx
    change D ω = D' ω at hd
    have he : (fun y ↦ H ((X' ω, D' ω), y)) =
        (fun y ↦ (Prod.mk (X' ω) ⁻¹' s').indicator (fun _ ↦ D' ω) y) := rfl
    change (∫ y, H ((X' ω, D' ω), y) ∂ν) = r (X ω) • D ω
    rw [he, integral_indicator_const (D' ω) (measurable_prodMk_left hs'), ← hx, ← hd]
  rw [show (∫ ω in (fun ω ↦ (X ω, Fut ω)) ⁻¹' s', (0 : E) ∂P) = 0 from integral_zero _ _]
  rw [← integral_indicator ((hXm.prodMk hF) hs')]
  symm
  calc
    _ = ∫ ω, H ((X' ω, D' ω), Fut ω) ∂P := (integral_congr_ae hHideal).symm
    _ = ∫ ω, P[(fun ω ↦ H ((X' ω, D' ω), Fut ω)) | m] ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, r (X ω) • D ω ∂P := integral_congr_ae hC
    _ = 0 := hRZero

end ULA.Convex
