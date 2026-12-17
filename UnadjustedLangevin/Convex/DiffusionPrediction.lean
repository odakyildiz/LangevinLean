import UnadjustedLangevin.Convex.DiffusionMarkov
import UnadjustedLangevin.Convex.ReverseConditional

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

/-! # The common forward and backward gradient prediction -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter WassersteinMixing
open scoped NNReal ENNReal Topology

namespace ULA.Convex

section Evaluation

variable {Ω E : Type*} [m₀ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  (P : Measure Ω) (π : Measure E)

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Evaluating a target observable preserves its state measurability. -/
theorem stateEvaluation_adapted
    (Z : Lp E 2 P) (hZ : P.map Z = π) (f : Lp E 2 π) {m : MeasurableSpace Ω}
    (hZm : letI : MeasurableSpace Ω := m₀; AEStronglyMeasurable[m] Z P) :
    letI : MeasurableSpace Ω := m₀
    AEStronglyMeasurable[m]
      (StationaryObservables.evaluation (𝕜 := ℝ) π P Z hZ f) P := by
  letI : MeasurableSpace Ω := m₀
  have hPres : MeasurePreserving Z P π := ⟨(Lp.stronglyMeasurable _).measurable, hZ⟩
  have hf := (Lp.stronglyMeasurable f).comp_measurable hZm.measurable_mk
  apply hf.aestronglyMeasurable.congr
  exact (hZm.ae_eq_mk.fun_comp f).symm.trans (Lp.coeFn_compMeasurePreserving f hPres).symm

omit [SecondCountableTopology E] in
/-- If the conditional prediction depends on the state, it is the compressed
two-time observable evaluated at that state. -/
theorem statePrediction_eq_compression
    (Z W : Lp E 2 P) (hZ : P.map Z = π) (hW : P.map W = π) (f : Lp E 2 π)
    {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (hZm : letI : MeasurableSpace Ω := m₀; AEStronglyMeasurable[m] Z P)
    (hCondition : letI : MeasurableSpace Ω := m₀
      AEStronglyMeasurable[(inferInstance : MeasurableSpace E).comap Z]
      (condExpL2 E ℝ hm (StationaryObservables.evaluation (𝕜 := ℝ) π P W hW f) :
        Lp E 2 P) P) :
    letI : MeasurableSpace Ω := m₀
    (condExpL2 E ℝ hm (StationaryObservables.evaluation (𝕜 := ℝ) π P W hW f) : Lp E 2 P) =
      StationaryObservables.evaluation (𝕜 := ℝ) π P Z hZ
        (ObservableTransition.compression (StationaryObservables.evaluation (𝕜 := ℝ) π P Z hZ)
          (StationaryObservables.evaluation (𝕜 := ℝ) π P W hW) f) := by
  letI : MeasurableSpace Ω := m₀
  let J := StationaryObservables.evaluation (𝕜 := ℝ) (F := E) π P Z hZ
  let V := StationaryObservables.evaluation (𝕜 := ℝ) π P W hW f
  have hPres : MeasurePreserving Z P π := ⟨(Lp.stronglyMeasurable _).measurable, hZ⟩
  obtain ⟨g, hg⟩ := observable_range_of_state_measurable P π Z hPres
    (condExpL2 E ℝ hm V : Lp E 2 P) hCondition
  apply conditional_eq_evaluation_adjoint P J hm V
    (fun f ↦ stateEvaluation_adapted P π Z hZ f hZm) ⟨g, hg⟩

end Evaluation

section Canonical

variable {ι : Type*} [Fintype ι] (U : EuclideanSpace ℝ ι → ℝ)
  [IsProbabilityMeasure (gibbsMeasure U)] [IsProbabilityMeasure (convexBrownianProbability U)]
  (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
  (X : Lp (EuclideanSpace ℝ ι) 2 (convexBrownianProbability U))
  (Y : ℝ → Lp (EuclideanSpace ℝ ι) 2 (convexBrownianProbability U))
  {T : ℝ} (hY : Continuous Y)
  (hEq : ∀ t ∈ Icc 0 T, Y t - X =
    -(∫ s in 0..t, lpDrift (convexBrownianProbability U) (gradient U) hLip (Y s)) +
      convexBrownianNoise U t)
  (hX : X =ᵐ[convexBrownianProbability U] fun ω ↦ ω.1.2)
  (hLaw : ∀ t ∈ Icc 0 T, (convexBrownianProbability U).map (Y t) = gibbsMeasure U)

local notation "P" => convexBrownianProbability U
local notation "π" => gibbsMeasure U
local notation "E" => EuclideanSpace ℝ ι

private theorem evaluation_gradient_eq_drift (hMom : MemLp (fun x : E ↦ x) 2 π)
    (r : ℝ) (hr : r ∈ Icc 0 T) :
    StationaryObservables.evaluation (𝕜 := ℝ) π P (Y r) (hLaw r hr)
      (lpDrift π (gradient U) hLip (hMom.toLp id)) = lpDrift P (gradient U) hLip (Y r) := by
  have hPres : MeasurePreserving (Y r) P π :=
    ⟨(Lp.stronglyMeasurable _).measurable, hLaw r hr⟩
  apply Lp.ext
  have hG := (lpDrift_coe π (gradient U) hLip (hMom.toLp id)).trans
    (hMom.coeFn_toLp.fun_comp (gradient U))
  refine (Lp.coeFn_compMeasurePreserving _ hPres).trans ?_
  exact (hPres.quasiMeasurePreserving.ae_eq_comp hG).trans
    (lpDrift_coe P (gradient U) hLip (Y r)).symm

include hY hEq hX hLaw in
/-- Reversibility and time homogeneity give the same conditional gradient
prediction in either direction, including given the complete actual future. -/
theorem convexGradient_prediction (hMom : MemLp (fun x : E ↦ x) 2 π)
    (hZero : Y 0 = X) (t : ℝ) (ht : 0 ≤ t) (htT : t ≤ T)
    (hSym : (((P).map (fun ω ↦ (X ω, Y t ω))).map Prod.swap =
      (P).map (fun ω ↦ (X ω, Y t ω)))) :
    ∃ p : Lp E 2 π, ∀ a : ℝ≥0, (a : ℝ) + t ≤ T →
      P[(fun ω ↦ gradient U (Y ((a : ℝ) + t) ω)) |
        lpLangevinPast P X (convexBrownianNoise U) (a : ℝ)] =ᵐ[P] (fun ω ↦ p (Y a ω)) ∧
      P[(fun ω ↦ gradient U (Y a ω)) |
        convexStateFuture U Y ⟨(a : ℝ) + t, add_nonneg a.coe_nonneg ht⟩] =ᵐ[P]
          (fun ω ↦ p (Y ((a : ℝ) + t) ω)) := by
  let f := lpDrift π (gradient U) hLip (hMom.toLp id)
  let eval (r : ℝ) (hr : r ∈ Icc 0 T) :=
    StationaryObservables.evaluation (𝕜 := ℝ) (F := E) π P (Y r) (hLaw r hr)
  let J₀ := eval 0 ⟨le_rfl, ht.trans htT⟩
  let Jₜ := eval t ⟨ht, htT⟩
  let p := ObservableTransition.compression J₀ Jₜ f
  have hGrad (r : ℝ) (hr : r ∈ Icc 0 T) :
      (eval r hr f : ConvexBrownianSpace ι → E) =ᵐ[P] fun ω ↦ gradient U (Y r ω) := by
    change (StationaryObservables.evaluation (𝕜 := ℝ) π P (Y r) (hLaw r hr) f :
      ConvexBrownianSpace ι → E) =ᵐ[P] _
    rw [evaluation_gradient_eq_drift U L hLip Y hLaw hMom r hr]
    exact lpDrift_coe P (gradient U) hLip (Y r)
  refine ⟨p, ?_⟩
  intro a hat
  let b : ℝ≥0 := ⟨(a : ℝ) + t, add_nonneg a.coe_nonneg ht⟩
  have ha : (a : ℝ) ∈ Icc 0 T := ⟨a.coe_nonneg, by linarith⟩
  have hb : (b : ℝ) ∈ Icc 0 T := ⟨b.coe_nonneg, hat⟩
  let Jₐ := eval a ha
  let Jᵦ := eval b hb
  have hPair : (P).map (fun ω ↦ (Y a ω, Y b ω)) = (P).map (fun ω ↦ (Y 0 ω, Y t ω)) := by
    change (P).map (fun ω ↦ (Y a ω, Y ((a : ℝ) + t) ω)) = _
    simpa only [NNReal.coe_zero, zero_add] using
      (convexDiffusion_pair_law U L hLip X Y hY hEq hX hLaw a 0 t ht hat
        (by simpa only [NNReal.coe_zero, zero_add] using htT))
  have hPairReverse : (P).map (fun ω ↦ (Y b ω, Y a ω)) =
      (P).map (fun ω ↦ (Y 0 ω, Y t ω)) := by
    have hs : (((P).map (fun ω ↦ (Y 0 ω, Y t ω))).map Prod.swap =
        (P).map (fun ω ↦ (Y 0 ω, Y t ω))) := by simpa only [hZero] using hSym
    rw [← hs, ← hPair, Measure.map_map measurable_swap (by fun_prop)]
    rfl
  have hComp : ObservableTransition.compression Jₐ Jᵦ =
      ObservableTransition.compression J₀ Jₜ :=
    StationaryObservables.compression_eq_of_pair_law π P P (Y a) (Y b) (Y 0) (Y t)
      (hLaw _ ha) (hLaw _ hb) (hLaw _ ⟨le_rfl, ht.trans htT⟩) (hLaw _ ⟨ht, htT⟩) hPair
  have hCompReverse : ObservableTransition.compression Jᵦ Jₐ =
      ObservableTransition.compression J₀ Jₜ :=
    StationaryObservables.compression_eq_of_pair_law π P P (Y b) (Y a) (Y 0) (Y t)
      (hLaw _ hb) (hLaw _ ha) (hLaw _ ⟨le_rfl, ht.trans htT⟩) (hLaw _ ⟨ht, htT⟩) hPairReverse
  let mₐ := lpLangevinPast P X (convexBrownianNoise U) (a : ℝ)
  let mᵦ := @lpLangevinPast (ConvexBrownianSpace ι) E Prod.instMeasurableSpace _ _ P
    X (convexBrownianNoise U) (b : ℝ)
  let mc := (inferInstance : MeasurableSpace E).comap (Y b)
  let mf := convexStateFuture U Y b
  letI : MeasurableSpace (ConvexBrownianSpace ι) := Prod.instMeasurableSpace
  have hmₐ := lpLangevinPast_le P X (convexBrownianNoise U) (a : ℝ)
  have hmᵦ := lpLangevinPast_le P X (convexBrownianNoise U) (b : ℝ)
  have hmC : mc ≤ (inferInstance : MeasurableSpace (ConvexBrownianSpace ι)) :=
    (Lp.stronglyMeasurable (Y b)).measurable.comap_le
  have hAdaptₐ := convexDiffusion_adapted U L hLip X Y hY hEq a.coe_nonneg le_rfl ha.2
  have hAdaptᵦ := convexDiffusion_adapted U L hLip X Y hY hEq b.coe_nonneg le_rfl hb.2
  have hAdaptₐᵦ := convexDiffusion_adapted U L hLip X Y hY hEq a.coe_nonneg
    (show (a : ℝ) ≤ (b : ℝ) by exact le_add_of_nonneg_right ht) hb.2
  have hAdaptC : AEStronglyMeasurable[mc] (Y b) P :=
    (measurable_iff_comap_le.mpr le_rfl :
      Measurable[mc] (Y b : ConvexBrownianSpace ι → E)).stronglyMeasurable.aestronglyMeasurable
  have hUsing : (condExpL2 E ℝ hmₐ (Jᵦ f) : Lp E 2 P) = Jₐ p := by
    have hz := convexGradient_conditional_state_measurable U L hLip X Y hY hEq hX a t ht hat
    change AEStronglyMeasurable[(inferInstance : MeasurableSpace E).comap (Y a)]
      (condExpL2 E ℝ hmₐ (lpDrift P (gradient U) hLip (Y b)) : Lp E 2 P) P at hz
    rw [← evaluation_gradient_eq_drift U L hLip Y hLaw hMom _ hb] at hz
    change AEStronglyMeasurable[(inferInstance : MeasurableSpace E).comap (Y a)]
      (condExpL2 E ℝ hmₐ (Jᵦ f) : Lp E 2 P) P at hz
    have hc := statePrediction_eq_compression P π (Y a) (Y b) (hLaw _ ha) (hLaw _ hb)
      f hmₐ hAdaptₐ hz
    change (condExpL2 E ℝ hmₐ (Jᵦ f) : Lp E 2 P) = Jₐ (ObservableTransition.compression Jₐ Jᵦ f) at hc
    exact hc.trans (by rw [hComp])
  have hUsingReverse : (condExpL2 E ℝ hmC (Jₐ f) : Lp E 2 P) = Jᵦ p := by
    have hc := statePrediction_eq_compression P π (Y b) (Y a) (hLaw _ hb) (hLaw _ ha)
      f hmC hAdaptC (aestronglyMeasurable_condExpL2 _ _)
    change (condExpL2 E ℝ hmC (Jₐ f) : Lp E 2 P) = Jᵦ (ObservableTransition.compression Jᵦ Jₐ f) at hc
    exact hc.trans (by rw [hCompReverse])
  have hForward :
      P[(fun ω ↦ gradient U (Y b ω)) | mₐ] =ᵐ[P] (fun ω ↦ p (Y a ω)) := by
    refine (condExp_congr_ae (hGrad b hb).symm).trans ?_
    have he := (Lp.memLp (Jᵦ f)).condExpL2_ae_eq_condExp (𝕜 := ℝ) hmₐ
    have hLift : (Lp.memLp (Jᵦ f)).toLp (Jᵦ f) = Jᵦ f :=
      Lp.ext (MemLp.coeFn_toLp (Lp.memLp (Jᵦ f)))
    rw [hLift, hUsing] at he
    exact he.symm.trans (Lp.coeFn_compMeasurePreserving p
      (⟨(Lp.stronglyMeasurable _).measurable, hLaw _ ha⟩ : MeasurePreserving (Y a) P π))
  have hBackwardC :
      P[(fun ω ↦ gradient U (Y a ω)) | mc] =ᵐ[P] (fun ω ↦ p (Y b ω)) := by
    refine (condExp_congr_ae (hGrad a ha).symm).trans ?_
    have he := (Lp.memLp (Jₐ f)).condExpL2_ae_eq_condExp (𝕜 := ℝ) hmC
    have hLift : (Lp.memLp (Jₐ f)).toLp (Jₐ f) = Jₐ f :=
      Lp.ext (MemLp.coeFn_toLp (Lp.memLp (Jₐ f)))
    rw [hLift, hUsingReverse] at he
    exact he.symm.trans (Lp.coeFn_compMeasurePreserving p
      (⟨(Lp.stronglyMeasurable _).measurable, hLaw _ hb⟩ : MeasurePreserving (Y b) P π))
  have hIntegrableGrad : Integrable (fun ω ↦ gradient U (Y a ω)) P :=
    ((Lp.memLp (Jₐ f)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).congr (hGrad a ha)
  have hPred (m : MeasurableSpace (ConvexBrownianSpace ι)) (hM : AEStronglyMeasurable[m] (Y b) P) :
      AEStronglyMeasurable[m] (fun ω ↦ p (Y b ω)) P :=
    ((Lp.stronglyMeasurable p).comp_measurable hM.measurable_mk).aestronglyMeasurable.congr
      (hM.ae_eq_mk.fun_comp p).symm
  have hIntegrablePred : Integrable (fun ω ↦ p (Y b ω)) P := by
    apply ((Lp.memLp (Jᵦ p)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).congr
    exact Lp.coeFn_compMeasurePreserving p
      (⟨(Lp.stronglyMeasurable _).measurable, hLaw _ hb⟩ : MeasurePreserving (Y b) P π)
  let D (ω : ConvexBrownianSpace ι) := gradient U (Y a ω) - p (Y b ω)
  have hIntD : Integrable D P := hIntegrableGrad.sub hIntegrablePred
  have hPredC := condExp_of_aestronglyMeasurable' hmC (hPred mc hAdaptC) hIntegrablePred
  have hCenter : P[D | mc] =ᵐ[P] 0 := by
    refine (condExp_sub hIntegrableGrad hIntegrablePred mc).trans ?_
    filter_upwards [hBackwardC, hPredC] with ω h₁ h₂
    change P[(fun ω ↦ gradient U (Y a ω)) | mc] ω -
      P[(fun ω ↦ p (Y b ω)) | mc] ω = 0
    rw [h₁, h₂, sub_self]
  have hD : AEStronglyMeasurable[mᵦ] D P :=
    ((hLip.continuous.measurable.stronglyMeasurable.comp_measurable
      hAdaptₐᵦ.measurable_mk).aestronglyMeasurable.congr
        (hAdaptₐᵦ.ae_eq_mk.fun_comp (gradient U)).symm).sub (hPred mᵦ hAdaptᵦ)
  have hCenterF : P[D | mf] =ᵐ[P] 0 :=
    condExp_zero_with_independent_input P mᵦ hmᵦ (Y b) D (convexBrownianFuture b)
      (Lp.stronglyMeasurable _).measurable hAdaptᵦ hD (convexBrownianFuture_measurable b)
      (convexBrownianFuture_independent_past U X hX b) hIntD hCenter
  have hAdaptF : AEStronglyMeasurable[mf] (Y b) P := hAdaptC.mono le_sup_left
  have hPredF := condExp_of_aestronglyMeasurable' (convexStateFuture_le U Y b)
    (hPred mf hAdaptF) hIntegrablePred
  refine ⟨?_, ?_⟩
  · exact hForward
  · have hd := (condExp_sub hIntegrableGrad hIntegrablePred mf).symm.trans hCenterF
    filter_upwards [hd, hPredF] with ω h₁ h₂
    change P[(fun ω ↦ gradient U (Y a ω)) | mf] ω -
      P[(fun ω ↦ p (Y b ω)) | mf] ω = 0 at h₁
    exact (sub_eq_zero.mp h₁).trans h₂

end Canonical

end ULA.Convex
