import UnadjustedLangevin.Coupling
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false

/-! # Converting overlap into a quadratic transport bound

The common part of two laws is coupled on the diagonal. The remaining
mass travels at most the diameter of a ball, up to the two tail errors.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

/-- For probability laws within t in one-sided total variation, split off their
common part. Both residual measures have the same mass and this mass is at most t. -/
theorem measure_overlap_decomposition {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ}
    (htv : ∀ A, MeasurableSet A → μ.real A ≤ ν.real A + t) :
    ∃ σ α β : Measure E, μ = σ + α ∧ ν = σ + β ∧
      α.real univ = β.real univ ∧ α.real univ ≤ t := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  let σ := μ.restrict s + ν.restrict sᶜ
  let α := μ.restrict sᶜ - ν.restrict sᶜ
  let β := ν.restrict s - μ.restrict s
  have ha : α + ν.restrict sᶜ = μ.restrict sᶜ :=
    Measure.sub_add_cancel_of_le hs.ge_on_compl
  have hb : β + μ.restrict s = ν.restrict s :=
    Measure.sub_add_cancel_of_le hs.le_on
  have hμ : μ = σ + α := by
    unfold σ
    rw [add_assoc, add_comm _ α, ha, Measure.restrict_add_restrict_compl hs.measurableSet]
  have hν : ν = σ + β := by
    unfold σ
    rw [add_right_comm, add_comm _ β, hb, Measure.restrict_add_restrict_compl hs.measurableSet]
  refine ⟨σ, α, β, hμ, hν, ?_, ?_⟩
  · have hm : μ.real univ = ν.real univ := by rw [probReal_univ, probReal_univ]
    rw [hμ, hν, measureReal_add_apply (μ₁ := σ) (μ₂ := α),
      measureReal_add_apply (μ₁ := σ) (μ₂ := β)] at hm
    exact add_left_cancel hm
  · have hmass := congrArg (fun m : Measure E ↦ m.real univ) ha
    rw [measureReal_add_apply, measureReal_restrict_apply_univ,
      measureReal_restrict_apply_univ] at hmass
    linarith only [hmass, htv _ hs.measurableSet.compl]

/-- The product coupling of residual subprobabilities is normalized by their
common mass. A zero residual needs only the zero joint measure. -/
private theorem residual_coupling {E : Type*} [MeasurableSpace E]
    (α β : Measure E) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (heq : α.real univ = β.real univ) :
    ∃ ρ : Measure (E × E), ρ.map Prod.fst = α ∧ ρ.map Prod.snd = β := by
  have hm : α univ = β univ :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp heq
  by_cases h0 : α univ = 0
  · have hα := Measure.measure_univ_eq_zero.mp h0
    have hβ := Measure.measure_univ_eq_zero.mp (hm.symm.trans h0)
    exact ⟨0, by simp [hα], by simp [hβ]⟩
  refine ⟨(α univ)⁻¹ • α.prod β, ?_, ?_⟩
  · rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, ← hm,
      smul_smul, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_smul]
  · rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod,
      smul_smul, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_smul]

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

omit [BorelSpace E] [SecondCountableTopology E] in
private theorem residual_moment_le (μ α : Measure E) [IsFiniteMeasure α] (c : E)
    {t R b : ℝ} (hle : α ≤ μ) (hm : α.real univ ≤ t)
    (hμ : (∫⁻ x, ENNReal.ofReal (max (‖x - c‖ ^ 2 - R ^ 2) 0) ∂μ) ≤ ENNReal.ofReal b)
    (hb : 0 ≤ b) :
    (∫⁻ x, ENNReal.ofReal (‖x - c‖ ^ 2) ∂α) ≤ ENNReal.ofReal (R ^ 2 * t + b) := by
  have ht : 0 ≤ t := measureReal_nonneg.trans hm
  have hu : α univ ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top α univ)]
    exact ENNReal.ofReal_le_ofReal hm
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (R ^ 2) +
          ENNReal.ofReal (max (‖x - c‖ ^ 2 - R ^ 2) 0) ∂α := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.ofReal_add (sq_nonneg _) (le_max_right _ _)]
      apply ENNReal.ofReal_le_ofReal
      linarith only [le_max_left (‖x - c‖ ^ 2 - R ^ 2) 0]
    _ ≤ _ := by
      rw [lintegral_add_left measurable_const, lintegral_const,
        ENNReal.ofReal_add (by positivity) hb, ENNReal.ofReal_mul (sq_nonneg _)]
      exact add_le_add (mul_le_mul_right hu _) ((lintegral_mono' hle le_rfl).trans hμ)

omit [SecondCountableTopology E] in
private theorem residual_transport_cost (α β : Measure E) (ρ : Measure (E × E))
    (c : E) (hf : ρ.map Prod.fst = α) (hs : ρ.map Prod.snd = β)
    {B : ℝ} (hB : 0 ≤ B)
    (hα : (∫⁻ x, ENNReal.ofReal (‖x - c‖ ^ 2) ∂α) ≤ ENNReal.ofReal B)
    (hβ : (∫⁻ x, ENNReal.ofReal (‖x - c‖ ^ 2) ∂β) ≤ ENNReal.ofReal B) :
    (∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂ρ) ≤ ENNReal.ofReal (4 * B) := by
  let f := fun x : E ↦ ENNReal.ofReal (‖x - c‖ ^ 2)
  have hm : Measurable f := by unfold f; fun_prop
  have hl : (∫⁻ p, f p.1 ∂ρ) ≤ ENNReal.ofReal B := by
    rw [← lintegral_map hm measurable_fst, hf]
    exact hα
  have hr : (∫⁻ p, f p.2 ∂ρ) ≤ ENNReal.ofReal B := by
    rw [← lintegral_map hm measurable_snd, hs]
    exact hβ
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal 2 * (f p.1 + f p.2) ∂ρ := by
      apply lintegral_mono
      intro p
      dsimp only [f]
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply ENNReal.ofReal_le_ofReal
      have hd : ‖p.1 - p.2‖ ≤ ‖p.1 - c‖ + ‖p.2 - c‖ := by
        simpa using norm_sub_le (p.1 - c) (p.2 - c)
      nlinarith only [sq_nonneg (‖p.1 - c‖ - ‖p.2 - c‖),
        pow_le_pow_left₀ (norm_nonneg _) hd 2]
    _ = ENNReal.ofReal 2 * ((∫⁻ p, f p.1 ∂ρ) + (∫⁻ p, f p.2 ∂ρ)) := by
      rw [lintegral_const_mul _ (f := fun p : E × E ↦ f p.1 + f p.2) (by fun_prop),
        lintegral_add_left (f := fun p : E × E ↦ f p.1) (by fun_prop)]
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal B + ENNReal.ofReal B) :=
      mul_le_mul_right (add_le_add hl hr) _
    _ = _ := by
      rw [← ENNReal.ofReal_add hB hB, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

/-- One-sided total variation at most t and two tail moment bounds yield
an absolute W₂ estimate. No regularity of either probability density is needed. -/
theorem wasserstein2_le_of_overlap (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c : E) {t R b : ℝ}
    (htv : ∀ A, MeasurableSet A → μ.real A ≤ ν.real A + t)
    (hμ : (∫⁻ x, ENNReal.ofReal (max (‖x - c‖ ^ 2 - R ^ 2) 0) ∂μ) ≤ ENNReal.ofReal b)
    (hν : (∫⁻ x, ENNReal.ofReal (max (‖x - c‖ ^ 2 - R ^ 2) 0) ∂ν) ≤ ENNReal.ofReal b)
    (hb : 0 ≤ b) :
    wasserstein2 μ ν ≤ ENNReal.ofReal (Real.sqrt (4 * (R ^ 2 * t + b))) := by
  obtain ⟨σ, α, β, hμα, hνβ, heq, hm⟩ := measure_overlap_decomposition μ ν htv
  have ha : α ≤ μ := hμα ▸ Measure.le_add_left le_rfl
  have hb' : β ≤ ν := hνβ ▸ Measure.le_add_left le_rfl
  have := isFiniteMeasure_of_le μ ha
  have := isFiniteMeasure_of_le ν hb'
  have ht : 0 ≤ t := measureReal_nonneg.trans hm
  have hα := residual_moment_le μ α c ha hm hμ hb
  have hβ := residual_moment_le ν β c hb' (heq.ge.trans hm) hν hb
  obtain ⟨ρ, hf, hs⟩ := residual_coupling α β heq
  have hd : Measurable (fun x : E ↦ (x, x)) := measurable_id.prodMk measurable_id
  let γ : Coupling μ ν := {
    joint := σ.map (fun x ↦ (x, x)) + ρ
    fst := by
      rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hd, hf]
      exact (congrArg (· + α) Measure.map_id').trans hμα.symm
    snd := by
      rw [Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd hd, hs]
      exact (congrArg (· + β) Measure.map_id').trans hνβ.symm }
  have hcost : (∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂γ.joint) ≤
      ENNReal.ofReal (4 * (R ^ 2 * t + b)) := by
    dsimp only [γ]
    rw [lintegral_add_measure, lintegral_map (by fun_prop) hd]
    simpa using residual_transport_cost α β ρ c hf hs (by positivity) hα hβ
  apply (wasserstein2_le_couplingCost γ).trans
  unfold couplingCost
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (by fun_prop),
    Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (show 0 ≤ (1 / 2 : ℝ) by norm_num)]
  norm_num only [ENNReal.toReal_ofNat]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  convert hcost using 2
  ext p
  rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

end ULA.Convex
