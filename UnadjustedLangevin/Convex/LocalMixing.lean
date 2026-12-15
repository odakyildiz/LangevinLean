import UnadjustedLangevin.Convex.IterationComplexity
import UnadjustedLangevin.Convex.MeasureOverlap

set_option linter.style.header false

/-! # From oscillation on a ball to mixing of laws with exponential tails

All probabilities refer to the original ULA process. Truncation is used
only to estimate integrals, and leaves the transition unchanged. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Disintegrate the probability of an endpoint event over the starting law. -/
theorem ula_iterate_event_integral (U : E → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (h : ℝ) (n : ℕ) {A : Set E} (hA : MeasurableSet A) :
    let f := fun x ↦ ((ulaLawStep U h)^[n] (Measure.dirac x)).real A
    Measurable f ∧ ∀ μ : Measure E, IsProbabilityMeasure μ →
      ((ulaLawStep U h)^[n] μ).real A = ∫ x, f x ∂μ := by
  let F : E × (ℕ → E) → E := fun p ↦ synchronousPosition U h p.1 p.2 n
  let B := F ⁻¹' A
  have hm : Measurable F := synchronousPosition_measurable U L hLip h n
  have hB : MeasurableSet B := hm hA
  have he (x : E) : ((ulaLawStep U h)^[n] (Measure.dirac x)).real A =
      (synchronousGaussian (H := E) (Prod.mk x ⁻¹' B)).toReal := by
    have hmx : Measurable (fun w ↦ synchronousPosition U h x w n) :=
      hm.comp (measurable_const.prodMk measurable_id)
    rw [measureReal_def, ← synchronousPosition_map_dirac U L hLip, Measure.map_apply hmx hA]
    rfl
  have hF := measurable_measure_prodMk_left (ν := synchronousGaussian) hB
  dsimp only
  simp_rw [he]
  refine ⟨hF.ennreal_toReal, ?_⟩
  intro μ hμ
  rw [measureReal_def, ← synchronousPosition_map U L hLip, Measure.map_apply hm hA,
    Measure.prod_apply hB, integral_toReal hF.aemeasurable (ae_of_all _ fun _ ↦
      measure_lt_top _ _)]

omit [Fintype ι] in
/-- A common part cancels exactly. On the two residual measures the difference
costs the local oscillation times their common mass plus the two tail integrals. -/
theorem residual_oscillation_bound (μ ν σ α β : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (eμ : μ = σ + α) (eν : ν = σ + β)
    (hem : α.real univ = β.real univ) {t b : ℝ} (ht : α.real univ ≤ t)
    (f g : E → ℝ) (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1)
    (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x) (hb : 0 ≤ b)
    (hμ : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal b)
    (hν : (∫⁻ x, ENNReal.ofReal (g x) ∂ν) ≤ ENNReal.ofReal b)
    (hdiff : ∀ x y, f x ≤ f y + 7 / 8 + g x + g y) :
    (∫ x, f x ∂μ) ≤ (∫ x, f x ∂ν) + (7 / 8 * t + 2 * b) := by
  have hα : α ≤ μ := eμ.symm ▸ Measure.le_add_left le_rfl
  have hβ : β ≤ ν := eν.symm ▸ Measure.le_add_left le_rfl
  have hσ : σ ≤ μ := eμ.symm ▸ Measure.le_add_right le_rfl
  have := isFiniteMeasure_of_le _ hα
  have := isFiniteMeasure_of_le _ hβ
  have := isFiniteMeasure_of_le _ hσ
  have hfi (ρ : Measure E) [IsFiniteMeasure ρ] : Integrable f ρ :=
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ x)]; exact hf₁ x)
  have hgi (ρ : Measure E) (hρ : (∫⁻ x, ENNReal.ofReal (g x) ∂ρ) ≤ ENNReal.ofReal b) :
      Integrable g ρ ∧ (∫ x, g x ∂ρ) ≤ b := by
    have hi : Integrable g ρ := ⟨hg.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hg₀)).2 (hρ.trans_lt ENNReal.ofReal_lt_top)⟩
    refine ⟨hi, (ENNReal.ofReal_le_ofReal_iff hb).mp ?_⟩
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hg₀)]
    exact hρ
  obtain ⟨hga, hga'⟩ := hgi α ((lintegral_mono' hα (fun _ ↦ le_rfl)).trans hμ)
  obtain ⟨hgb, hgb'⟩ := hgi β ((lintegral_mono' hβ (fun _ ↦ le_rfl)).trans hν)
  let S := Set.range (fun y ↦ f y + g y)
  let l := sInf S
  have hl : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact add_nonneg (hf₀ y) (hg₀ y)
  have hlo (y : E) : l ≤ f y + g y := csInf_le hl ⟨y, rfl⟩
  have hup (x : E) : f x ≤ (l + 7 / 8) + g x := by
    have ht' : f x - 7 / 8 - g x ≤ l := by
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨y, rfl⟩
      linarith only [hdiff x y]
    linarith only [ht']
  have h₁ := integral_mono (hfi α) ((integrable_const _).add hga) hup
  have h₂ := integral_mono (integrable_const _) ((hfi β).add hgb) hlo
  simp only [Pi.add_apply] at h₁ h₂
  rw [integral_add (integrable_const _) hga, integral_const, smul_eq_mul] at h₁
  rw [integral_add (hfi β) hgb, integral_const, smul_eq_mul, ← hem] at h₂
  change α.real univ * l ≤ (∫ x, f x ∂β) + ∫ x, g x ∂β at h₂
  rw [eμ, eν, integral_add_measure (hfi σ) (hfi α), integral_add_measure (hfi σ) (hfi β)]
  linarith only [h₁, h₂, ht, hga', hgb']

/-- Integrated excess of the squared radius above R². -/
def radialExcess (μ : Measure E) (c : E) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (max (‖x - c‖ ^ 2 - R ^ 2) 0) ∂μ

/-- A block which smooths starts less than 4R apart contracts total variation
up to two radial excess terms. -/
theorem ula_local_oscillation (U : E → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (h : ℝ) (n : ℕ)
    (μ ν σ α β : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (eμ : μ = σ + α) (eν : ν = σ + β)
    (hem : α.real univ = β.real univ) {t b R : ℝ} (ht : α.real univ ≤ t)
    (c : E) (hR : 1 ≤ R) (hb : 0 ≤ b)
    (hμ : radialExcess μ c R ≤ ENNReal.ofReal b)
    (hν : radialExcess ν c R ≤ ENNReal.ofReal b)
    {A : Set E} (hA : MeasurableSet A)
    (hosc : ∀ x y : E, ‖x - y‖ ≤ 4 * R →
      ((ulaLawStep U h)^[n] (Measure.dirac x)).real A ≤
        ((ulaLawStep U h)^[n] (Measure.dirac y)).real A + 7 / 8) :
    ((ulaLawStep U h)^[n] μ).real A ≤ ((ulaLawStep U h)^[n] ν).real A +
      (7 / 8 * t + 2 * b) := by
  let f := fun x ↦ ((ulaLawStep U h)^[n] (Measure.dirac x)).real A
  let g := fun x ↦ max (‖x - c‖ ^ 2 - R ^ 2) 0
  obtain ⟨hf, he⟩ := ula_iterate_event_integral U L hLip h n hA
  rw [he μ inferInstance, he ν inferInstance]
  have hf₁ (x : E) : f x ≤ 1 := by
    have := ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac x) n
    exact measureReal_le_one
  have hf₀ (x : E) : 0 ≤ f x := measureReal_nonneg
  have hg₀ (x : E) : 0 ≤ g x := le_max_right _ _
  refine residual_oscillation_bound μ ν σ α β eμ eν hem ht f g hf hf₀ hf₁
    (by unfold g; fun_prop) hg₀ hb hμ hν ?_
  intro x y
  have hout (z : E) (hz : 2 * R ≤ ‖z - c‖) : 1 ≤ g z := by
    apply le_trans _ (le_max_left _ _)
    nlinarith only [pow_le_pow_left₀ (by linarith : 0 ≤ 2 * R) hz 2, hR]
  by_cases hx : 2 * R ≤ ‖x - c‖
  · linarith only [hf₁ x, hf₀ y, hout x hx, hg₀ y]
  by_cases hy : 2 * R ≤ ‖y - c‖
  · linarith only [hf₁ x, hf₀ y, hout y hy, hg₀ x]
  have hxy : ‖x - y‖ ≤ 4 * R := by
    have htri := norm_sub_le (x - c) (y - c)
    rw [sub_sub_sub_cancel_right] at htri
    linarith
  exact (hosc x y hxy).trans ((le_add_of_nonneg_right (hg₀ x)).trans
    (le_add_of_nonneg_right (hg₀ y)))

/-- Iterate local smoothing. The common part is recomputed for the two laws
after each block, without any assumption on their initial overlap. -/
theorem ula_local_mixing (U : E → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
    (h : ℝ) (n j : ℕ) (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : E) {R b : ℝ} (hR : 1 ≤ R) (hb : 0 ≤ b)
    (hμ : ∀ i, radialExcess ((ulaLawStep U h)^[i] μ) c R ≤ ENNReal.ofReal b)
    (hν : ∀ i, radialExcess ((ulaLawStep U h)^[i] ν) c R ≤ ENNReal.ofReal b)
    (hosc : ∀ A, MeasurableSet A → ∀ x y : E, ‖x - y‖ ≤ 4 * R →
      ((ulaLawStep U h)^[n] (Measure.dirac x)).real A ≤
        ((ulaLawStep U h)^[n] (Measure.dirac y)).real A + 7 / 8) :
    wasserstein2 ((ulaLawStep U h)^[n * j] μ) ((ulaLawStep U h)^[n * j] ν) ≤
      ENNReal.ofReal (Real.sqrt (4 * (R ^ 2 * ((7 / 8) ^ j + 16 * b) + b))) := by
  have htv (k : ℕ) : ∀ A, MeasurableSet A →
      ((ulaLawStep U h)^[n * k] μ).real A ≤
        ((ulaLawStep U h)^[n * k] ν).real A + ((7 / 8) ^ k + 16 * b) := by
    induction k with
    | zero =>
      intro A _
      simp only [Nat.mul_zero, Function.iterate_zero_apply, pow_zero]
      exact (measureReal_le_one (μ := μ)).trans (by
        linarith only [hb, measureReal_nonneg (μ := ν) (s := A)])
    | succ k ih =>
      have := ulaLawStep_iterate_isProbability U L hLip h μ (n * k)
      have := ulaLawStep_iterate_isProbability U L hLip h ν (n * k)
      obtain ⟨σ, α, β, eμ, eν, hem, ht⟩ := measure_overlap_decomposition _ _ ih
      intro A hA
      rw [Nat.mul_succ, add_comm (n * k), Function.iterate_add_apply, Function.iterate_add_apply]
      refine (ula_local_oscillation U L hLip h n _ _ σ α β eμ eν hem ht c hR hb
        (hμ _) (hν _) hA (hosc A hA)).trans_eq ?_
      rw [pow_succ]
      ring
  have := ulaLawStep_iterate_isProbability U L hLip h μ (n * j)
  have := ulaLawStep_iterate_isProbability U L hLip h ν (n * j)
  exact wasserstein2_le_of_overlap _ _ c (htv j) (hμ _) (hν _) hb

end ULA.Convex
