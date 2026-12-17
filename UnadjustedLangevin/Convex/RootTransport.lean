import UnadjustedLangevin.Convex.Harris
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false

/-! # Weighted test functions and quadratic transport

A signed test supported on the two Hahn sets controls the total weighted
mass of both residual measures. The common mass stays on the diagonal.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

private theorem root_weighted_residual {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (W : E → ℝ) (hw : Measurable W) (hw₀ : 0 ≤ W)
    (hμ : Integrable W μ) (hν : Integrable W ν) {K : ℝ}
    (htest : ∀ f : E → ℝ, Measurable f → (∀ z, |f z| ≤ W z) →
      (∫ z, f z ∂μ) - (∫ z, f z ∂ν) ≤ K) :
    ∃ σ α β : Measure E, μ = σ + α ∧ ν = σ + β ∧ α.real univ = β.real univ ∧
      Integrable W α ∧ Integrable W β ∧ (∫ z, W z ∂α) + (∫ z, W z ∂β) ≤ K := by
  classical
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  let σ := μ.restrict s + ν.restrict sᶜ
  let α := μ.restrict sᶜ - ν.restrict sᶜ
  let β := ν.restrict s - μ.restrict s
  have ha : α + ν.restrict sᶜ = μ.restrict sᶜ :=
    Measure.sub_add_cancel_of_le hs.ge_on_compl
  have hb : β + μ.restrict s = ν.restrict s :=
    Measure.sub_add_cancel_of_le hs.le_on
  have hμα : μ = σ + α := by
    unfold σ
    rw [add_assoc, add_comm _ α, ha, Measure.restrict_add_restrict_compl hs.measurableSet]
  have hνβ : ν = σ + β := by
    unfold σ
    rw [add_right_comm, add_comm _ β, hb, Measure.restrict_add_restrict_compl hs.measurableSet]
  have hα : Integrable W α := hμ.mono_measure (hμα ▸ Measure.le_add_left le_rfl)
  have hβ : Integrable W β := hν.mono_measure (hνβ ▸ Measure.le_add_left le_rfl)
  refine ⟨σ, α, β, hμα, hνβ, ?_, hα, hβ, ?_⟩
  · have hm : μ.real univ = ν.real univ := by rw [probReal_univ, probReal_univ]
    rw [hμα, hνβ, measureReal_add_apply (μ₁ := σ) (μ₂ := α),
      measureReal_add_apply (μ₁ := σ) (μ₂ := β)] at hm
    exact add_left_cancel hm
  · have test := htest (s.piecewise (-W) W) (hw.neg.piecewise hs.measurableSet hw)
      (fun z ↦ by
        by_cases hz : z ∈ s
        · simp [hz, abs_of_nonneg (hw₀ z)]
        · simp [hz, abs_of_nonneg (hw₀ z)])
    rw [integral_piecewise hs.measurableSet hμ.neg.integrableOn hμ.integrableOn,
      integral_piecewise hs.measurableSet hν.neg.integrableOn hν.integrableOn] at test
    simp only [Pi.neg_apply, integral_neg] at test
    have h₁ := integral_add_measure hα (hν.integrableOn (s := sᶜ))
    have h₂ := integral_add_measure hβ (hμ.integrableOn (s := s))
    rw [ha] at h₁
    rw [hb] at h₂
    linarith only [test, h₁, h₂]

/-- The product coupling of residual subprobabilities is normalized by their
common mass. A zero residual needs only the zero joint measure. -/
private theorem root_residual_coupling {E : Type*} [MeasurableSpace E]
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


variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem root_radial_cost {a : ℝ} (ha : 0 < a) (x : E) :
    2 * ‖x‖ ^ 2 ≤ 13 / a ^ 2 * (1 + harrisLyapunov a x / 32) := by
  let y := Real.exp (a * harrisRadius x / 2)
  have hy : 0 < y := Real.exp_pos _
  have he : (22 : ℝ) / 3 ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith only [Real.exp_one_gt_d9]
  have hlin : a * ‖x‖ ≤ 2 + 3 / 11 * y := by
    have h := Real.add_one_le_exp (a * harrisRadius x / 2 - 2)
    rw [Real.exp_sub] at h
    have h' : y / Real.exp 2 ≤ y / (22 / 3) :=
      div_le_div_of_nonneg_left hy.le (by norm_num) he
    change _ ≤ y / Real.exp 2 at h
    linarith only [h, h', mul_le_mul_of_nonneg_left (norm_le_harrisRadius x) ha.le]
  have hs : 2 * (a * ‖x‖) ^ 2 ≤ 13 * (1 + y ^ 2 / 32) := by
    nlinarith only [pow_le_pow_left₀ (by positivity) hlin 2, sq_nonneg (2 * y - 96 / 11),
      sq_nonneg y]
  have heq : y ^ 2 = harrisLyapunov a x := by
    unfold y harrisLyapunov
    rw [sq, ← Real.exp_add, add_halves]
  rw [heq, mul_pow] at hs
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hs]

private theorem root_transport_cost (ρ : Measure (E × E)) (c : E)
    {a K : ℝ} (ha : 0 < a) (W : E → ℝ) (hw : Measurable W) (hw₀ : 0 ≤ W)
    (hcost : ∀ x, 2 * ‖x - c‖ ^ 2 ≤ 13 / a ^ 2 * W x)
    (hα : Integrable W (ρ.map Prod.fst)) (hβ : Integrable W (ρ.map Prod.snd))
    (hK : (∫ z, W z ∂ρ.map Prod.fst) + (∫ z, W z ∂ρ.map Prod.snd) ≤ K) :
    (∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂ρ) ≤ ENNReal.ofReal (13 * K / a ^ 2) := by
  let F := fun z ↦ ENNReal.ofReal (W z)
  have hF : Measurable F := hw.ennreal_ofReal
  have hC : 0 ≤ 13 / a ^ 2 := by positivity
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal (13 / a ^ 2) * (F p.1 + F p.2) ∂ρ := by
      apply lintegral_mono
      intro p
      dsimp only [F]
      rw [← ENNReal.ofReal_add (hw₀ _) (hw₀ _), ← ENNReal.ofReal_mul hC]
      apply ENNReal.ofReal_le_ofReal
      have hd : ‖p.1 - p.2‖ ≤ ‖p.1 - c‖ + ‖p.2 - c‖ := by
        simpa using norm_sub_le (p.1 - c) (p.2 - c)
      nlinarith only [sq_nonneg (‖p.1 - c‖ - ‖p.2 - c‖), hcost p.1, hcost p.2,
        pow_le_pow_left₀ (norm_nonneg _) hd 2]
    _ = ENNReal.ofReal (13 / a ^ 2) *
          ((∫⁻ z, F z ∂ρ.map Prod.fst) + (∫⁻ z, F z ∂ρ.map Prod.snd)) := by
      rw [lintegral_const_mul _ (f := fun p : E × E ↦ F p.1 + F p.2) (by fun_prop),
        lintegral_add_left (f := fun p : E × E ↦ F p.1) (by fun_prop),
        lintegral_map hF measurable_fst, lintegral_map hF measurable_snd]
    _ ≤ _ := by
      unfold F
      rw [← ofReal_integral_eq_lintegral_ofReal hα (ae_of_all _ hw₀),
        ← ofReal_integral_eq_lintegral_ofReal hβ (ae_of_all _ hw₀),
        ← ENNReal.ofReal_add (integral_nonneg hw₀) (integral_nonneg hw₀),
        ← ENNReal.ofReal_mul hC, ← div_mul_eq_mul_div]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hK hC)

/-- Weighted test convergence controls absolute quadratic Wasserstein distance.
The signed Hahn test uses the entire allowance 1 + V/32 on both residual sets. -/
theorem ula_root_transport (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : E) (a K : ℝ) (ha : 0 < a) (hK : 0 ≤ K)
    (hμ : Integrable (fun z ↦ harrisLyapunov a (z - c)) μ)
    (hν : Integrable (fun z ↦ harrisLyapunov a (z - c)) ν)
    (htest : ∀ f : E → ℝ, Measurable f → (∀ z, |f z| ≤ 1 + harrisLyapunov a (z - c) / 32) →
      (∫ z, f z ∂μ) - (∫ z, f z ∂ν) ≤ K) :
    wasserstein2 μ ν ≤ ENNReal.ofReal (Real.sqrt (13 * K) / a) := by
  let W := fun z : E ↦ 1 + harrisLyapunov a (z - c) / 32
  have hw : Measurable W := by unfold W harrisLyapunov harrisRadius; fun_prop
  have hw₀ : 0 ≤ W := fun z ↦ by change 0 ≤ 1 + _; unfold harrisLyapunov; positivity
  obtain ⟨σ, α, β, hμα, hνβ, heq, hα, hβ, hk⟩ := root_weighted_residual μ ν W hw hw₀
    ((integrable_const _).add (hμ.div_const 32)) ((integrable_const _).add (hν.div_const 32)) htest
  have := isFiniteMeasure_of_le μ (show α ≤ μ from hμα ▸ Measure.le_add_left le_rfl)
  have := isFiniteMeasure_of_le ν (show β ≤ ν from hνβ ▸ Measure.le_add_left le_rfl)
  obtain ⟨ρ, hf, hs⟩ := root_residual_coupling α β heq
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
      ENNReal.ofReal (13 * K / a ^ 2) := by
    have hc := root_transport_cost ρ c (K := K) ha W hw hw₀
      (fun x ↦ root_radial_cost ha (x - c)) (hf.symm ▸ hα) (hs.symm ▸ hβ)
      (by rw [hf, hs]; exact hk)
    dsimp only [γ]
    rw [lintegral_add_measure, lintegral_map (by fun_prop) hd]
    simpa using hc
  rw [show Real.sqrt (13 * K) / a = Real.sqrt (13 * K / a ^ 2) by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]]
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
