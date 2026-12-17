import UnadjustedLangevin.Convex.RootDrift
import UnadjustedLangevin.Convex.RootMoment

set_option linter.style.header false

/-! # A uniform radial moment bound independent of the original drift budget -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

/-- The larger of the Gibbs moment bound and the fixed point of the drift bound. -/
def rootBudget (d : ℕ) (L : ℝ≥0) (η b : ℝ) : ℝ :=
  let H := rootMaxStep L η
  max ((2 : ℝ) ^ d * Real.exp (rootExponent η + b / 2))
    (rootIncrement d η b H * Real.exp (rootRate η * H) / rootRate η)

/-- The fractional power that reduces both moment and drift constants. -/
def rootPower (M : ℝ) : ℝ := max 2 (Real.log M / 2)

/-- Exponent of the weight used to contract two ULA chains. -/
def rootA (d : ℕ) (L : ℝ≥0) (η b : ℝ) : ℝ :=
  rootExponent η / rootPower (rootBudget d L η b)

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- One common bound controls the squared weights of the Gibbs law, its ULA
iterates and any invariant law. After time 10/(3a²) the first moment from a
prescribed point contracts by 1/48 with additive term 15/2. -/
theorem ula_root_setup (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (hm : IsMinOn U univ c) (η b : ℝ) (hη : 0 < η) (hb : 0 ≤ b)
    (htail : ∀ x, η * ‖x - c‖ - b ≤ U x - U c) :
    let d := Module.finrank ℝ E
    let a := rootA d L η b
    let H := rootMaxStep L η
    let V := fun x ↦ harrisLyapunov a (x - c)
    0 < a ∧ 0 < H ∧ H ≤ 1 / 2 ∧ H * (L : ℝ) ≤ 1 ∧
      (∫⁻ x, ENNReal.ofReal (V x ^ 2) ∂gibbsMeasure U) ≤ ENNReal.ofReal (Real.exp 4) ∧
      ∀ h, 0 < h → h ≤ H →
        (∀ n : ℕ, (10 / 3) / a ^ 2 ≤ (n : ℝ) * h → ∀ x,
          let μ := (ulaLawStep U h)^[n] (Measure.dirac x)
          Integrable V μ ∧ (∫ z, V z ∂μ) ≤ V x / 48 + 15 / 2) ∧
        (∀ n : ℕ, (∫⁻ x, ENNReal.ofReal (V x ^ 2)
          ∂((ulaLawStep U h)^[n] (gibbsMeasure U))) ≤ ENNReal.ofReal (Real.exp 4)) ∧
        (∀ ν : ProbabilityMeasure E, ulaLawStep U h (ν : Measure E) = (ν : Measure E) →
          (∫⁻ x, ENNReal.ofReal (V x ^ 2) ∂(ν : Measure E)) ≤ ENNReal.ofReal (Real.exp 4)) ∧
        (∃ ν : ProbabilityMeasure E, ulaLawStep U h (ν : Measure E) = (ν : Measure E)) := by
  intro d a H V
  let u := rootExponent η
  let k := rootRate η
  let B := rootIncrement d η b H
  let M := rootBudget d L η b
  let K := rootPower M
  let T (x : E) := harrisLyapunov u (x - c)
  have hu : 0 < u := by unfold u rootExponent; positivity
  have hG : (2 : ℝ) ^ d * Real.exp (u + b / 2) ≤ M := le_max_left _ _
  have hB : B * Real.exp (k * H) / k ≤ M := le_max_right _ _
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hG
  have hK : 2 ≤ K := le_max_left _ _
  have hK₀ : 0 < K := by linarith only [hK]
  have hlog : M ≤ Real.exp (2 * K) := by
    apply (Real.log_le_iff_le_exp hM).mp
    linarith only [show Real.log M / 2 ≤ K from le_max_right _ _]
  have ha : 0 < a := div_pos hu hK₀
  have hH : 0 < H := by unfold H rootMaxStep rootExponent; positivity
  have hHL : H * (L : ℝ) ≤ 1 := by
    have hh : H ≤ 1 / (4 * (L : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [(le_div_iff₀ (by positivity : 0 < 4 * (L : ℝ))).mp hh]
  obtain ⟨hk, hinc, hD⟩ := ula_root_radial_drift U L hconv hU hLip c
    (fun x ↦ hm (mem_univ x)) η b hη hb htail
  change 0 < k at hk
  change 0 ≤ B at hinc
  have hT : Continuous T := by unfold T harrisLyapunov harrisRadius; fun_prop
  have hT₀ : 0 ≤ T := fun _ ↦ Real.exp_nonneg _
  obtain ⟨hTG, hGibbs⟩ := convex_gibbs_radial_moment_le_of_linear_tail U hU hconv hZ
    c η b u hu.le (by unfold u rootExponent; linarith only [hη]) htail
  have hπ : (∫⁻ x, ENNReal.ofReal (T x) ∂gibbsMeasure U) ≤ ENNReal.ofReal M := by
    change Integrable T (gibbsMeasure U) at hTG
    rw [← ofReal_integral_eq_lintegral_ofReal hTG (ae_of_all _ hT₀)]
    exact ENNReal.ofReal_le_ofReal (hGibbs.trans hG)
  have := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  refine ⟨ha, hH, min_le_left _ _, hHL,
    ula_root_moment (gibbsMeasure U) c u K M hK hM hlog hπ, ?_⟩
  intro h hh hle
  have hBudget : h * B / (1 - Real.exp (-k * h)) ≤ M :=
    (ula_uniform_drift_budget hk hinc hh hle).trans hB
  have hlt : Real.exp (-k * h) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith only [mul_pos hk hh])
  have hfixed : Real.exp (-k * h) * M + h * B ≤ M := by
    linarith only [(div_le_iff₀ (sub_pos.mpr hlt)).mp hBudget]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n ht x μ
    have htime : 4 * K ≤ k * ((n : ℝ) * h) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hk.le)
      have heq : k * ((10 / 3) / a ^ 2) = 2 * K ^ 2 := by
        change rootRate η * ((10 / 3) / (u / K) ^ 2) = _
        unfold rootRate u rootExponent
        field_simp
        ring
      rw [heq]
      nlinarith only [hK, mul_le_mul_of_nonneg_left hK hK₀.le]
    have : IsProbabilityMeasure μ :=
      ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac x) n
    apply ula_root_drift μ c u K M hK hM hlog k _ htime x
    exact (ula_iterate_radial_moment_le_exp U L hLip T hT hT₀ k B h H hk hinc hh hle
      (hD h hh hle) (Measure.dirac x) (T x) (hT₀ x) (by rw [lintegral_dirac]) n).trans
        (ENNReal.ofReal_le_ofReal (add_le_add le_rfl hB))
  · intro n
    have := ulaLawStep_iterate_isProbability U L hLip h (gibbsMeasure U) n
    apply ula_root_moment _ c u K M hK hM hlog
    exact ulaLawStep_iterate_radial_moment_le U L hLip h T hT hT₀
      (Real.exp (-k * h)) (h * B) M (Real.exp_nonneg _) (mul_nonneg hh.le hinc)
      hM.le hfixed (hD h hh hle) _ hπ n
  · intro ν hInv
    apply ula_root_moment (ν : Measure E) c u K M hK hM hlog
    exact (ula_invariant_radial_moment_le U L hLip h T hT hT₀ (Real.exp (-k * h))
      (h * B) (Real.exp_nonneg _) hlt (mul_nonneg hh.le hinc) (hD h hh hle)
      ν hInv).trans (ENNReal.ofReal_le_ofReal hBudget)
  · have hTnorm (x : E) : u * ‖x - c‖ ≤ T x := by
      have hr := mul_le_mul_of_nonneg_left (norm_le_harrisRadius (x - c)) hu.le
      unfold T harrisLyapunov
      linarith only [hr, Real.add_one_le_exp (u * harrisRadius (x - c))]
    obtain ⟨ν, hν, _⟩ := ula_exists_invariant_of_radial_drift U L hLip h
      ⟨gibbsMeasure U, inferInstance⟩ c T hT u M hu hM.le hTnorm
      (Real.exp (-k * h)) (h * B) (Real.exp_nonneg _) (mul_nonneg hh.le hinc)
      hfixed (hD h hh hle) hπ
    exact ⟨ν, hν⟩

end ULA.Convex
