import UnadjustedLangevin.Convex.RootMixing

set_option linter.style.header false

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The larger of the initial smoothed radius and the target second-moment bound. -/
def coldOrbitRadius (a : ℝ) (c x : E) := max (2 / a) (harrisRadius (x - c))

/-- The common radial estimate can be applied to a point mass from time zero
by increasing its initial budget and taking a correspondingly smaller exponent. -/
theorem convex_ula_cold_orbit (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U))
    (c : E) (hm : IsMinOn U univ c) (η b : ℝ) (hη : 0 < η) (hb : 0 ≤ b)
    (htail : ∀ y, η * ‖y - c‖ - b ≤ U y - U c) (x : E)
    {h : ℝ} (hh : 0 < h) (hle : h ≤ rootMaxStep L η) (n : ℕ) :
    (∫ z, ‖z - c‖ ^ 2 ∂((ulaLawStep U h)^[n] (Measure.dirac x))) ≤
      coldOrbitRadius (rootA d L η b) c x ^ 2 := by
  let H := rootMaxStep L η
  let u := rootExponent η
  let k := rootRate η
  let B := rootIncrement d η b H
  let T (z : E) := harrisLyapunov u (z - c)
  let M := max (rootBudget d L η b) (T x)
  let K := max (rootPower (rootBudget d L η b)) (u * harrisRadius (x - c) / 2)
  have hu : 0 < u := by unfold u rootExponent; positivity
  have hB : B * Real.exp (k * H) / k ≤ M := le_max_of_le_left (le_max_right _ _)
  have hM : 0 < M := lt_of_lt_of_le (Real.exp_pos _) (show T x ≤ M from le_max_right _ _)
  have hK : 2 ≤ K := le_max_of_le_left (le_max_left _ _)
  have hK₀ : 0 < K := by linarith only [hK]
  have hlog : M ≤ Real.exp (2 * K) := by
    apply max_le
    · have hpos : 0 < rootBudget d L η b :=
        lt_of_lt_of_le (by positivity : 0 < (2:ℝ)^d * Real.exp (u + b/2)) (le_max_left _ _)
      apply (Real.log_le_iff_le_exp hpos).mp
      have hl : Real.log (rootBudget d L η b) / 2 ≤ K := le_max_of_le_left (le_max_right _ _)
      linarith
    · exact Real.exp_le_exp.mpr (by
        linarith only [show u * harrisRadius (x - c) / 2 ≤ K from le_max_right _ _])
  obtain ⟨hk, hinc, hD⟩ := ula_root_radial_drift U L hconv hU hLip c
    (fun x ↦ hm (mem_univ x)) η b hη hb htail
  rw [finrank_euclideanSpace_fin] at hinc hD
  change 0 < k at hk
  change 0 ≤ B at hinc
  have hT : Continuous T := by unfold T harrisLyapunov harrisRadius; fun_prop
  have hT₀ : 0 ≤ T := fun _ ↦ Real.exp_nonneg _
  have hBudget : h * B / (1 - Real.exp (-k * h)) ≤ M :=
    (ula_uniform_drift_budget hk hinc hh hle).trans hB
  have hlt : Real.exp (-k * h) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith only [mul_pos hk hh])
  have hfixed : Real.exp (-k * h) * M + h * B ≤ M := by
    linarith only [(div_le_iff₀ (sub_pos.mpr hlt)).mp hBudget]
  let μ := (ulaLawStep U h)^[n] (Measure.dirac x)
  have : IsProbabilityMeasure μ := ulaLawStep_iterate_isProbability U L hLip h _ n
  have hmoment := ula_root_moment μ c u K M hK hM hlog
    (ulaLawStep_iterate_radial_moment_le U L hLip h T hT hT₀
      (Real.exp (-k * h)) (h * B) M (Real.exp_nonneg _) (mul_nonneg hh.le hinc)
      hM.le hfixed (hD h hh hle) (Measure.dirac x) (by
        rw [lintegral_dirac]
        exact ENNReal.ofReal_le_ofReal (le_max_right _ _)) n)
  have h₂ := root_second_moment μ c _ _ (div_pos hu hK₀) (Real.exp_nonneg _) hmoment
  have heq : 2 * K / u = coldOrbitRadius (rootA d L η b) c x := by
    unfold K coldOrbitRadius rootA
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr hu.le)]
    change max _ _ = max (2 / (u / _)) _
    congr 1 <;> field_simp
  rw [← heq]
  refine h₂.trans_eq ?_
  rw [Real.exp_neg, mul_assoc 2, inv_mul_cancel₀ (Real.exp_pos 4).ne']
  field_simp
  ring

end ULA.Convex
