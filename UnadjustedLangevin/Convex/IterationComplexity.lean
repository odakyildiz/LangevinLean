import UnadjustedLangevin.Convex.Unconditional
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

set_option linter.style.header false

/-! # Fixed-step iteration counts from stationary bias and transient estimates -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

/-- Step size for absolute quadratic Wasserstein accuracy `ε` with bias coefficient `B`. -/
def convexUlaAccuracyStep (h₀ B ε : ℝ) : ℝ := min h₀ (ε / (2 * B))

/-- Sufficient gradient evaluations at the accuracy step, with mixing time in physical time. -/
def convexUlaIterationCount (h₀ B T A ε : ℝ) : ℕ :=
  ⌈T * max (1 / h₀) (2 * B / ε) * Real.posLog (2 * A / ε)⌉₊

private theorem reciprocal_accuracyStep {h₀ B ε : ℝ} (hh₀ : 0 < h₀)
    (hB : 0 < B) (hε : 0 < ε) :
    1 / convexUlaAccuracyStep h₀ B ε = max (1 / h₀) (2 * B / ε) := by
  have hratio : 0 < ε / (2 * B) := by positivity
  have hinv : 1 / (ε / (2 * B)) = 2 * B / ε := by field_simp
  rw [← hinv]
  unfold convexUlaAccuracyStep
  by_cases h : h₀ ≤ ε / (2 * B)
  · rw [min_eq_left h, max_eq_left (one_div_le_one_div_of_le hh₀ h)]
  · rw [min_eq_right (le_of_not_ge h),
      max_eq_right (one_div_le_one_div_of_le hratio (le_of_not_ge h))]

private theorem accuracy_error_le {h₀ B T A ε : ℝ} (hh₀ : 0 < h₀) (hB : 0 < B)
    (hT : 0 < T) (hA : 0 ≤ A) (hε : 0 < ε) {n : ℕ}
    (hn : convexUlaIterationCount h₀ B T A ε ≤ n) :
    let h := convexUlaAccuracyStep h₀ B ε
    A * Real.exp (-((n : ℝ) * h / T)) + B * h ≤ ε := by
  let h := convexUlaAccuracyStep h₀ B ε
  have hh : 0 < h := lt_min hh₀ (by positivity)
  have hbias : B * h ≤ ε / 2 := by
    calc
      _ ≤ B * (ε / (2 * B)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le
      _ = ε / 2 := by field_simp
  suffices ht : A * Real.exp (-((n : ℝ) * h / T)) ≤ ε / 2 by
    change A * Real.exp (-((n : ℝ) * h / T)) + B * h ≤ ε
    linarith
  rcases hA.eq_or_lt with hzero | hpos
  · rw [← hzero, zero_mul]
    positivity
  have htime := Nat.ceil_le.mp hn
  change T * max (1 / h₀) (2 * B / ε) * Real.posLog (2 * A / ε) ≤ (n : ℝ) at htime
  rw [← reciprocal_accuracyStep hh₀ hB hε] at htime
  have hlog : Real.log (2 * A / ε) ≤ (n : ℝ) * h / T := by
    apply (le_max_right 0 _).trans
    apply (le_div_iff₀ hT).2
    have heq : T * (1 / h) * Real.posLog (2 * A / ε) * h =
        max 0 (Real.log (2 * A / ε)) * T := by
      unfold Real.posLog
      field_simp
    rw [← heq]
    exact mul_le_mul_of_nonneg_right htime hh.le
  calc
    _ ≤ A * Real.exp (-Real.log (2 * A / ε)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hlog)) hA
    _ = ε / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The step ceiling from the explicit convex Gibbs theorem depends only on `L`. -/
theorem convex_gibbs_ula_max_step_eq (U : E → ℝ) (L : ℝ≥0) (center : E) :
    convexUlaMaxStep L (convexCoercivityRate U L center) =
      min (1 / 2) (1 / (2 * (L : ℝ))) := by
  have hR : 1 ≤ convexCoercivityRadius U L center := by
    unfold convexCoercivityRadius convexNormalizedPartition
    apply le_add_of_nonneg_right
    positivity
  have hη : 0 < convexCoercivityRate U L center := inv_pos.mpr (by linarith)
  have hη₁ : convexCoercivityRate U L center ≤ 1 := inv_le_one_of_one_le₀ hR
  have ha : 0 < 8 * convexUlaRadialExponent (convexCoercivityRate U L center) := by
    unfold convexUlaRadialExponent
    positivity
  have hhalf : 1 / 2 ≤ 1 / (8 * convexUlaRadialExponent (convexCoercivityRate U L center)) := by
    apply (le_div_iff₀ ha).2
    unfold convexUlaRadialExponent
    linarith
  rw [convexUlaMaxStep, ← min_assoc, min_eq_left hhalf]

/-- Last-iterate guarantee for the ordinary ULA kernel from separate finite transport
bounds to its invariant law and from that law to the Gibbs target. -/
theorem convex_ula_iteration_of_bias_and_transient
    (U : E → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
    [IsProbabilityMeasure (gibbsMeasure U)] (μ : ProbabilityMeasure E)
    {h₀ B T A ε : ℝ} (hh₀ : 0 < h₀) (hB : 0 < B) (hT : 0 < T)
    (hA : 0 ≤ A) (hε : 0 < ε)
    (hEst : ∀ h, 0 < h → h ≤ h₀ → ∃ ν : ProbabilityMeasure E,
      ulaLawStep U h (ν : Measure E) = (ν : Measure E) ∧
      wasserstein2 (ν : Measure E) (gibbsMeasure U) ≤ ENNReal.ofReal (B * h) ∧
      ∀ n : ℕ, wasserstein2 ((ulaLawStep U h)^[n] (μ : Measure E)) (ν : Measure E) ≤
        ENNReal.ofReal (A * Real.exp (-((n : ℝ) * h / T)))) :
    ∀ n ≥ convexUlaIterationCount h₀ B T A ε,
      wasserstein2 ((ulaLawStep U (convexUlaAccuracyStep h₀ B ε))^[n] (μ : Measure E))
        (gibbsMeasure U) ≤ ENNReal.ofReal ε := by
  intro n hn
  let h := convexUlaAccuracyStep h₀ B ε
  have hh : 0 < h := lt_min hh₀ (by positivity)
  obtain ⟨ν, _, hb, ht⟩ := hEst h hh (min_le_left _ _)
  have := ulaLawStep_iterate_isProbability U L hLip h (μ : Measure E) n
  apply (WassersteinMixing.wasserstein2_triangle _ (ν : Measure E) _).trans
  apply (add_le_add (ht n) hb).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (accuracy_error_le hh₀ hB hT hA hε hn)

/-- The full count is linear up to logarithms if both time products satisfy the displayed
budget and the initialization prefactor grows at most polynomially. `K`, `p`, `a`, and `k`
are to be uniform over the family of dimensions. -/
theorem convex_ula_iteration_count_le_of_dimension_bounds
    (d p k : ℕ) {h₀ B T A ε K a : ℝ}
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hK : 0 ≤ K)
    (hcap : T / h₀ ≤ K * d * (1 + Real.log (d + 1)) ^ p)
    (hbias : 2 * T * B ≤ K * d * (1 + Real.log (d + 1)) ^ p)
    (hinit : A ≤ a * ((d : ℝ) + 1) ^ k) :
    convexUlaIterationCount h₀ B T A ε ≤
      ⌈(K * d * (1 + Real.log (d + 1)) ^ p / ε) *
        (Real.posLog (2 * a / ε) + k * Real.log (d + 1))⌉₊ := by
  let P := K * d * (1 + Real.log (d + 1)) ^ p
  have hd : 1 ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hlog : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg hd
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hcount : T * max (1 / h₀) (2 * B / ε) ≤ P / ε := by
    rw [mul_max_of_nonneg _ _ hT]
    apply max_le
    · rw [mul_one_div]
      exact hcap.trans ((le_div_iff₀ hε).2 (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hε₁ hP))
    · rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hε.le
      simpa only [P, mul_left_comm T 2 B, mul_assoc] using hbias
  have hamp : 2 * A / ε ≤ (2 * a / ε) * ((d : ℝ) + 1) ^ k := by
    calc
      _ ≤ 2 * (a * ((d : ℝ) + 1) ^ k) / ε := by gcongr
      _ = _ := by ring
  have hinitlog : Real.posLog (2 * A / ε) ≤ Real.posLog (2 * a / ε) + k * Real.log (d + 1) := by
    apply (Real.posLog_le_posLog (by linarith [show 0 ≤ 2 * A / ε by positivity]) hamp).trans
    apply Real.posLog_mul.trans
    rw [Real.posLog_pow, Real.posLog_eq_log (x := (d : ℝ) + 1) (by
      rw [abs_of_nonneg (by positivity)]
      exact hd)]
  apply Nat.ceil_le_ceil
  exact mul_le_mul hcount hinitlog Real.posLog_nonneg (div_nonneg hP hε.le)

/-- Apply Corollary 1 to the actual constants in any instance of the explicit
first-order theorem, preserving both initialization prefactors. -/
theorem ConvexUlaBounds.iteration [Nonempty ι] {U : E → ℝ} {x₀ : E}
    {a c C cBias h₀ : ℝ} (hBounds : ConvexUlaBounds U x₀ a c C cBias h₀)
    (hh₀ : 0 < h₀) (hc : 0 < c) (hC : 0 < C) {ε : ℝ} (hε : 0 < ε) :
      let h := convexUlaAccuracyStep h₀ C ε
      (∀ (x : E) (n : ℕ), convexUlaIterationCount h₀ C c⁻¹ (C * Real.exp (a * ‖x - x₀‖)) ε ≤ n →
        wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≠ ⊤ ∧
        wasserstein2Real ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤ ε) ∧
      (∀ μ : ProbabilityMeasure E,
        Integrable (fun x ↦ harrisLyapunov a (x - x₀) ^ 2) (μ : Measure E) →
        ∀ n ≥ convexUlaIterationCount h₀ C c⁻¹
          (C * Real.sqrt (1 + ∫ x, harrisLyapunov a (x - x₀) ^ 2 ∂(μ : Measure E))) ε,
          wasserstein2 ((ulaLawStep U h)^[n] (μ : Measure E)) (gibbsMeasure U) ≠ ⊤ ∧
          wasserstein2Real ((ulaLawStep U h)^[n] (μ : Measure E)) (gibbsMeasure U) ≤ ε) := by
  let h := convexUlaAccuracyStep h₀ C ε
  have hh : 0 < h := lt_min hh₀ (div_pos hε (mul_pos (by norm_num) hC))
  obtain ⟨_, _, _, _, _, _, hx, hμ⟩ := hBounds h hh (min_le_left _ _)
  have error {A : ℝ} (hA : 0 ≤ A) (n : ℕ) (hn : convexUlaIterationCount h₀ C c⁻¹ A ε ≤ n) :=
    accuracy_error_le hh₀ hC (inv_pos.mpr hc) hA hε hn
  constructor
  · intro x n hn
    obtain ⟨hf, he⟩ := hx x n
    refine ⟨hf, he.trans ?_⟩
    simpa only [div_inv_eq_mul, mul_comm, mul_left_comm, mul_assoc, h] using
      error (mul_nonneg hC.le (Real.exp_nonneg _)) n hn
  · intro μ hInt n hn
    obtain ⟨hf, he⟩ := hμ μ hInt n
    refine ⟨hf, he.trans ?_⟩
    simpa only [div_inv_eq_mul, mul_comm, mul_left_comm, mul_assoc, h] using
      error (mul_nonneg hC.le (Real.sqrt_nonneg _)) n hn


/-- Corollary 1 for a convex differentiable Gibbs potential with Lipschitz gradient.
The step ceiling is uniform at fixed `L`. The supplied time and error constants may
still depend on dimension. The two start factors are those of the explicit theorem. -/
theorem convex_gibbs_ula_iteration [Nonempty ι]
    (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (x₀ : E) (hMin : IsMinOn U univ x₀) :
    let h₀ := min (1 / 2) (1 / (2 * (L : ℝ)))
    ∃ a C T : ℝ, 0 < a ∧ 0 < C ∧ 0 < T ∧ ∀ ε : ℝ, 0 < ε →
      let h := convexUlaAccuracyStep h₀ C ε
      (∀ (x : E) (n : ℕ), convexUlaIterationCount h₀ C T (C * Real.exp (a * ‖x - x₀‖)) ε ≤ n →
        wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≠ ⊤ ∧
        wasserstein2Real ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤ ε) ∧
      (∀ μ : ProbabilityMeasure E,
        Integrable (fun x ↦ harrisLyapunov a (x - x₀) ^ 2) (μ : Measure E) →
        ∀ n ≥ convexUlaIterationCount h₀ C T
          (C * Real.sqrt (1 + ∫ x, harrisLyapunov a (x - x₀) ^ 2 ∂(μ : Measure E))) ε,
          wasserstein2 ((ulaLawStep U h)^[n] (μ : Measure E)) (gibbsMeasure U) ≠ ⊤ ∧
          wasserstein2Real ((ulaLawStep U h)^[n] (μ : Measure E)) (gibbsMeasure U) ≤ ε) := by
  obtain ⟨ha, hh₀, hc, hC, _, hBounds⟩ :=
    convex_gibbs_ula_first_order_explicit_gradient_moment U L hL hconv hU hLip hZ x₀ hMin
  obtain ⟨a, c, C, cBias, ha, hc, hC, hBounds⟩ :
      ∃ a c C cBias : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧ ConvexUlaBounds U x₀ a c C cBias
        (convexUlaMaxStep L (convexCoercivityRate U L x₀)) :=
    ⟨_, _, _, _, ha, hc, hC, hBounds⟩
  rw [convex_gibbs_ula_max_step_eq] at hh₀ hBounds
  refine ⟨a, C, c⁻¹, ha, hC, inv_pos.mpr hc, ?_⟩
  exact fun _ hε ↦ hBounds.iteration hh₀ hc hC hε

end ULA.Convex
