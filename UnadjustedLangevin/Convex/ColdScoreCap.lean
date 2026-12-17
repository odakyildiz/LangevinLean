import UnadjustedLangevin.Convex.ColdStepLimit

set_option linter.style.header false

/-! # A finite-tolerance necessary step bound from the radial second moment

The Euler map preserves at least a fraction 1−hL of the distance to a
critical point. Comparing the resulting growth of the second moment to
the target radius gives a sharp cap for the isotropic Gaussian.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

private lemma cold_growth_cap {d S h L M M' Q G : ℝ} (hL : 0 ≤ L) (hh : 0 < h)
    (hstep : h * L ≤ 1) (hM₀ : 0 ≤ M) (hM : M ≤ S) (hG : 0 ≤ G) (hg : G ≤ L ^ 2 * M)
    (hcs : Q ≤ Real.sqrt G * Real.sqrt M)
    (he : M' = M - 2 * h * Q + h ^ 2 * G + 2 * h * d) :
    M + h * (2 * d - L * (2 - h * L) * S) ≤ M' := by
  have hQ : Q ≤ L * M := by
    refine hcs.trans ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hg)
      (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL, mul_assoc, Real.mul_self_sqrt hM₀]
  have hgap : 0 ≤ G - 2 * L * Q + L ^ 2 * M := by
    have hs := sq_nonneg (Real.sqrt G - L * Real.sqrt M)
    rw [sub_sq, mul_pow, Real.sq_sqrt hG, Real.sq_sqrt hM₀] at hs
    linarith only [hs, mul_le_mul_of_nonneg_left hcs hL]
  have hl : 0 ≤ 2 - h * L := by linarith only [hstep]
  rw [he]
  linarith only [mul_nonneg (sq_nonneg h) hgap,
    mul_nonneg (mul_nonneg hh.le (sub_nonneg.mpr hstep)) (sub_nonneg.mpr hQ),
    mul_nonneg (mul_nonneg (mul_nonneg hh.le hL) hl) (sub_nonneg.mpr hM)]

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private lemma cold_gradient_energy_le (U : E → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (c : E) (hcrit : gradient U c = 0)
    (μ : Measure E) (hμ : MemLp (fun x ↦ x - c) 2 μ) :
    (∫ x, ‖gradient U x‖ ^ 2 ∂μ) ≤ (L : ℝ) ^ 2 * ∫ x, ‖x - c‖ ^ 2 ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    ((hμ.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul _)
    (ae_of_all _ fun x ↦ ?_)
  have hg := hLip.dist_le_mul x c
  rw [hcrit, dist_zero_right, dist_eq_norm] at hg
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hg 2

/-- Persistent accuracy from a point forces a second-moment cap for any
fixed step with hL ≤ 1. This uses only convexity, smoothness and normalization. -/
theorem convex_ula_cold_score_cap (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (hm : IsMinOn U univ c) (x : E)
    {h ε : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1) (hε : 0 < ε) (N : ℕ)
    (hacc : ∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
      ENNReal.ofReal ε) :
    let d := (Module.finrank ℝ E : ℝ)
    let R := Real.sqrt (∫ z, ‖z - c‖ ^ 2 ∂gibbsMeasure U)
    2 * d ≤ (L : ℝ) * (2 - h * (L : ℝ)) * (R + ε) ^ 2 := by
  intro d R
  let S := (R + ε) ^ 2
  let δ := h * (2 * d - (L : ℝ) * (2 - h * (L : ℝ)) * S)
  let ν (i : ℕ) := (ulaLawStep U h)^[N + i] (Measure.dirac x)
  let M (i : ℕ) := ∫ z, ‖z - c‖ ^ 2 ∂ν i
  have hcrit : gradient U c = 0 := by
    rw [gradient, hm.isLocalMin Filter.univ_mem |>.fderiv_eq_zero, map_zero]
  have hS : 0 < S := by unfold S R; positivity
  have hπ : MemLp (fun z : E ↦ z - c) 2 (gibbsMeasure U) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (convex_gibbs_integrable_norm_pow U hU.continuous hconv hZ c 2)
  have hmc (i : ℕ) : MemLp (fun z ↦ z - c) 2 (ν i) ∧ M i ≤ S :=
    moment_of_accuracy c hπ hε (hacc _ (Nat.le_add_right N i))
  have hg (i : ℕ) : S * M i + S * δ ≤ S * M (i + 1) := by
    have : IsProbabilityMeasure (ν i) := ulaLawStep_iterate_isProbability U L hLip h _ _
    have hrec := (convex_ula_radial_moment_step U L hLip c hcrit h hh (ν i) (hmc i).1).2
    have he : ν (i + 1) = ulaLawStep U h (ν i) := by
      unfold ν
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
    rw [← he] at hrec
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (cold_growth_cap L.coe_nonneg hh hstep
      (integral_nonneg fun _ ↦ sq_nonneg _) (hmc i).2
      (integral_nonneg fun _ ↦ sq_nonneg _)
      (cold_gradient_energy_le U L hLip c hcrit (ν i) (hmc i).1)
      (integral_radial_score_le_sqrt_moments U L hLip c hcrit (ν i) (hmc i).1) hrec) hS.le
  have hle := bounded_increments (M := M) hS (fun i ↦ (hmc i).2) hg
  have hδ : δ ≤ 0 := nonpos_of_mul_nonpos_right hle hS
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hδ hh)

end ULA.Convex
