import UnadjustedLangevin.Convex.DiagonalExact
import UnadjustedLangevin.Convex.DiagRateNecessary
import UnadjustedLangevin.Convex.ColdGaussianProjection
import UnadjustedLangevin.Convex.ColdGaussianLower

set_option linter.style.header false

/-! # Every successful positive step is stable in every coordinate -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ULA.Convex.Diagonal

variable {d : ℕ} [NeZero d] {α : Fin d → ℝ} {c x : EuclideanSpace ℝ (Fin d)}
  {h ε : ℝ} {N : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A single coordinate with step product at least two would have
a second moment growing by at least 2h per step. -/
theorem stable (ha : ∀ i, 0 < α i) (hh : 0 < h) (he : 0 < ε)
    (hacc : ∀ n ≥ N, wasserstein2
      ((ulaLawStep (potential α c) h)^[n] (Measure.dirac x))
      (gibbsMeasure (potential α c)) ≤ ENNReal.ofReal ε) :
    ∀ i, α i * h < 2 := by
  intro i
  let U := potential α c
  obtain ⟨hc, hu, ⟨L, _, hL⟩, hz⟩ := admissible ha c
  let ν (n : ℕ) := (ulaLawStep U h)^[N+n] (Measure.dirac x)
  let π := gibbsMeasure U
  let P := EuclideanSpace.proj (𝕜 := ℝ) i
  let m (n : ℕ) := ∫ y, (P y - c i) ^ 2 ∂ν n
  let S := (Real.sqrt (∫ y, ‖y - c‖ ^ 2 ∂π) + ε) ^ 2
  have hπ : MemLp (fun y : E ↦ y - c) 2 π :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (convex_gibbs_integrable_norm_pow U hu.continuous hc hz c 2)
  have hm (n : ℕ) := moment_of_accuracy c hπ he (hacc _ (Nat.le_add_right N n))
  have hp (n : ℕ) : MemLp (fun y : E ↦ P y - c i) 2 (ν n) := by
    have hw := P.lipschitzWith.comp_memLp (map_zero P) (hm n).1
    simp only [Function.comp_def, map_sub] at hw
    exact hw
  have hbd (n : ℕ) : m n ≤ S := by
    apply le_trans _ (hm n).2
    have hi : Integrable (fun y : E ↦ (P y - c i) ^ 2) (ν n) := by
      simpa only [Real.norm_eq_abs, sq_abs] using (hp n).norm.integrable_sq
    refine integral_mono hi (hm n).1.norm.integrable_sq (fun y ↦ ?_)
    have h := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (y - c) i) 2
    rw [Real.norm_eq_abs, sq_abs] at h
    exact h
  have hrec (n : ℕ) : m (n + 1) = (1 - α i * h) ^ 2 * m n + 2 * h := by
    have : IsProbabilityMeasure (ν n) :=
      ulaLawStep_iterate_isProbability U L hL h (Measure.dirac x) (N + n)
    have hs := ula_centered_coordinate_second_moment U L hL P
      (cold_coordinate_stdGaussian i) (c i) (α i) (fun y ↦ potential_gradient α c y i)
      (ν n) (hp n) hh.le
    have hstep : ν (n + 1) = ulaLawStep U h (ν n) := by
      unfold ν
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
    unfold m
    rw [hstep]
    exact hs
  have hlim := affine_variance_ceiling m (by positivity : 0 < 2 * h)
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbd hrec
  by_contra! hge
  have hcoef : 1 ≤ (1 - α i * h) ^ 2 := by
    nlinarith only [mul_nonneg (mul_pos (ha i) hh).le (sub_nonneg.mpr hge)]
  have hnon : 0 ≤ S := sq_nonneg _
  linarith only [hlim, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcoef) hnon, hh]

/-- Joint necessary conditions on all positive fixed steps, with no
stability restriction assumed by the caller. -/
theorem successful_step (ha : ∀ i, 0 < α i) (hh : 0 < h) (he : 0 < ε)
    (hacc : ∀ n ≥ N, wasserstein2
      ((ulaLawStep (potential α c) h)^[n] (Measure.dirac x))
      (gibbsMeasure (potential α c)) ≤ ENNReal.ofReal ε) :
    (∀ i, α i * h < 2) ∧ slope α * h ≤ ε ∧ ∀ n ≥ N, error α c x h n ≤ ε := by
  have hs := stable ha hh he hacc
  have hscalar (n : ℕ) (hn : N ≤ n) : error α c x h n ≤ ε := by
    have hn' := hacc n hn
    rw [error_eq ha c x hh hs n, ENNReal.ofReal_le_ofReal_iff he.le] at hn'
    exact hn'
  have hl : bias α h ≤ ε :=
    le_of_tendsto (error_tendsto ha c x hh hs) (eventually_atTop.2 ⟨N, hscalar⟩)
  exact ⟨hs, (bias_lower ha hh hs).trans hl, hscalar⟩

end ULA.Convex.Diagonal
