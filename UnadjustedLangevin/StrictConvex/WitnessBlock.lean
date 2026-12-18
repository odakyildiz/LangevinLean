import UnadjustedLangevin.Convex.ColdGaussianSharpLower
import UnadjustedLangevin.Convex.ColdMatching

set_option linter.style.header false

/-! # Lower bound from a quadratic block at the mode

The last d−1 coordinates can enforce both the step constraint and the
relaxation time, regardless of the first coordinate's curvature at the mode.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set ULA.Convex
open scoped ENNReal NNReal

namespace ULA.StrictConvex

local notation:max "E" k:max => EuclideanSpace ℝ (Fin (k + 2))
local notation:max "F" k:max => EuclideanSpace ℝ (Fin (k + 1))

/-- Deleting the leading coordinate preserves the standard Gaussian law on the block. -/
theorem projection_noise (k : ℕ) :
    (stdGaussian (E k)).map (stiffProjection k) = stdGaussian (F k) := by
  let t (x : Fin (k + 2) → ℝ) (i : Fin (k + 1)) := x i.succ
  have ht : MeasurePreserving t (Measure.pi fun _ ↦ gaussianReal 0 1)
      (Measure.pi fun _ ↦ gaussianReal 0 1) := by
    have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 2) ↦ gaussianReal 0 1) 0
    have hs := measurePreserving_snd.comp hp
    convert hs using 1
    ext x i
    change x i.succ = x ((0 : Fin (k + 2)).succAbove i)
    simp
  rw [← map_pi_eq_stdGaussian, ← map_pi_eq_stdGaussian, ← ht.map_eq,
    Measure.map_map (stiffProjection k).continuous.measurable (by fun_prop),
    Measure.map_map (by fun_prop) ht.measurable]
  rfl

private theorem variance_lower {b h ε : ℝ} (hb : 0 < b) (hh : 0 < h) (he : 0 < ε)
    (he' : ε ≤ b / 16) (hcap : b * h ≤ 4 * ε) (v : ℕ → ℝ) (h0 : v 0 = 0)
    (hrec : ∀ n, v (n + 1) = (1 - h) ^ 2 * v n + 2 * h * b ^ 2)
    (N : ℕ) (hv : (b - ε) ^ 2 ≤ v N) :
    b / ε * Real.log (b / ε) / 32 ≤ (N : ℝ) := by
  let z := (1 - h) ^ 2
  have hsmall : h ≤ 1 / 2 := (mul_le_mul_iff_right₀ hb).mp (by linarith)
  have ht : 0 < 1 - h := by linarith
  have hz : 0 < z := sq_pos_of_pos ht
  have hvar (n : ℕ) : v n * (1 - h / 2) = b ^ 2 * (1 - z ^ n) := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [hrec, pow_succ]
      unfold z at *
      linear_combination (1 - h) ^ 2 * ih
  have hdef : b ^ 2 * z ^ N ≤ 4 * ε * b := by
    have h1 := mul_le_mul_of_nonneg_right hv (by linarith : 0 ≤ 1 - h / 2)
    have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ b - ε) (sub_le_self b he.le) 2
    rw [hvar N] at h1
    linarith only [h1, mul_le_mul_of_nonneg_left h2 hh.le,
      mul_le_mul_of_nonneg_right hcap hb.le, sq_nonneg ε]
  have hratio : (b / ε) * z ^ N ≤ 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ he]
    apply (mul_le_mul_iff_left₀ hb).mp
    linarith only [hdef]
  have hlog : Real.log (b / ε) + (N : ℝ) * Real.log z ≤ Real.log 4 := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) hratio
  have hlog4 : 2 * Real.log 4 ≤ Real.log (b / ε) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4 ^ 2)
      (show (4 : ℝ) ^ 2 ≤ b / ε by rw [le_div_iff₀ he]; linarith)
    rw [Real.log_pow] at h
    exact_mod_cast h
  have hzlog : -(4 * h) ≤ Real.log z := by
    have hi : (1 - h)⁻¹ ≤ 1 + 2 * h := by
      rw [← one_div]
      apply (div_le_iff₀ ht).mpr
      nlinarith only [mul_nonneg hh.le (sub_nonneg.mpr hsmall)]
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [Real.log_inv] at hl
    unfold z
    rw [Real.log_pow]
    norm_num
    linarith only [hi, hl]
  have htime : Real.log (b / ε) ≤ 8 * h * N := by
    linarith only [hlog, hlog4, mul_le_mul_of_nonneg_left hzlog (Nat.cast_nonneg (α := ℝ) N)]
  rw [div_mul_eq_mul_div, div_right_comm, div_le_iff₀ he]
  linarith only [mul_le_mul_of_nonneg_left htime hb.le,
    mul_le_mul_of_nonneg_right hcap (Nat.cast_nonneg (α := ℝ) N)]

/-- A quadratic block of dimension k + 1 imposes a count lower bound even
from the mode, without imposing any specific potential on the remaining axis. -/
theorem gaussian_block_lower (k : ℕ) (U : E k → ℝ)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hL : LipschitzWith 1 (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (hgrad : ∀ x, stiffProjection k (gradient U x) = stiffProjection k x)
    (hM : (∫ x, ‖stiffProjection k x‖ ^ 2 ∂gibbsMeasure U) = (k : ℝ) + 1)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ Real.sqrt ((k : ℝ) + 1) / 16) :
    let b := Real.sqrt ((k : ℝ) + 1)
    b / ε * Real.log (b / ε) / 32 ≤ (coldUlaOptimalCount U 0 ε : ℝ) := by
  intro b
  let P := stiffProjection k
  let π := gibbsMeasure U
  let N := coldUlaOptimalCount U 0 ε
  obtain ⟨h, hh, hacc⟩ :=
    (coldUlaOptimalCount_isLeast (k + 2) U 1 (by norm_num) hconv hU hL hZ 0 he).1
  let ν (n : ℕ) := (ulaLawStep U h)^[n] (Measure.dirac 0)
  let v (n : ℕ) := ∫ x, ‖P x‖ ^ 2 ∂ν n
  have : IsProbabilityMeasure π := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hp (n : ℕ) : IsProbabilityMeasure (ν n) :=
    ulaLawStep_iterate_isProbability U 1 hL h (Measure.dirac 0) n
  have hmem (n : ℕ) : MemLp id 2 (ν n) := by
    induction n with
    | zero =>
      apply (integrable_norm_rpow_iff (p := 2) measurable_id.aestronglyMeasurable
        (by norm_num) (by norm_num)).mp
      exact integrable_dirac (by simp)
    | succ n ih =>
      have := hp n
      unfold ν
      rw [Function.iterate_succ_apply']
      exact ulaLawStep_memLp_two U 1 hL h (ν n) ih
  have hpm (n : ℕ) : MemLp P 2 (ν n) := P.lipschitzWith.comp_memLp (map_zero P) (hmem n)
  have hπ : MemLp id 2 π := convex_gibbs_memLp_id U hU.continuous hconv hZ 2 (by decide)
  have hπP : MemLp (fun x ↦ P x - 0) 2 π :=
    (P.lipschitzWith.comp_memLp (map_zero P) hπ).sub (memLp_const _)
  have hr : Hilbert.projectedRMS π P 0 ≤
      ENNReal.ofReal (Real.sqrt (Module.finrank ℝ (F k))) := by
    apply Hilbert.projectedRMS_le_of_secondMoment _ _ _ _ (Real.sqrt_nonneg _) hπP
    simp only [sub_zero, π, P, hM, finrank_euclideanSpace_fin]
    push_cast
    exact (Real.sq_sqrt (by positivity)).ge
  have hcap := ula_step_le_of_persistent_gaussian_block U 1 hL P (stiffProjection_bound k)
    (projection_noise k) hgrad (Measure.dirac 0) π (hmem 0)
    (by rw [finrank_euclideanSpace_fin]; omega)
    hr hh he.le N (fun n hn ↦ ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hacc n hn), by
      simpa only [ENNReal.toReal_ofReal he.le, wasserstein2Real] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hacc n hn)⟩)
  rw [finrank_euclideanSpace_fin] at hcap
  push_cast at hcap
  have hb : 0 < b := by unfold b; positivity
  have hb2 : b ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  refine variance_lower hb hh he he' hcap v (by simp [v, ν]) ?_ N ?_
  · intro n
    have := hp n
    have ht := ula_projected_quadratic_moment_step U 1 hL P (projection_noise k) 1
      (by simpa using hgrad) (ν n) (hpm n) hh.le
    rw [one_mul, finrank_euclideanSpace_fin] at ht
    push_cast at ht
    rw [hb2]
    unfold v ν
    rw [Function.iterate_succ_apply']
    exact ht
  · have hw : wasserstein2 π (ν N) ≤ ENNReal.ofReal ε := by
      rw [WassersteinMixing.wasserstein2_symm]
      exact hacc N le_rfl
    have hc := Hilbert.projectedRMS_le_of_secondMoment (ν N) P 0 (Real.sqrt (v N))
      (Real.sqrt_nonneg _) (by simpa only [sub_zero] using hpm N)
      (by simp only [sub_zero, v, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), le_refl])
    have ht := Hilbert.projectedRMSReal_le_wasserstein2Real_add P (stiffProjection_bound k) 0 _
      (Real.sqrt_nonneg _) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw) hc
    rw [Hilbert.projectedRMSReal_eq_sqrt_integral π P 0 hπP.eLpNorm_ne_top] at ht
    simp only [sub_zero, P, π, hM] at ht
    have hm : b - ε ≤ Real.sqrt (v N) := by
      have hle := ENNReal.toReal_le_of_le_ofReal he.le hw
      change b ≤ (wasserstein2 π (ν N)).toReal + Real.sqrt (v N) at ht
      linarith only [hle, ht]
    exact (Real.le_sqrt (by change ε ≤ b / 16 at he'; linarith)
      (integral_nonneg fun _ ↦ sq_nonneg _)).mp hm

end ULA.StrictConvex
