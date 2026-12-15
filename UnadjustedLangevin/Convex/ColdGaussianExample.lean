import UnadjustedLangevin.Convex.ColdGaussianLower
import UnadjustedLangevin.Convex.ColdGaussianPotential
import UnadjustedLangevin.Convex.ColdGaussianProjection

set_option linter.style.header false

/-! # Exponential iteration counts with unit smoothness and finite partition -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace ULA.Convex

/-- The smoothness constant is exactly one, independently of dimension. -/
theorem coldGaussian_unit_smoothness_sharp (k : ℕ) (L : ℝ≥0)
    (hL : LipschitzWith L (gradient (coldGaussianPotential k))) : 1 ≤ (L : ℝ) := by
  let E := EuclideanSpace ℝ (Fin (k + 2))
  let e : E := EuclideanSpace.single 1 1
  have h01 : (1 : Fin (k + 2)) ≠ 0 := Fin.zero_ne_one.symm
  have he : ‖e‖ = 1 := by
    simpa only [norm_one] using PiLp.norm_single 2 (fun _ : Fin (k + 2) ↦ ℝ) (1 : Fin (k + 2)) (1 : ℝ)
  have hc := PiLp.norm_apply_le
    (gradient (coldGaussianPotential k) e - gradient (coldGaussianPotential k) (0 : E))
    (1 : Fin (k + 2))
  have hv : (gradient (coldGaussianPotential k) e - gradient (coldGaussianPotential k) (0 : E)) 1 = 1 := by
    change gradient (coldGaussianPotential k) e 1 - gradient (coldGaussianPotential k) 0 1 = 1
    simp [coldGaussianPotential_gradient, e, h01]
  rw [hv, norm_one] at hc
  have hl := hL.dist_le_mul e (0:E)
  rw [dist_eq_norm, dist_zero_right, he, mul_one] at hl
  exact hc.trans hl

/-- In dimension d = k+2 one coordinate has variance 4^d, another has
unit curvature and mean 1. ULA starts at the same fixed origin at every
dimension. The result allows every positive fixed step. -/
theorem coldGaussian_exponential_iteration_lower (k : ℕ) {h ε : ℝ}
    (hh : 0 < h) (hε : 0 < ε) (N : ℕ)
    (hacc : ∀ n ≥ N, wasserstein2
      ((ulaLawStep (coldGaussianPotential k) h)^[n]
        (Measure.dirac (0 : EuclideanSpace ℝ (Fin (k+2)))))
      (gibbsMeasure (coldGaussianPotential k)) ≤ ENNReal.ofReal ε) :
    h < 2 ∧ h ≤ 4 * ε ∧ max ((2 : ℝ) ^ (k + 2) - ε) 0 ^ 2 / 4 ≤ (N : ℝ) ∧
      max ((2 : ℝ) ^ (k + 2) - ε) 0 ^ 2 / (8 * ε) ≤ (N : ℝ) := by
  let U := coldGaussianPotential k
  let E := EuclideanSpace ℝ (Fin (k+2))
  let P : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  let Q : E →L[ℝ] ℝ := EuclideanSpace.proj 1
  obtain ⟨hU,hL,hConv,hZ⟩ := coldGaussianPotential_data k
  let := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have h01 : (0 : Fin (k+2)) ≠ 1 := Fin.zero_ne_one
  have hp (x : E) : P (gradient U x) = coldGaussianAlpha k * P x := by
    change gradient (coldGaussianPotential k) x 0 = coldGaussianAlpha k * x 0
    simp [coldGaussianPotential_gradient,h01]
  have hq (x : E) : Q (gradient U x) = Q x - 1 := by
    change gradient (coldGaussianPotential k) x 1 = x 1 - 1
    simp [coldGaussianPotential_gradient,h01.symm]
  have hσ : 1 / coldGaussianAlpha k = ((2 : ℝ) ^ (k+2)) ^ 2 := by
    rw [coldGaussianAlpha, one_div_one_div, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hv := coldGaussianPotential_secondMoments k
  exact cold_ula_two_coordinate_lower U 1 hL P Q (cold_coordinate_opNorm_le_one _)
    (cold_coordinate_opNorm_le_one _) (cold_coordinate_stdGaussian _) (cold_coordinate_stdGaussian _)
    (coldGaussianAlpha k) ((2 : ℝ)^(k+2)) (coldGaussianAlpha_pos k) (coldGaussianAlpha_le_one k)
    (by positivity) hp hq (gibbsMeasure U) (convex_gibbs_memLp_id U hU.continuous hConv hZ 2
      (by norm_num)) (hv.1.trans hσ) hv.2 hh hε N hacc

/-- At every accuracy at most one, this family requires at least
4^d/(32 ε) gradient evaluations for persistent absolute Euclidean W₂ accuracy. -/
theorem coldGaussian_exponential_count (k : ℕ) {h ε : ℝ} (hh : 0 < h)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (N : ℕ)
    (hacc : ∀ n ≥ N, wasserstein2
      ((ulaLawStep (coldGaussianPotential k) h)^[n]
        (Measure.dirac (0 : EuclideanSpace ℝ (Fin (k+2)))))
      (gibbsMeasure (coldGaussianPotential k)) ≤ ENNReal.ofReal ε) :
    (4 : ℝ)^(k+2) / (32*ε) ≤ (N : ℝ) := by
  have hbound := (coldGaussian_exponential_iteration_lower k hh hε N hacc).2.2.2
  have hpow := cold_two_pow_lower (k+2) (by omega) ε hε₁
  apply (div_le_iff₀ (by positivity)).mpr
  have htime := (div_le_iff₀ (by positivity)).mp hbound
  linarith only [hpow, htime]

end ULA.Convex
