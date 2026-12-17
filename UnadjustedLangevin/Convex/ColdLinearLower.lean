import UnadjustedLangevin.Convex.ColdMinimax
import UnadjustedLangevin.Convex.GaussianBlockLower

set_option linter.style.header false

/-! # Time to cross a long region of bounded drift

A mean displacement of J^d and a drift bounded in the direction of travel by
2/2^d force elapsed time of order (2J)^d. The remaining d−1 unit quadratic
coordinates impose a simultaneous step ceiling of order ε/√d. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

local notation:max "E" k:max => EuclideanSpace ℝ (Fin (k + 2))
local notation:max "F" k:max => EuclideanSpace ℝ (Fin (k + 1))

private theorem cold_linear_noise (k : ℕ) :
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

private theorem cold_linear_rms (k : ℕ) (π : Measure (E k)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) (hm : ∀ i : Fin (k + 1), (∫ x, (x i.succ) ^ 2 ∂π) ≤ 1) :
    Hilbert.projectedRMS π (stiffProjection k) 0 ≤
      ENNReal.ofReal (Real.sqrt (Module.finrank ℝ (F k))) := by
  apply Hilbert.projectedRMS_le_of_secondMoment _ _ _ _ (Real.sqrt_nonneg _)
    (((stiffProjection k).lipschitzWith.comp_memLp (map_zero _) hπ).sub (memLp_const _))
  rw [Real.sq_sqrt (by positivity), finrank_euclideanSpace_fin]
  simp_rw [sub_zero, EuclideanSpace.real_norm_sq_eq]
  change (∫ x, ∑ i : Fin (k + 1), (x i.succ) ^ 2 ∂π) ≤ _
  rw [integral_finsetSum]
  · exact (Finset.sum_le_sum (fun i _ ↦ hm i)).trans_eq (by simp)
  · intro i _
    let T := EuclideanSpace.proj (𝕜 := ℝ) i.succ
    exact (T.lipschitzWith.comp_memLp (map_zero T) hπ).integrable_sq

/-- A target at the specified scale with one bounded drift and a stiff
quadratic block forces the product of the travel time and the inverse
step ceiling, for any fixed step achieving persistent accuracy. -/
theorem cold_linear_count (k : ℕ) (U : E k → ℝ) (hadm : coldMinimaxAdmissible U)
    (hb : ∀ x, -(2 / (2 : ℝ) ^ (k + 2)) ≤ gradient U x 0)
    (hmean : coldMinimaxScale ^ (k + 2) ≤ ∫ x, x 0 ∂gibbsMeasure U)
    (hgrad : ∀ x (i : Fin (k + 1)), gradient U x i.succ = x i.succ)
    (hm : ∀ i : Fin (k + 1), (∫ x, (x i.succ) ^ 2 ∂gibbsMeasure U) ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) {N : ℕ} (hacc : coldUlaAccurateBy U ε N) :
    (2 * coldMinimaxScale) ^ (k + 2) * Real.sqrt ((k : ℝ) + 2) / (32 * ε) ≤ (N : ℝ) := by
  obtain ⟨hconv, hU, hL, hZ, _⟩ := hadm
  obtain ⟨h, hh, hacc⟩ := hacc
  have := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hπ : MemLp id 2 (gibbsMeasure U) := convex_gibbs_memLp_id U hU.continuous hconv hZ 2
    (by norm_num)
  have hg (x) : stiffProjection k (gradient U x) = stiffProjection k x := by
    ext i
    exact hgrad x i
  let v : E k := EuclideanSpace.single 0 (1 : ℝ)
  have hv : ‖v‖ = 1 := by
    simpa only [norm_one] using PiLp.norm_single 2 (fun _ : Fin (k + 2) ↦ ℝ) 0 (1 : ℝ)
  have he (x : E k) : ⟪v, x⟫ = x 0 := by simp [v, EuclideanSpace.inner_single_left]
  have hd := ula_persistent_iteration_lower U 1 hL (stiffProjection k) (stiffProjection_bound k)
    (cold_linear_noise k) hg v hv (by positivity : 0 ≤ 2 / (2 : ℝ) ^ (k + 2))
    (fun x ↦ (hb x).trans_eq (he _).symm) (gibbsMeasure U) hπ (by
      rw [finrank_euclideanSpace_fin]; omega) (cold_linear_rms k _ hπ hm) hh hε.le N
    (fun n hn ↦ ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hacc n hn), by
      simpa only [ENNReal.toReal_ofReal hε.le, wasserstein2Real] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hacc n hn)⟩)
  simp_rw [he, finrank_euclideanSpace_fin] at hd
  push_cast at hd
  have hJ : 2 ≤ coldMinimaxScale := by
    have hs : 1 ≤ Real.sqrt (2 * Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
    unfold coldMinimaxScale
    linarith
  have hD : 2 ≤ coldMinimaxScale ^ (k + 2) :=
    hJ.trans (le_self_pow₀ (by linarith) (by omega))
  have hμ : coldMinimaxScale ^ (k + 2) / 2 ≤ (∫ x, x 0 ∂gibbsMeasure U) - ε := by
    linarith only [hD, hmean, hε₁]
  have hs : Real.sqrt ((k : ℝ) + 2) / 2 ≤ Real.sqrt ((k : ℝ) + 1) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [div_pow, Real.sq_sqrt (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlow := (mul_le_mul hμ hs (by positivity) ((by linarith only [hD] :
    0 ≤ coldMinimaxScale ^ (k + 2) / 2).trans hμ)).trans hd
  field_simp at hlow
  rw [mul_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hlow]

end ULA.Convex
