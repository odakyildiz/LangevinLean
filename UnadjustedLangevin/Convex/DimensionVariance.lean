import UnadjustedLangevin.Convex.QuantitativeCoercivity
import UnadjustedLangevin.Generator
import UnadjustedLangevin.GaussianProposalDensity

set_option linter.style.header false

/-! # Centered partition function from the Gibbs second moment -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ULA.Convex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private lemma integral_dimension_gaussian (m : E) (s : ℝ) (hs : 0 < s) :
    (∫ x : E, Real.exp ((d : ℝ) / 2 - ‖x - m‖ ^ 2 / (2 * s ^ 2))) =
      (Real.exp (1/2) * Real.sqrt (2 * Real.pi) * s) ^ d := by
  let a := 1 / (2 * s ^ 2)
  have ha : 0 < a := by unfold a; positivity
  have he (x : E) : (d : ℝ) / 2 - ‖x - m‖ ^ 2 / (2 * s ^ 2) =
      d * (1/2 : ℝ) + -a * ‖x - m‖ ^ 2 := by unfold a; ring
  simp_rw [he, Real.exp_add]
  rw [integral_const_mul, Real.exp_nat_mul,
      integral_sub_right_eq_self (fun z : E ↦ Real.exp (-a * ‖z‖ ^ 2)) m,
      GaussianFourier.integral_rexp_neg_mul_sq_norm ha, finrank_euclideanSpace,
      Fintype.card_fin, mul_assoc, mul_pow]
  have hπ : Real.pi / a = 2 * Real.pi * s ^ 2 := by unfold a; field_simp
  rw [hπ, show (d : ℝ) / 2 = 1 / 2 * (d : ℝ) by ring, Real.rpow_mul (by positivity),
      Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hs.le]

/-- Bounding the second moment around any point by `d * s²` bounds the centered
partition per dimension. At the Gibbs mean, this moment is the covariance trace. -/
theorem convex_partition_of_second_moment (U : E → ℝ) (hU : Differentiable ℝ U)
    (hconv : ConvexOn ℝ univ U) (hZ : gibbsPartition U ≠ ⊤)
    (x₀ : E) (hmin : IsMinOn U univ x₀) (m : E) (s : ℝ) (hs : 0 < s)
    (hm : (∫ x, ‖x - m‖ ^ 2 ∂gibbsMeasure U) ≤ d * s ^ 2) :
    convexNormalizedPartition U x₀ ≤ (Real.exp (1/2) * Real.sqrt (2 * Real.pi) * s) ^ d := by
  have := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  let g : E → ℝ := fun x ↦ Real.exp ((d : ℝ) / 2 - ‖x - m‖ ^ 2 / (2 * s ^ 2))
  have hg₀ (x : E) : 0 ≤ g x := Real.exp_nonneg _
  have hgπ : Integrable g (gibbsMeasure U) := by
    refine (integrable_const (Real.exp (d / 2 : ℝ))).mono'
      (by unfold g; fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg₀ x)]
    exact Real.exp_le_exp.mpr (sub_le_self _ (by positivity))
  have hsq := convex_gibbs_integrable_norm_pow U hU.continuous hconv hZ m 2
  have hl : 1 ≤ ∫ x, g x ∂gibbsMeasure U := by
    calc
      _ ≤ ∫ x, (1 + (d : ℝ) / 2) - ‖x - m‖ ^ 2 / (2 * s ^ 2) ∂gibbsMeasure U := by
        rw [integral_sub (integrable_const _) (hsq.div_const _), integral_const,
          probReal_univ, one_smul, integral_div]
        have hb := div_le_div_of_nonneg_right hm (by positivity : 0 ≤ 2 * s ^ 2)
        rw [show d * s ^ 2 / (2 * s ^ 2) = (d : ℝ) / 2 by field_simp] at hb
        linarith only [hb]
      _ ≤ _ := by
        apply integral_mono _ hgπ
        · intro x
          change 1 + (d : ℝ) / 2 - ‖x - m‖ ^ 2 / (2 * s ^ 2) ≤ g x
          exact le_trans (by ring_nf; exact le_rfl)
            (Real.add_one_le_exp ((d : ℝ) / 2 - ‖x - m‖ ^ 2 / (2 * s ^ 2)))
        · exact (integrable_const (1 + (d : ℝ) / 2)).sub (hsq.div_const (2 * s ^ 2))
  have hg : Integrable g volume := by
    apply Integrable.of_integral_ne_zero
    unfold g
    rw [integral_dimension_gaussian m s hs]
    positivity
  have hdom (x : E) : Real.exp (-U x) * g x ≤ Real.exp (-U x₀) * g x :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (hmin (mem_univ x)))) (hg₀ x)
  have hi : Integrable (fun x ↦ Real.exp (-U x) * g x) volume := by
    refine (hg.const_mul (Real.exp (-U x₀))).mono'
      (by have := hU.continuous; unfold g; fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hg₀ x))]
    exact hdom x
  have hZ₀ := ENNReal.toReal_pos (gibbsPartition_pos U hU).ne' hZ
  rw [integral_gibbs_eq_weighted U hU, ENNReal.toReal_inv, le_inv_mul_iff₀ hZ₀, mul_one] at hl
  have hupper := hl.trans (integral_mono hi (hg.const_mul (Real.exp (-U x₀))) hdom)
  rw [integral_const_mul, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)] at hupper
  exact hupper.trans_eq (integral_dimension_gaussian m s hs)

open scoped RealInnerProductSpace in
/-- A bound on every directional variance controls the trace of the covariance.
At the Gibbs mean m, the premise is the bound ‖Cov(π)‖ ≤ s². -/
theorem convex_second_moment_of_directional_bound {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) → ℝ) (hU : Continuous U)
    (hconv : ConvexOn ℝ univ U) (hZ : gibbsPartition U ≠ ⊤)
    (m : EuclideanSpace ℝ (Fin n)) (s : ℝ)
    (hv : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      (∫ x, ⟪v, x - m⟫ ^ 2 ∂gibbsMeasure U) ≤ s ^ 2) :
    (∫ x, ‖x - m‖ ^ 2 ∂gibbsMeasure U) ≤ n * s ^ 2 := by
  let H := EuclideanSpace ℝ (Fin n)
  let e := stdOrthonormalBasis ℝ H
  let := isProbabilityMeasure_gibbs_of_finite_partition U hU hZ
  have hm : MemLp (fun x : H ↦ x - m) 2 (gibbsMeasure U) := by
    have hi := convex_gibbs_memLp_id U hU hconv hZ 2 (by decide)
    norm_num only [Nat.cast_ofNat] at hi
    exact hi.sub (memLp_const m)
  simp_rw [← e.sum_sq_inner_right]
  rw [integral_finsetSum _ (fun i _ ↦ (hm.const_inner (𝕜 := ℝ) (e i)).integrable_sq)]
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℝ H), s ^ 2 :=
      Finset.sum_le_sum (fun i _ ↦ hv (e i) (e.orthonormal.1 i))
    _ = _ := by simp [H]

open scoped RealInnerProductSpace in
/-- The centered partition scale is at most √(2πe) s when the Gibbs covariance
has operator norm at most s². Here m is the Gibbs mean. -/
theorem convex_partition_of_directional_variance (U : E → ℝ) (hU : Differentiable ℝ U)
    (hconv : ConvexOn ℝ univ U) (hZ : gibbsPartition U ≠ ⊤)
    (x₀ : E) (hmin : IsMinOn U univ x₀) (s : ℝ) (hs : 0 < s)
    (hv : ∀ v : E, ‖v‖ = 1 →
      (∫ x, ⟪v, x - ∫ y, y ∂gibbsMeasure U⟫ ^ 2 ∂gibbsMeasure U) ≤ s ^ 2) :
    convexNormalizedPartition U x₀ ≤ (Real.exp (1 / 2) * Real.sqrt (2 * Real.pi) * s) ^ d :=
  convex_partition_of_second_moment U hU hconv hZ x₀ hmin _ s hs
    (convex_second_moment_of_directional_bound U hU.continuous hconv hZ _ s hv)

end ULA.Convex
