import UnadjustedLangevin.Convex.RootNumerical
import UnadjustedLangevin.Convex.ColdMeanScalar

set_option linter.style.header false

/-! # Rational lower bounds at unit scale and tolerance 0.01 -/

noncomputable section
namespace ULA.Convex

private lemma root_mean_log :
    0 < -Real.log (1 - 1 * 4 * 0.01) ∧
      -Real.log (1 - 1 * 4 * 0.01) ≤ 0.04082199453 := by
  refine ⟨neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num)), ?_⟩
  have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (x := 1 * 4 * 0.01) (by norm_num) 7)).1
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h]

/-- Directed rounding of the uniform mean coefficient over the entire interval. -/
theorem root_mean_slope : 0.201262406 ≤ coldMeanSlope 1 1 4 0.01 0 := by
  unfold coldMeanSlope
  have ht : Real.log (1 / 0.01) = 2 * (Real.log 2 + Real.log 5) := by
    rw [show (1 : ℝ) / 0.01 = 10 ^ 2 by norm_num, Real.log_pow, Real.log_ten_eq]
    norm_num
  have hl : 4.6051701852 ≤ Real.log (1 / 0.01) := by
    linarith only [ht, Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hu : 1 + Real.log (1 / 0.01) ≤ 5.6051701868 := by
    linarith only [ht, Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hp : 0 < 1 + Real.log (1 / 0.01) := by linarith only [hl]
  have hk : 4.6051701852 / 5.6051701868 ≤
      min 1 (Real.log (1 / ((1 + 0) * 0.01)) / (1 + Real.log (1 / 0.01))) := by
    rw [add_zero, one_mul]
    exact le_min (by norm_num) (div_le_div₀ (by linarith only [hl]) hl hp hu)
  rw [le_div_iff₀ root_mean_log.1]
  exact le_trans (mul_le_mul_of_nonneg_left root_mean_log.2 (by norm_num))
    ((by norm_num : (0.201262406 : ℝ) * 0.04082199453 ≤
      4.6051701852 / 5.6051701868 * 0.01).trans
      (mul_le_mul_of_nonneg_right hk (by norm_num)))

/-- Integer rounding of the uniform coefficient at the right endpoint. -/
theorem root_mean_count (n : ℕ)
    (h : 0.201262406 * (1 + Real.log (1 / 0.01)) / 0.01 ≤ (n : ℝ)) :
    113 ≤ n := by
  have h₁ : 112 < (n : ℝ) := by
    refine lt_of_lt_of_le ?_ h
    refine lt_of_lt_of_le (b := 0.201262406 * 5.60517 / 0.01) (by norm_num) ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left root_numerical_log.2.1 (by norm_num)) (by norm_num)
  have h₂ : 112 < n := by exact_mod_cast h₁
  omega

/-- Retaining the dependence of the permitted step on the error in the
score estimate yields one extra iteration at tolerance 0.01. -/
theorem root_mean_sharp {h : ℝ} (n : ℕ)
    (hh : h * (1 + 2 * 1.01 * 0.01) ^ 2 ≤ 4 * 1.01 ^ 3 * 0.01)
    (hm : (1 - h) ^ n ≤ 0.01) : 114 ≤ n := by
  have ht : 0.9604 ≤ 1 - h := by linarith only [hh]
  by_contra! hn
  have hl : (0.01 : ℝ) < (1 - h) ^ n := by
    calc
      _ < (0.9604 : ℝ) ^ 113 := by norm_num
      _ ≤ (0.9604 : ℝ) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) ht _
  exact hm.not_gt hl

/-- Combining the second moment cap and the mean constraint. -/
theorem root_mean_sharp_115 {h : ℝ} (n : ℕ)
    (hh : 2 ≤ (2 - h) * 1.01 ^ 2) (hm : (1 - h) ^ n ≤ 0.01) : 115 ≤ n := by
  have ht : 0.96059 ≤ 1 - h := by linarith only [hh]
  by_contra! hn
  have hl : (0.01 : ℝ) < (1 - h) ^ n := by
    calc
      _ < (0.96059 : ℝ) ^ 114 := by norm_num
      _ ≤ (0.96059 : ℝ) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) ht _
  exact hm.not_gt hl

end ULA.Convex
