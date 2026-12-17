import UnadjustedLangevin.Convex.RootMixing
import Mathlib.Analysis.Complex.ExponentialBounds

set_option linter.style.header false

/-! # Evaluating the general upper bound with unit scale and displacement

All numerical comparisons use rational arithmetic and explicit bounds on
the remainders in the logarithm and exponential series.
-/

noncomputable section

open scoped NNReal

namespace ULA.Convex

local notation "E" => EuclideanSpace ℝ (Fin 1)

private lemma root_num_increment :
    15.524241 ≤ 25 / 3 * Real.exp (5 / 9) + 1 ∧
      25 / 3 * Real.exp (5 / 9) + 1 ≤ 15.524242 := by
  have h := Real.exp_bound (x := 5 / 9) (by norm_num) (n := 11) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  constructor <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2]

private lemma root_num_log :
    2.7424027 ≤ Real.log (25 / 3 * Real.exp (5 / 9) + 1) ∧
      Real.log (25 / 3 * Real.exp (5 / 9) + 1) ≤ 2.7424029 := by
  have heq : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  constructor
  · refine le_trans ?_ (Real.log_le_log (by norm_num) root_num_increment.1)
    have h := Real.abs_log_sub_add_sum_range_le
      (x := 1 - 15.524241 / 16) (by norm_num) 5
    rw [sub_sub_cancel, Real.log_div (by norm_num) (by norm_num), heq] at h
    norm_num [Finset.sum_range_succ] at h
    linarith only [(abs_le.mp h).1, Real.log_two_gt_d9]
  · refine le_trans (Real.log_le_log (by positivity) root_num_increment.2) ?_
    have h := Real.abs_log_sub_add_sum_range_le
      (x := 1 - 15.524242 / 16) (by norm_num) 5
    rw [sub_sub_cancel, Real.log_div (by norm_num) (by norm_num), heq] at h
    norm_num [Finset.sum_range_succ] at h
    linarith only [(abs_le.mp h).2, Real.log_two_lt_d9]

private lemma root_num_ceiling : rootMaxStep 1 4 = 1 / 4 := by
  norm_num [rootMaxStep, rootExponent, min_def]

private lemma root_num_exponent :
    0.1629213 ≤ rootA 1 1 4 8 ∧ rootA 1 1 4 8 ≤ 0.1629214 := by
  have he : rootBudget 1 1 4 8 =
      max (2 * Real.exp (14 / 3))
        ((25 / 3 * Real.exp (5 / 9) + 1) * Real.exp (2 / 3 * Real.sqrt 65 + 1 / 15)) := by
    unfold rootBudget
    rw [root_num_ceiling, Real.exp_add (2 / 3 * Real.sqrt 65)]
    apply congrArg₂ max
    · norm_num [rootExponent]
    · norm_num [rootIncrement, rootRadius, rootRate, rootExponent, max_def]
      ring
  have hfirst : 2 * Real.exp (14 / 3) ≤ Real.exp 6 := by
    calc
      _ ≤ Real.exp 1 * Real.exp (14 / 3) := by gcongr; exact Real.exp_one_gt_two.le
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by norm_num)
  have hs : 8.0622577 ≤ Real.sqrt 65 ∧ Real.sqrt 65 ≤ 8.0622578 :=
    ⟨(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num),
      Real.sqrt_le_iff.mpr (by norm_num)⟩
  have hm : 8.183907 ≤ Real.log (rootBudget 1 1 4 8) ∧
      Real.log (rootBudget 1 1 4 8) ≤ 8.183909 := by
    let B := (25 / 3 * Real.exp (5 / 9) + 1) * Real.exp (2 / 3 * Real.sqrt 65 + 1 / 15)
    have hl : 8.183907 ≤ Real.log B ∧ Real.log B ≤ 8.183909 := by
      unfold B
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
      constructor <;> linarith only [hs.1, hs.2, root_num_log.1, root_num_log.2]
    have hle : Real.exp 6 ≤ B := (Real.le_log_iff_exp_le (by unfold B; positivity)).mp
      ((by norm_num : (6 : ℝ) ≤ 8.183907).trans hl.1)
    rwa [he, max_eq_right (hfirst.trans hle)]
  unfold rootA rootExponent rootPower
  rw [max_eq_right (by linarith only [hm.1])]
  constructor
  · rw [le_div_iff₀ (by linarith only [hm.1])]
    linarith only [hm.2]
  · rw [div_le_iff₀ (by linarith only [hm.1])]
    linarith only [hm.1]

private lemma root_num_sqrt : Real.sqrt 2 ≤ 1.41421357 := Real.sqrt_le_iff.mpr (by norm_num)

private lemma root_num_start (c x : E) (hx : ‖x - c‖ = 1) :
    rootMixStart (rootA 1 1 4 8) c x ≤ 38.6651 := by
  have ha := root_num_exponent
  have ha₀ : 0 < rootA 1 1 4 8 := by linarith only [ha.1]
  have hV : harrisLyapunov (rootA 1 1 4 8) (x - c) ≤ 1.259112 := by
    unfold harrisLyapunov harrisRadius
    rw [hx, one_pow, one_add_one_eq_two]
    have h := Real.exp_bound' (x := 0.230406) (by norm_num) (by norm_num) (n := 7) (by norm_num)
    refine le_trans (Real.exp_le_exp.mpr
      ((mul_le_mul ha.2 root_num_sqrt (by positivity) (by norm_num)).trans ?_)) (h.trans ?_)
    · norm_num
    · norm_num [Finset.sum_range_succ, Nat.factorial]
  have hs : 0.8660254 ≤ Real.sqrt (3 / 4) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold rootMixStart
  rw [div_le_iff₀ (by positivity), div_le_iff₀ ha₀]
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left hs
    (show (0:ℝ) ≤ 38.6651 by norm_num)) ha.1 (by norm_num) (by positivity))
  apply Real.sqrt_le_iff.mpr
  exact ⟨by norm_num, by linarith only [hV]⟩

private lemma root_num_rate :
    1 / 1573.232 ≤ rootMixRate (rootA 1 1 4 8) (rootMaxStep 1 4) := by
  have h := root_num_exponent.1
  have ha : 0 < rootA 1 1 4 8 := by linarith only [h]
  unfold rootMixRate
  rw [root_num_ceiling, le_div_iff₀ (by positivity), Real.log_sqrt (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
  have ht : 6 / rootA 1 1 4 8 ^ 2 ≤ 6 / (0.1629213 : ℝ) ^ 2 := by gcongr
  linarith only [ht, Real.log_two_gt_d9, Real.log_three_lt_d9]

private lemma root_num_grid : convexUlaGradientGridCap 1 1 ≤ 3.1772838 := by
  have h : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 1.31607402 := by
    rw [one_div, Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
    rw [show (4 : ℝ) = (↑(4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hu := mul_le_mul root_num_sqrt h (by positivity) (by norm_num)
  norm_num [convexUlaGradientGridCap]
  linarith only [h, hu]

private lemma root_num_bias_of_time {T : ℝ} (ht : 128.43468 ≤ T) (ht' : T ≤ 128.43484) :
    let δ := rootLoss 1 T
    rootBias 1 (convexUlaGradientGridCap 1 1) (4 * δ / 5) (rootRetention T δ)
      (Real.exp 4) ≤ 4496177 := by
  intro δ
  have hd : 0 < 4 + 10 / 7 * (T + 2) * ((1 : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_one]
    linarith only [ht]
  have hd₁ : 0.00525388104 ≤ δ := by
    unfold δ rootLoss
    rw [le_div_iff₀ hd, NNReal.coe_one]
    linarith only [ht']
  have hd₂ : δ ≤ 0.00525388736 := by
    unfold δ rootLoss
    rw [div_le_iff₀ hd, NNReal.coe_one]
    linarith only [ht]
  have hg : 0.00002435456 ≤ 3 * δ / (5 * (T + 1)) := by
    rw [le_div_iff₀ (by linarith only [ht])]
    linarith only [hd₁, ht']
  have hs : 0.00001217728 ≤ 1 - Real.sqrt (rootRetention T δ) := by
    rw [le_sub_comm]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by unfold rootRetention; linarith only [hg]⟩
  have he : Real.sqrt (Real.exp 4) ≤ 7.389057 := by
    rw [← Real.exp_half, show (4 : ℝ) / 2 = 1 + 1 by norm_num, Real.exp_add]
    exact le_trans (mul_self_le_mul_self (Real.exp_nonneg _) Real.exp_one_lt_d9.le) (by norm_num)
  have hw : Real.sqrt (1 + 4 * δ / 5 * Real.sqrt (Real.exp 4)) ≤ 1.0154098 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, by linarith only [mul_le_mul hd₂ he (Real.sqrt_nonneg _) (by norm_num)]⟩
  unfold rootBias convexUlaBlockError
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hs), NNReal.coe_one]
  have hmain := mul_le_mul (mul_le_mul root_num_grid root_num_sqrt
    (Real.sqrt_nonneg _) (by norm_num)) hw (Real.sqrt_nonneg _) (by norm_num)
  linarith only [hmain, hs]

private lemma root_num_bias : (rootData 1 1 4 8).bias ≤ 4496177 := by
  have h := root_num_exponent
  have ha : 0 < rootA 1 1 4 8 := by linarith only [h.1]
  unfold rootData
  apply root_num_bias_of_time
  · refine le_trans (b := (75 / 22) / (0.1629214 : ℝ) ^ 2) (by norm_num) ?_
    gcongr
    exact h.2
  · refine le_trans (b := (75 / 22) / (0.1629213 : ℝ) ^ 2) ?_ (by norm_num)
    gcongr
    exact h.1

/-- Rational enclosures of the general constants for unit displacement, with
dimension and Lipschitz bound one and tail parameters η = 4 and b = 8. -/
theorem root_numerical (c x : E) (hx : ‖x - c‖ = 1) :
    let p := rootData 1 1 4 8
    rootMixStart p.a c x ≤ 38.6651 ∧ p.bias ≤ 4496177 ∧
      1 / 1573.232 ≤ rootMixRate p.a p.H ∧ 1 / 4 ≤ p.H :=
  ⟨root_num_start c x hx, root_num_bias, root_num_rate, root_num_ceiling.ge⟩

/-- Directed rounding of the logarithms for tolerance 1/100 and a fraction
0.914687 of that tolerance allocated to the stationary bias. -/
theorem root_numerical_log :
    Real.log (38.6651 / ((1 - 0.914687) * 0.01)) ≤ 10.72153601 ∧
      5.60517 ≤ 1 + Real.log (1 / 0.01) ∧ 1 + Real.log (1 / 0.01) ≤ 5.60518 := by
  have ht : Real.log (1 / 0.01) = 2 * (Real.log 2 + Real.log 5) := by
    rw [show (1 : ℝ) / 0.01 = 10 ^ 2 by norm_num, Real.log_pow, Real.log_ten_eq]
    norm_num
  refine ⟨?_, by linarith only [ht, Real.log_two_gt_d9, Real.log_five_gt_d9],
    by linarith only [ht, Real.log_two_lt_d9, Real.log_five_lt_d9]⟩
  have hr : Real.log 45000 = 2 * Real.log 3 + 3 * Real.log 2 + 4 * Real.log 5 := by
    rw [show (45000 : ℝ) = 3 ^ 2 * 2 ^ 3 * 5 ^ 4 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
  let y : ℝ := 38.6651 / ((1 - 0.914687) * 0.01)
  have hy : 0 < y := by unfold y; norm_num
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 - y / 45000) (by unfold y; norm_num) 5
  rw [sub_sub_cancel, Real.log_div hy.ne' (by norm_num), hr] at h
  have hu := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ, y] at hu ⊢
  linarith only [hu, Real.log_two_lt_d9, Real.log_five_lt_d9, Real.log_three_lt_d9]

end ULA.Convex
