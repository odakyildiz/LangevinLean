import UnadjustedLangevin.Convex.IterationComplexity
import Mathlib.Analysis.Complex.ExponentialBounds

set_option linter.style.header false

/-! # Dimension dependence of the ULA radial moment and drift estimates -/

noncomputable section

open scoped NNReal

namespace ULA.Convex

private lemma radialRate_inv_le {η P u : ℝ}
    (hη : 0 < η) (hP : 10000 ≤ P) (hr : η⁻¹ ≤ P) (hu : η / 128 ≤ u) :
    (convexUlaRadialRate η u)⁻¹ ≤ P ^ 3 := by
  have hP₀ : 0 < P := by linarith
  have hmin : η ^ 2 / 4096 ≤ convexUlaRadialRate η u := by
    unfold convexUlaRadialRate
    nlinarith only [mul_le_mul_of_nonneg_right hu hη.le]
  calc
    _ ≤ (η ^ 2 / 4096)⁻¹ := inv_anti₀ (by positivity) hmin
    _ = 4096 * (η⁻¹) ^ 2 := by field_simp
    _ ≤ P * P ^ 2 := by gcongr; linarith
    _ = _ := by ring

private lemma radialRadius_exp_le {η P u : ℝ} {d : ℕ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ η / 64)
    (hP : 10000 ≤ P) (he : Real.exp (d : ℝ) ≤ P) :
    Real.exp (u * Real.sqrt (1 + convexUlaDriftRadius d η 1 ^ 2)) ≤ P ^ 2 := by
  let R := convexUlaDriftRadius d η 1
  have hd₀ : 0 ≤ (d : ℝ) := by positivity
  have hR : 1 ≤ R := le_max_left _ _
  have hs : Real.sqrt (1 + R ^ 2) ≤ 1 + R :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hR]⟩
  have hscaled : η * R ≤ 64 * d + 2 := by
    dsimp only [R, convexUlaDriftRadius]
    rw [mul_max_of_nonneg _ _ hη.le, mul_max_of_nonneg _ _ hη.le,
      mul_div_cancel₀ _ hη.ne', mul_div_cancel₀ _ hη.ne']
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  apply (Real.exp_le_exp.mpr (show u * Real.sqrt (1 + R ^ 2) ≤ (d : ℝ) + 1 from ?_)).trans
  · rw [Real.exp_add, sq]
    exact mul_le_mul he (by linarith [Real.exp_one_lt_three]) (Real.exp_nonneg _)
      (by linarith)
  · apply (mul_le_mul_of_nonneg_left hs hu).trans
    apply (mul_le_mul_of_nonneg_right hu' (by linarith : 0 ≤ 1 + R)).trans
    linarith only [hscaled, hη1]

private lemma radialBudget_le {η P u h : ℝ} {d : ℕ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hu : η / 128 ≤ u) (hu' : u ≤ η / 64)
    (hh : h ≤ 1 / 2) (hP : 10000 ≤ P) (hd : (d : ℝ) ≤ P)
    (he : Real.exp (d : ℝ) ≤ P) (hr : η⁻¹ ≤ P) :
    0 ≤ convexUlaDriftBudget d η 1 h u ∧ convexUlaDriftBudget d η 1 h u ≤ P ^ 10 := by
  let m := 2 * u ^ 2 + 2 * u * (d : ℝ)
  let k := convexUlaRadialRate η u
  have hP₁ : 1 ≤ P := by linarith
  have hP₀ : 0 < P := by linarith
  have hu₀ : 0 < u := by linarith
  have hu₁ : u ≤ 1 / 2 := by linarith
  have hk : 0 < k := by unfold k convexUlaRadialRate; positivity
  have hk₁ : k ≤ 1 := by
    unfold k convexUlaRadialRate
    nlinarith only [hη1, hu₁, hu₀]
  have hm : 0 ≤ m := by unfold m; positivity
  have hm₁ : m ≤ (d : ℝ) + 1 := by
    unfold m
    nlinarith only [hu₀, hu₁, mul_le_mul_of_nonneg_right hu₁ (Nat.cast_nonneg (α := ℝ) d)]
  have hmP : m ≤ 2 * P := by linarith only [hm₁, hd, hP₁]
  have hmexp : Real.exp (h * m) ≤ P ^ 2 := by
    apply (Real.exp_le_exp.mpr (show h * m ≤ (d : ℝ) + 1 by
      nlinarith only [hh, hm, hm₁])).trans
    rw [Real.exp_add, sq]
    exact mul_le_mul he (by linarith [Real.exp_one_lt_three]) (Real.exp_nonneg _) hP₀.le
  have hkexp : Real.exp (k * h) ≤ P :=
    (Real.exp_le_exp.mpr (show k * h ≤ 1 by nlinarith only [hk, hk₁, hh])).trans
      (by linarith [Real.exp_one_lt_three])
  have hsum : m * Real.exp (h * m) + k ≤ P ^ 4 := by
    calc
      _ ≤ 2 * P * P ^ 2 + P ^ 3 := add_le_add
        (mul_le_mul hmP hmexp (Real.exp_nonneg _) (by positivity))
        (hk₁.trans (one_le_pow₀ hP₁))
      _ = P ^ 3 * 3 := by ring
      _ ≤ P ^ 3 * P := by gcongr; linarith
      _ = _ := by ring
  have hradius := radialRadius_exp_le hη hη1 hu₀.le hu' hP he
  have hinv : k⁻¹ ≤ P ^ 3 := radialRate_inv_le hη hP hr hu
  dsimp only [convexUlaDriftBudget, convexUlaDriftIncrement]
  rw [div_eq_mul_inv]
  change 0 ≤ (m * Real.exp (h * m) + k) * _ * Real.exp (k * h) * k⁻¹ ∧ _
  constructor
  · positivity
  · calc
      _ ≤ P ^ 4 * P ^ 2 * P * P ^ 3 := mul_le_mul
        (mul_le_mul (mul_le_mul hsum hradius (Real.exp_nonneg _) (by positivity))
          hkexp (Real.exp_nonneg _) (by positivity)) hinv (by positivity) (by positivity)
      _ = _ := by ring

/-- The drift budgets and reciprocal block drift gap are polynomial in an envelope
containing the inverse coercivity rate and the exponential of the dimension. -/
theorem convex_dimension_drift (d : ℕ) (L : ℝ≥0) (η P : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hP : 10000 ≤ P) (hd : (d : ℝ) ≤ P) (he : Real.exp (d : ℝ) ≤ P) (hr : η⁻¹ ≤ P) :
    let a := convexUlaRadialExponent η
    let hmax := convexUlaMaxStep L η
    let γ := convexUlaBlockGamma η
    let B := convexUlaDriftBudget d η 1 hmax a
    let M := convexUlaRadialMoment d L η 1
    0 ≤ B ∧ B ≤ P ^ 16 ∧ 0 ≤ M ∧ M ≤ P ^ 16 ∧ 0 ≤ γ ∧ γ < 1 ∧ (1 - γ)⁻¹ ≤ P ^ 4 := by
  let a := convexUlaRadialExponent η
  let k := convexUlaRadialRate η a
  have hP₁ : 1 ≤ P := by linarith
  have hP₀ : 0 < P := by linarith
  have ha : a = η / 128 := rfl
  have hh : convexUlaMaxStep L η ≤ 1 / 2 := min_le_left _ _
  obtain ⟨hB₀, hB⟩ := radialBudget_le (u := a) hη hη1 ha.ge (by linarith) hh hP hd he hr
  obtain ⟨hB₂₀, hB₂⟩ :=
    radialBudget_le (u := 2 * a) hη hη1 (by linarith) (by linarith) hh hP hd he hr
  have hπ₀ : 0 ≤ convexUlaGibbsMoment d η 1 := by unfold convexUlaGibbsMoment; positivity
  have hπ : convexUlaGibbsMoment d η 1 ≤ P ^ 2 := by
    have ht : (2 : ℝ) ^ d ≤ P := by
      apply (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le d).trans
      rw [← Real.exp_nat_mul, mul_one]
      exact he
    have he₁ : Real.exp (2 * a + 1 / 2) ≤ P :=
      (Real.exp_le_exp.mpr (by linarith : 2 * a + 1 / 2 ≤ 1)).trans
        (by linarith [Real.exp_one_lt_three])
    rw [sq]
    exact mul_le_mul ht he₁ (Real.exp_nonneg _) hP₀.le
  have hk : 0 < k := by unfold k a convexUlaRadialRate convexUlaRadialExponent; positivity
  refine ⟨hB₀, hB.trans (pow_le_pow_right₀ hP₁ (by decide)), add_nonneg hπ₀ hB₂₀,
    ?_, Real.exp_nonneg _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hk), ?_⟩
  · calc
      _ ≤ P ^ 10 + P ^ 10 :=
        add_le_add (hπ.trans (pow_le_pow_right₀ hP₁ (by decide))) hB₂
      _ = P ^ 10 * 2 := by ring
      _ ≤ P ^ 10 * P := by gcongr; linarith
      _ = P ^ 11 := by ring
      _ ≤ _ := pow_le_pow_right₀ hP₁ (by decide)
  · have hk₁ : k ≤ 1 := by
      unfold k convexUlaRadialRate
      nlinarith only [ha, hη, hη1]
    have hkexp : Real.exp k ≤ P :=
      (Real.exp_le_exp.mpr hk₁).trans (by linarith [Real.exp_one_lt_three])
    have hgap := ula_uniform_drift_budget hk zero_le_one zero_lt_one le_rfl
    simp only [mul_one, one_mul, div_eq_mul_inv] at hgap
    calc
      _ ≤ Real.exp k * k⁻¹ := hgap
      _ ≤ P * P ^ 3 := mul_le_mul hkexp (radialRate_inv_le hη hP hr ha.ge)
        (by positivity) hP₀.le
      _ = _ := by ring

end ULA.Convex
