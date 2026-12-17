import UnadjustedLangevin.Convex.RootLowerBenchmark
import UnadjustedLangevin.Convex.ColdNecessary

set_option linter.style.header false

/-! # Integer size of the raw correlation lower bound at the benchmark -/

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal

namespace ULA.Convex

private lemma unit_correlation_scalar (W P t C : ℝ)
    (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ 1 / 8) (hC : 1 ≤ C) :
    let H := Real.exp 1 * (2 / Real.sqrt t)
    let R := 1 + H * C
    let q := 1 / (8 * (1 + R ^ 2))
    let B := (13/10) / q ^ 5
    coldLower W P B 4 t * (1 + Real.log (1 / 0.01)) / 0.01 ≤ 1 := by
  intro H R q B
  have hs : Real.sqrt t ≤ 2 / 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [ht']⟩
  have hH : 10 ≤ H := by
    have hh : 5 ≤ 2 / Real.sqrt t := (le_div_iff₀ (by positivity)).mpr (by linarith only [hs])
    exact (by norm_num : (10 : ℝ) ≤ 2 * 5).trans
      (mul_le_mul Real.exp_one_gt_two.le hh (by norm_num) (Real.exp_pos _).le)
  have hR : 11 ≤ R := by
    unfold R
    linarith only [mul_le_mul hH hC (by norm_num) (by linarith : 0 ≤ H)]
  have hq : q ≤ 1 / (2 ^ 9) := one_div_le_one_div_of_le (by norm_num)
    (by nlinarith only [hR, sq_nonneg (R - 11)])
  have hq₀ : 0 < q := by unfold q; positivity
  have hB : (2 : ℝ) ^ 45 ≤ B := by
    refine le_trans (b := (13 / 10) / (1 / (2 : ℝ) ^ 9) ^ 5) (by norm_num) ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hq₀.le hq 5)
  have hlog : 30 ≤ Real.log B := by
    have h := Real.log_le_log (by positivity) hB
    rw [Real.log_pow] at h
    push_cast at h
    linarith only [h, Real.log_two_gt_d9]
  have hden : 240 ≤ coldIntercept P 4 t / W + Real.log B / t := by
    apply le_add_of_nonneg_of_le (by unfold coldIntercept; positivity)
    exact (le_div_iff₀ ht).mpr (by linarith only [ht', hlog])
  have hc : coldLower W P B 4 t ≤ 1 / 960 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hden])
  have hl : 1 + Real.log (1 / 0.01) ≤ 6 := by
    rw [show (1 : ℝ) / 0.01 = 10 ^ 2 by norm_num, Real.log_pow, Real.log_ten_eq]
    push_cast
    linarith only [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have h₀ : 0 ≤ 1 + Real.log (1 / 0.01) :=
    add_nonneg zero_le_one (Real.log_nonneg (by norm_num))
  exact (div_le_div_of_nonneg_right (mul_le_mul hc hl h₀ (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 0.01)).trans (by norm_num)

local notation "E" => EuclideanSpace ℝ (Fin 1)

/-- The raw logarithmic estimate rounds up to exactly one step, before
combining it with the spread and mean tests. -/
theorem unit_flat_correlation_count (c x : E) :
    let u := coldLowerFactor (displacedFlatPotential 1 c) 1 c x 0.25 *
      (1 + Real.log (1 / 0.01)) / 0.01
    0 < u ∧ u ≤ 1 := by
  intro u
  obtain ⟨hc, hd, hl, hz, hm⟩ := unit_flat_inputs c
  have hR : coldRadius (displacedFlatPotential 1 c) c = 1 := (unit_flat_scale c).1
  have hD : coldStepSlope 1 1 1 = 4 := by norm_num [coldStepSlope]
  have he : coldWindow 1 1 1 = 0.25 := by norm_num [coldWindow, coldStepSlope]
  have hp := (convex_ula_cold_lower_explicit _ 1 (by norm_num) hc hd hl hz c hm x).2.2.2.1
  simp only [finrank_euclideanSpace_fin, Nat.cast_one, NNReal.coe_one, hR, he] at hp
  have hlog : 0 ≤ Real.log (1 / 0.01) := Real.log_nonneg (by norm_num)
  refine ⟨by unfold u; positivity, ?_⟩
  obtain ⟨_, hu, _⟩ := convex_gibbs_ula_cold_stay_explicit _ 1 hc hd hl hz x c hm
  have hC := (convex_ula_cold_bump_explicit _ hd hz x).1
  unfold u coldLowerFactor
  simp only [finrank_euclideanSpace_fin, Nat.cast_one, NNReal.coe_one, hR, hD,
    Fintype.card_fin, pow_one]
  apply unit_correlation_scalar _ _ _ _ _ _ _ hC
  · norm_num [coldFloor]
  · positivity
  · exact (min_le_left _ _).trans (by norm_num)

end ULA.Convex
