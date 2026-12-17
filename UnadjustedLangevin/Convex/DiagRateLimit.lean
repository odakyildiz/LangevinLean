import UnadjustedLangevin.Convex.ColdUnbounded

set_option linter.style.header false

/-! # Leading iteration coefficient from two quantitative inequalities -/

noncomputable section

open Filter
open scoped Topology

namespace ULA.Convex

private lemma eventually_cold_log_gt (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 ∧ C < Real.log (1 / ε) := by
  have ht : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const zero_lt_one,
    ht.eventually_lt_const (Real.exp_pos (-C))] with ε hε h₁ hsmall
  have he : 0 < ε := hε
  refine ⟨he, h₁, ?_⟩
  rw [one_div, Real.log_inv]
  have hl := Real.log_lt_log he (show ε < Real.exp (-C) from hsmall)
  rw [Real.log_exp] at hl
  linarith only [hl]

/-- The constants lost inside the logarithm and the rounding of the count
do not contribute to the leading coefficient. The logarithmic constants may
depend on the chosen relative slack. -/
theorem cold_limit_of_envelopes {b r : ℝ} {N : ℝ → ℕ} (hb : 0 < b) (hr : 0 < r)
    (bounds : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      b * (1 - δ) * (Real.log (1 / ε) - K) ≤ r * ε * (N ε : ℝ) ∧
      r * ε * (N ε : ℝ) ≤ b * (1 + δ) * (Real.log (1 / ε) + K) + r * ε) :
    Tendsto (fun ε : ℝ ↦ ε * (N ε : ℝ) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 (b / r)) := by
  apply tendsto_order.mpr
  constructor
  · intro u hu
    have hg := sub_pos.mpr ((lt_div_iff₀ hr).mp hu)
    let δ := min ((b - u * r) / (2 * b)) (1 / 2)
    have hδ : 0 < δ := by unfold δ; positivity
    have hδ' : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hd : 0 < b * (1 - δ) - u * r := by
      have hx := (le_div_iff₀ (show 0 < 2 * b by positivity)).mp
        (show δ ≤ (b - u * r) / (2 * b) from min_le_left _ _)
      linarith only [hx, hg]
    obtain ⟨K, _, h⟩ := bounds δ hδ hδ'
    filter_upwards [h, eventually_cold_log_gt (b * (1 - δ) * K / (b * (1 - δ) - u * r))]
      with ε hε hl
    have hp := Real.log_pos ((one_lt_div hl.1).mpr hl.2.1)
    have hs := (div_lt_iff₀ hd).mp hl.2.2
    rw [lt_div_iff₀ hp]
    apply (mul_lt_mul_iff_right₀ hr).mp
    linarith only [hε.1, hs]
  · intro u hu
    have hg := sub_pos.mpr ((div_lt_iff₀ hr).mp hu)
    let δ := min ((u * r - b) / (2 * b)) (1 / 2)
    have hδ : 0 < δ := by unfold δ; positivity
    have hδ' : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hd : 0 < u * r - b * (1 + δ) := by
      have hx := (le_div_iff₀ (show 0 < 2 * b by positivity)).mp
        (show δ ≤ (u * r - b) / (2 * b) from min_le_left _ _)
      linarith only [hx, hg]
    obtain ⟨K, _, h⟩ := bounds δ hδ hδ'
    filter_upwards [h, eventually_cold_log_gt ((b * (1 + δ) * K + r) / (u * r - b * (1 + δ)))]
      with ε hε hl
    have hp := Real.log_pos ((one_lt_div hl.1).mpr hl.2.1)
    have hs := (div_lt_iff₀ hd).mp hl.2.2
    rw [div_lt_iff₀ hp]
    apply (mul_lt_mul_iff_right₀ hr).mp
    linarith only [hε.2, hs, mul_lt_mul_of_pos_left hl.2.1 hr]

end ULA.Convex
