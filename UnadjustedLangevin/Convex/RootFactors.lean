import UnadjustedLangevin.Convex.RootSecant
import UnadjustedLangevin.Convex.RootEstimate

set_option linter.style.header false

/-! # Explicit bounds for the time, bias and initialization factors -/

noncomputable section

open scoped NNReal

namespace ULA.Convex

/-- Twice the reciprocal of the one-block squared-distance gap. -/
def rootFactor (L : ℝ≥0) (T : ℝ) : ℝ := (10 / 3) * (T + 1) * (4 + 10 / 7 * (T + 2) * (L : ℝ))

private theorem root_gap_le (L : ℝ≥0) {T : ℝ} (hT : 0 < T) :
    let q := rootRetention T (rootLoss L T)
    1 / (1 - Real.sqrt q) ≤ rootFactor L T := by
  intro q
  obtain ⟨hd, hd'⟩ := rootLoss_bounds L hT
  obtain ⟨hq, hq'⟩ := rootRetention_bounds hT hd hd'
  change 0 < q at hq
  change q < 1 at hq'
  have hr : Real.sqrt q < 1 := by simpa using Real.sqrt_lt_sqrt hq.le hq'
  calc
    _ = (1 + Real.sqrt q) / (1 - q) := by
      apply (div_eq_div_iff (by linarith : 1 - Real.sqrt q ≠ 0)
        (by linarith : 1 - q ≠ 0)).mpr
      linarith only [Real.sq_sqrt hq.le]
    _ ≤ 2 / (1 - q) := by gcongr; linarith
    _ = _ := by
      unfold q rootRetention rootLoss rootFactor
      rw [sub_sub_cancel]
      field_simp
      ring

private theorem root_error_le (L : ℝ≥0) {G β : ℝ} (hG : 0 ≤ G)
    (hβ : β ≤ 1 / 5) :
    convexUlaBlockError L G β (Real.exp 4) ≤ 9 * (1 + 2 * (L : ℝ)) * G := by
  have he : Real.sqrt (Real.exp 4) ≤ 15 / 2 := by
    rw [← Real.exp_half, show (4 : ℝ) / 2 = 1 + 1 by norm_num, Real.exp_add]
    nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hh : Real.sqrt (1 + β * Real.sqrt (Real.exp 4)) ≤ Real.sqrt (1 + 1 / 5 * (15 / 2)) := by
    apply Real.sqrt_le_sqrt
    exact add_le_add le_rfl (mul_le_mul hβ he (Real.sqrt_nonneg _) (by norm_num))
  have hk : 4 * Real.sqrt 2 * Real.sqrt (1 + β * Real.sqrt (Real.exp 4)) ≤ 9 := by
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4 * Real.sqrt 2)).trans ?_
    have hs : (4 * Real.sqrt 2 * Real.sqrt (1 + 1 / 5 * (15 / 2))) ^ 2 ≤ (9 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith only [hs]
  unfold convexUlaBlockError
  linarith only [mul_le_mul_of_nonneg_right hk
    (show 0 ≤ (1 + 2 * (L : ℝ)) * G by positivity)]

/-- The time scale and accumulated first-order error use the same factor.
Its dependence on T is quadratic for fixed L. -/
theorem root_factor_bounds (L : ℝ≥0) {T hmax G : ℝ} (hT : 0 < T) (hh : 0 < hmax)
    (hG : 0 ≤ G) :
    let δ := rootLoss L T
    let q := rootRetention T δ
    let β := 4 * δ / 5
    (rootDecay q hmax)⁻¹ ≤ (1 + hmax) * rootFactor L T ∧
      1 / (1 - Real.sqrt q) ≤ rootFactor L T ∧
      rootBias L G β q (Real.exp 4) ≤ 9 * (1 + 2 * (L : ℝ)) * G * rootFactor L T := by
  intro δ q β
  obtain ⟨hd, hd'⟩ := rootLoss_bounds L hT
  obtain ⟨hq, hq'⟩ := rootRetention_bounds hT hd hd'
  change 0 < q at hq
  change q < 1 at hq'
  have hr : 0 < Real.sqrt q := by positivity
  have hr' : Real.sqrt q < 1 := by simpa using Real.sqrt_lt_sqrt hq.le hq'
  have hgap : 1 / (1 - Real.sqrt q) ≤ rootFactor L T := root_gap_le L hT
  refine ⟨?_, hgap, ?_⟩
  · have hl : 1 - Real.sqrt q ≤ -Real.log (Real.sqrt q) :=
      by linarith only [Real.log_le_sub_one_of_pos hr]
    unfold rootDecay
    rw [inv_div, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left
      ((one_div_le_one_div_of_le (sub_pos.mpr hr') hl).trans hgap) (by positivity)
  · unfold rootBias
    rw [div_eq_mul_one_div]
    have hβ : β ≤ 1 / 5 := by unfold β δ; linarith only [hd']
    exact mul_le_mul (root_error_le L hG hβ) hgap
      (one_div_nonneg.mpr (sub_nonneg.mpr hr'.le)) (by positivity)

/-- The prefactor before the start-dependent exponential is linear in
the inverse radial exponent, apart from the smoothing term exp(a). -/
theorem root_start_le (L : ℝ≥0) {T a : ℝ} (hT : 0 < T) (ha : 0 < a) :
    let δ := rootLoss L T
    let q := rootRetention T δ
    let β := 4 * δ / 5
    rootStart a β q (Real.exp 4) ≤ 18 * Real.exp a / a := by
  intro δ q β
  obtain ⟨hd, hd'⟩ := rootLoss_bounds L hT
  change 0 < δ at hd
  change δ ≤ 1 / 4 at hd'
  have hβ : β ≤ 1 / 5 := by unfold β; linarith only [hd']
  have hb : 0 ≤ β := by unfold β; positivity
  have hq : 17 / 20 ≤ q := by
    have he : 3 * δ / (5 * (T + 1)) ≤ 3 / 20 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hd', hT]
    unfold q rootRetention
    linarith only [he]
  have hq₀ : 0 < q := by linarith
  have hM : Real.exp 4 ≤ 56 := by
    rw [show (4 : ℝ) = 1 + 1 + (1 + 1) by norm_num, Real.exp_add, Real.exp_add]
    calc
      _ ≤ (2.72 * 2.72) * (2.72 * 2.72 : ℝ) := by
        have he : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
        gcongr
      _ ≤ _ := by norm_num
  have hbound : 4 * (1 + β) * (1 + Real.exp 4) ≤ 18 ^ 2 * q := by
    calc
      _ ≤ 4 * (1 + 1 / 5) * (1 + 56 : ℝ) := by gcongr
      _ ≤ _ := by linarith only [hq]
  have hpre : Real.sqrt (4 * (1 + β) / a ^ 2 * (1 + Real.exp 4)) ≤
      18 * Real.sqrt q / a := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [div_pow, mul_pow, Real.sq_sqrt hq₀.le, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hbound (sq_nonneg _)
  unfold rootStart
  rw [Real.exp_sub, Real.exp_log (by positivity : 0 < Real.sqrt q)]
  refine (mul_le_mul_of_nonneg_right hpre (by positivity :
    0 ≤ Real.exp a / Real.sqrt q)).trans_eq ?_
  field_simp

end ULA.Convex
