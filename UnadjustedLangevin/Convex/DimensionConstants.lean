import UnadjustedLangevin.Convex.IterationComplexity
import Mathlib.Analysis.Complex.ExponentialBounds

set_option linter.style.header false

/-! # Bounding the last-iterate constants and the cost of a single fixed step

Write W = exp(P^80), where P bounds the dimension, inverse growth rate and volume
factors. The proof keeps the geometric decay, bias, step ceiling and initialization
separate until the last calculation. -/

noncomputable section

open scoped NNReal

namespace ULA.Convex

private lemma root_le_large {x y : ℝ} (hy : 1 ≤ y) (h : x ≤ y) :
    Real.sqrt x ≤ y :=
  (Real.sqrt_le_left (by linarith)).2 (h.trans (le_self_pow₀ hy (by decide)))

private lemma fourthRoot_le_large {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) (h : x ≤ y) :
    x ^ (1 / 4 : ℝ) ≤ y := by
  calc
    _ ≤ y ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hx h (by norm_num)
    _ ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
    _ = y := Real.rpow_one _

/-- Coarse polynomial cap used in bounding the cost over a finite time interval. -/
lemma convex_gradient_grid_cap_le (d : ℕ) (L : ℝ≥0) {W : ℝ} (hW : 10 ≤ W)
    (hd : (d : ℝ) ≤ W) (hL : (L : ℝ) ≤ W) :
    convexUlaGradientGridCap d L ≤ W ^ 7 := by
  have h1 : 1 ≤ W := by linarith
  have hp : 0 < W := by linarith
  have h2 : (d : ℝ) + 2 ≤ W ^ 2 := by nlinarith
  have h3 : (3 : ℝ) ≤ W := by linarith
  have hx : ((L : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) + 2)) ^ (1 / 4 : ℝ) ≤ W ^ 5 := by
    apply fourthRoot_le_large (by positivity) (one_le_pow₀ h1)
    calc
      _ ≤ W ^ 2 * W * W ^ 2 := by gcongr
      _ = _ := by ring
  have hy : (3 * (d : ℝ) ^ 2) ^ (1 / 4 : ℝ) ≤ W ^ 3 := by
    apply fourthRoot_le_large (by positivity) (one_le_pow₀ h1)
    rw [pow_succ' W 2]
    gcongr
  have hs : Real.sqrt 2 ≤ W := root_le_large h1 (by linarith)
  unfold convexUlaGradientGridCap
  calc
    _ ≤ W * (W ^ 5 + W * W ^ 3) := by gcongr
    _ = W ^ 6 + W ^ 5 := by ring
    _ ≤ W ^ 6 + W ^ 6 := by gcongr; norm_num
    _ ≤ W ^ 7 := by rw [pow_succ W 6]; nlinarith [show 0 ≤ W ^ 6 by positivity]

private lemma dimension_decay {q W : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hW : 10 ≤ W) (hq : (1 - q)⁻¹ ≤ W) :
    0 < 1 - convexUlaBlockFactor q ∧
    (1 - convexUlaBlockFactor q)⁻¹ ≤ W ^ 2 ∧ (convexUlaDecayRate q)⁻¹ ≤ W ^ 3 := by
  have hs : Real.sqrt q < 1 := (Real.sqrt_lt' (by norm_num)).2 (by linarith)
  have ht : 0 < convexUlaBlockFactor q := by unfold convexUlaBlockFactor; positivity
  have ht' : 0 < 1 - convexUlaBlockFactor q := by unfold convexUlaBlockFactor; linarith
  have hdiff : 1 - q ≤ 4 * (1 - convexUlaBlockFactor q) := by
    unfold convexUlaBlockFactor
    nlinarith [Real.sq_sqrt hq₀, sq_nonneg (1 - Real.sqrt q)]
  have hti : (1 - convexUlaBlockFactor q)⁻¹ ≤ W ^ 2 := by
    calc
      _ ≤ 4 * (1 - q)⁻¹ := by
        rw [← one_div, ← div_eq_mul_inv]
        exact (div_le_div_iff₀ ht' (by linarith)).2 (by linarith)
      _ ≤ 4 * W := by gcongr
      _ ≤ _ := by nlinarith
  have hc : (1 - convexUlaBlockFactor q) / 2 ≤ convexUlaDecayRate q := by
    unfold convexUlaDecayRate
    linarith [Real.log_le_sub_one_of_pos ht]
  refine ⟨ht', hti, ?_⟩
  calc
    _ ≤ ((1 - convexUlaBlockFactor q) / 2)⁻¹ := inv_anti₀ (by positivity) hc
    _ = 2 * (1 - convexUlaBlockFactor q)⁻¹ := by rw [inv_div, div_eq_mul_inv]
    _ ≤ 2 * W ^ 2 := by gcongr
    _ ≤ W ^ 3 := by nlinarith [mul_nonneg (show 0 ≤ W - 2 by linarith) (sq_nonneg W)]

private lemma dimension_prefactor (L : ℝ≥0) {G a β q M W : ℝ}
    (hW : 10 ≤ W) (hL : (L : ℝ) ≤ W) (hG₀ : 0 ≤ G) (hG : G ≤ W ^ 7)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hi : a⁻¹ ≤ W ^ 2)
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hM : 0 ≤ M) (hM₁ : M ≤ W ^ 16)
    (ht : (1 - convexUlaBlockFactor q)⁻¹ ≤ W ^ 2) :
    convexUlaUpperConstant L G a β q M ≤ W ^ 40 := by
  have h1 : 1 ≤ W := by linarith
  have hp : 0 < W := by linarith
  have h2 : (2 : ℝ) ≤ W := by linarith
  have h4 : (4 : ℝ) ≤ W := by linarith
  have hs : Real.sqrt 2 ≤ W := root_le_large h1 h2
  have hu : 1 + M ≤ W ^ 17 := by
    rw [pow_succ W 16]
    nlinarith [show 1 ≤ W ^ 16 from one_le_pow₀ h1]
  have hv : 1 + β * Real.sqrt M ≤ W ^ 17 := by
    have h : β * Real.sqrt M ≤ 1 * W ^ 16 :=
      mul_le_mul hβ₁ (root_le_large (one_le_pow₀ h1) hM₁) (Real.sqrt_nonneg _) zero_le_one
    rw [pow_succ W 16]
    nlinarith [show 1 ≤ W ^ 16 from one_le_pow₀ h1]
  unfold convexUlaUpperConstant
  refine max_le (one_le_pow₀ h1) (max_le ?_ ?_)
  · have he : Real.exp (a - Real.log (convexUlaBlockFactor q)) ≤ W := by
      have hhalf : 1 / 2 ≤ convexUlaBlockFactor q := by
        unfold convexUlaBlockFactor
        linarith [Real.sqrt_nonneg q]
      rw [Real.exp_sub, Real.exp_log (by linarith)]
      apply (div_le_iff₀ (by linarith)).2
      have hl : Real.exp a ≤ Real.exp 1 := Real.exp_le_exp.mpr ha₁
      nlinarith [Real.exp_one_lt_three]
    have hr : 4 * (1 + β) / a ^ 2 * (1 + M) ≤ W ^ 23 := by
      rw [div_eq_mul_inv, ← inv_pow]
      calc
        _ ≤ W * W * (W ^ 2) ^ 2 * W ^ 17 := by
          have : 1 + β ≤ W := by linarith
          gcongr
        _ = _ := by ring
    unfold convexUlaStartConstant
    calc
      _ ≤ W ^ 23 * W := mul_le_mul (root_le_large (one_le_pow₀ h1) hr) he
        (Real.exp_nonneg _) (by positivity)
      _ = W ^ 24 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  · have hx : 1 + 2 * (L : ℝ) ≤ W ^ 2 := by nlinarith
    have hy := root_le_large (one_le_pow₀ h1) hv
    have hD : 0 ≤ convexUlaBlockError L G β M := by unfold convexUlaBlockError; positivity
    rw [div_eq_mul_inv]
    apply (mul_le_mul_of_nonneg_left ht hD).trans
    unfold convexUlaBlockError
    calc
      _ ≤ (W ^ 2 * (W * W ^ 7 * W)) * W ^ 17 * W ^ 2 := by gcongr
      _ = W ^ 30 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)

/-- Cost of the contraction gap in the stationary error and in the elapsed mixing time. -/
theorem convex_dimension_constants (d : ℕ) (L : ℝ≥0) {η P β q M : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) (hr : η⁻¹ ≤ P) (hP : 10000 ≤ P)
    (hd : (d : ℝ) ≤ P) (hL : (L : ℝ) ≤ P) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hq : (1 - q)⁻¹ ≤ Real.exp (P ^ 80))
    (hM : 0 ≤ M) (hM₁ : M ≤ P ^ 16) :
    let a := convexUlaRadialExponent η
    let W := Real.exp (P ^ 80)
    convexUlaUpperConstant L (convexUlaGradientGridCap d L) a β q M ≤ W ^ 40 ∧
      (convexUlaDecayRate q)⁻¹ ≤ W ^ 3 := by
  let W := Real.exp (P ^ 80)
  have hp : 1 ≤ P := by linarith
  have hle : P ≤ W := (le_self_pow₀ hp (by decide : 80 ≠ 0)).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hW : 10 ≤ W := by linarith
  obtain ⟨_, ht, hc⟩ := dimension_decay hq₀ hq₁ hW hq
  have hi : (convexUlaRadialExponent η)⁻¹ ≤ W ^ 2 := by
    rw [convexUlaRadialExponent, inv_div, div_eq_mul_inv, sq]
    have : (128 : ℝ) ≤ W := by linarith
    exact mul_le_mul this (hr.trans hle) (by positivity) (by linarith)
  exact ⟨dimension_prefactor L hW (hL.trans hle)
    (by unfold convexUlaGradientGridCap; positivity)
    (convex_gradient_grid_cap_le d L hW (hd.trans hle) (hL.trans hle))
    (by unfold convexUlaRadialExponent; positivity)
    (by unfold convexUlaRadialExponent; linarith) hi hβ hβ₁ hM
    (hM₁.trans (pow_le_pow_left₀ (by linarith) hle 16)) ht, hc⟩

end ULA.Convex
