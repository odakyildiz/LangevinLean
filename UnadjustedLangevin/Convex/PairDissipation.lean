import UnadjustedLangevin.Convex.IterationComplexity

set_option linter.style.header false

/-! # Dissipation of a synchronous ULA pair

Cocoercivity bounds the squared change of the separation vector by the
loss of its squared norm. Consequently a decrease of its mean projection
forces a decrease of the mean square separation. -/

noncomputable section

open MeasureTheory Set
open scoped NNReal RealInnerProductSpace

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem ula_pair_step (x y ξ : E) (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1) :
    let z := malaProposal U h x ξ - malaProposal U h y ξ
    ‖z - (x - y)‖ ^ 2 ≤ h * (L : ℝ) * (‖x - y‖ ^ 2 - ‖z‖ ^ 2) := by
  let v := x - y
  let g := gradient U x - gradient U y
  have he : malaProposal U h x ξ - malaProposal U h y ξ = v - h • g := by
    unfold malaProposal v g
    rw [smul_sub]
    abel
  have hco : ‖g‖ ^ 2 ≤ (L : ℝ) * ⟪v, g⟫ := by
    rw [real_inner_comm]
    exact convex_gradient_cocoercive U L hconv hU hLip x y
  dsimp only
  rw [he]
  change ‖v - h • g - v‖ ^ 2 ≤ h * (L : ℝ) * (‖v‖ ^ 2 - ‖v - h • g‖ ^ 2)
  rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_sub_sq_real v (h • g),
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg hh.le, mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left hco (sq_nonneg h),
    mul_le_mul_of_nonneg_right hstep (mul_nonneg (sq_nonneg h) (sq_nonneg ‖g‖))]

/-- The squared displacement of the separation vector is bounded by the
total loss of squared separation multiplied by the elapsed time and L. -/
theorem ula_pair_dissipation (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (n : ℕ) (x y : E) (w : ℕ → E) :
    let z := synchronousPosition U h x w n - synchronousPosition U h y w n
    ‖z - (x - y)‖ ^ 2 ≤ (n : ℝ) * h * (L : ℝ) * (‖x - y‖ ^ 2 - ‖z‖ ^ 2) := by
  let v (i : ℕ) := synchronousPosition U h x w i - synchronousPosition U h y w i
  let D (i : ℕ) := v (i + 1) - v i
  have hsum : (∑ i ∈ Finset.range n, ‖D i‖ ^ 2) ≤
      h * (L : ℝ) * (‖v 0‖ ^ 2 - ‖v n‖ ^ 2) := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, h * (L : ℝ) * (‖v i‖ ^ 2 - ‖v (i + 1)‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ ula_pair_step (synchronousPosition U h x w i)
          (synchronousPosition U h y w i) (w i) U L hconv hU hLip hh hstep
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i ↦ ‖v i‖ ^ 2)]
  have he : ∑ i ∈ Finset.range n, D i = v n - v 0 := Finset.sum_range_sub v n
  have hsq : (∑ i ∈ Finset.range n, ‖D i‖) ^ 2 ≤
      (n : ℝ) * ∑ i ∈ Finset.range n, ‖D i‖ ^ 2 := by
    simpa only [Finset.card_range] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i ↦ ‖D i‖))
  change ‖v n - v 0‖ ^ 2 ≤ (n : ℝ) * h * (L : ℝ) * (‖v 0‖ ^ 2 - ‖v n‖ ^ 2)
  rw [← he, mul_assoc (n : ℝ) h, mul_assoc]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (Finset.range n) D) 2).trans
    (hsq.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg n)))

private theorem pair_loss_of_projection (v z : E) (t δ : ℝ) (hδ : 0 < δ)
    (hbudget : 4 * t * δ ≤ 1) (hn : ‖z‖ ≤ ‖v‖)
    (hdiss : ‖z - v‖ ^ 2 ≤ t * (‖v‖ ^ 2 - ‖z‖ ^ 2)) :
    ‖z‖ ^ 2 ≤ (1 - 3 * δ) * ‖v‖ ^ 2 + 4 * δ * ⟪v, z⟫ := by
  have hs : 0 ≤ ‖v‖ ^ 2 - ‖z‖ ^ 2 := sub_nonneg.mpr
    (pow_le_pow_left₀ (norm_nonneg _) hn 2)
  have h : 4 * δ * ‖z - v‖ ^ 2 ≤ ‖v‖ ^ 2 - ‖z‖ ^ 2 := by
    apply (mul_le_mul_of_nonneg_left hdiss (by positivity : 0 ≤ 4 * δ)).trans
    linarith only [mul_le_mul_of_nonneg_right hbudget hs]
  have hy := sq_nonneg ‖(1 / 2 : ℝ) • v - z‖
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_left,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hy
  rw [norm_sub_rev z v, norm_sub_sq_real] at h
  linarith only [h, mul_nonneg hδ.le hy]

/-- A reduction by one half in mean projection implies strict contraction
of the synchronous mean square distance over the same period. -/
theorem ula_pair_compact_loss (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (n : ℕ) (x y : E) (δ : ℝ) (hδ : 0 < δ)
    (hbudget : 4 * ((n : ℝ) * h * (L : ℝ)) * δ ≤ 1)
    (hmean : (∫ w, ⟪x - y, synchronousPosition U h x w n - synchronousPosition U h y w n⟫
      ∂synchronousGaussian) ≤ ‖x - y‖ ^ 2 / 2) :
    (∫ w, ‖synchronousPosition U h x w n - synchronousPosition U h y w n‖ ^ 2
      ∂synchronousGaussian) ≤ (1 - δ) * ‖x - y‖ ^ 2 := by
  let v := x - y
  let z (w : ℕ → E) := synchronousPosition U h x w n - synchronousPosition U h y w n
  have hz : Measurable z := by
    have hm (a : E) : Measurable (fun w ↦ synchronousPosition U h a w n) :=
      (synchronousPosition_measurable U L hLip h n).comp (measurable_const.prodMk measurable_id)
    exact (hm x).sub (hm y)
  have hn (w : ℕ → E) : ‖z w‖ ≤ ‖v‖ := by
    have hp := synchronousPosition_nonexpansive U L hconv hU hLip h hh.le
      (by linarith only [hstep]) w n
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hp.dist_le_mul x y
  have hi : Integrable z synchronousGaussian :=
    Integrable.of_bound hz.aestronglyMeasurable ‖v‖ (ae_of_all _ hn)
  have hsq : Integrable (fun w ↦ ‖z w‖ ^ 2) synchronousGaussian := by
    apply Integrable.of_bound ((hz.norm.pow_const 2).aestronglyMeasurable) (‖v‖ ^ 2)
    exact ae_of_all _ fun w ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hn w) 2
  have hp := (hi.const_inner (𝕜 := ℝ) v).const_mul (4 * δ)
  calc
    _ ≤ ∫ w, ((1 - 3 * δ) * ‖v‖ ^ 2 + 4 * δ * ⟪v, z w⟫) ∂synchronousGaussian :=
      integral_mono hsq ((integrable_const _).add hp) fun w ↦
        pair_loss_of_projection v (z w) _ δ hδ hbudget (hn w)
          (ula_pair_dissipation U L hconv hU hLip hh hstep n x y w)
    _ ≤ _ := by
      rw [integral_add (integrable_const _) hp, integral_const, probReal_univ,
        one_smul, integral_const_mul]
      change (1 - 3 * δ) * ‖v‖ ^ 2 +
        4 * δ * (∫ w, ⟪v, z w⟫ ∂synchronousGaussian) ≤ (1 - δ) * ‖v‖ ^ 2
      change (∫ w, ⟪v, z w⟫ ∂synchronousGaussian) ≤ ‖v‖ ^ 2 / 2 at hmean
      linarith only [mul_le_mul_of_nonneg_left hmean hδ.le]

end ULA.Convex
