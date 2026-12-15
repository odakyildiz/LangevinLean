import UnadjustedLangevin.Convex.PairLocal

set_option linter.style.header false

/-! # Local mean-square contraction with an adjustable exponent

A shift estimate over short distances extends to all pairs by bisecting
segments and using convexity of the radial weight. Expanding the squared
change of the separation gives the loss without a Cauchy--Schwarz step.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Average the two orientations of a local squared estimate. At each
bisection the estimate with the averaged weight has the same constant. -/
theorem dyadic_weighted_bound (m W : E → ℝ) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 < R)
    (hmid : ∀ x y, W (midpoint ℝ x y) ≤ (W x + W y) / 2)
    (hloc : ∀ x y, ‖x - y‖ ^ 2 ≤ R →
      (m x - m y) ^ 2 ≤ C * ‖x - y‖ ^ 2 * W y) (x y : E) :
    (m x - m y) ^ 2 ≤ C * ‖x - y‖ ^ 2 * ((W x + W y) / 2) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖x - y‖ ^ 2 / R) (by norm_num : (1 : ℝ) < 4)
  have hxy : ‖x - y‖ ^ 2 ≤ 4 ^ k * R := (div_lt_iff₀ hR).mp hk |>.le
  clear hk
  induction k generalizing x y with
  | zero =>
    simp only [pow_zero, one_mul] at hxy
    have h₁ := hloc x y hxy
    have h₂ := hloc y x (by rw [norm_sub_rev]; exact hxy)
    rw [norm_sub_rev, sub_sq_comm (m y)] at h₂
    linarith only [h₁, h₂]
  | succ k ih =>
    let z := midpoint ℝ x y
    have hx : ‖x - z‖ ^ 2 = ‖x - y‖ ^ 2 / 4 := by
      rw [← dist_eq_norm, dist_left_midpoint, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
        dist_eq_norm]
      ring
    have hy : ‖y - z‖ ^ 2 = ‖x - y‖ ^ 2 / 4 := by
      rw [← dist_eq_norm, dist_right_midpoint, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
        dist_eq_norm]
      ring
    rw [pow_succ (4 : ℝ)] at hxy
    have h₁ := ih x z (by linarith only [hx, hxy])
    have h₂ := ih y z (by linarith only [hy, hxy])
    rw [hx] at h₁
    rw [hy] at h₂
    have hz := mul_le_mul_of_nonneg_left (hmid x y) (mul_nonneg hC (sq_nonneg ‖x - y‖))
    change C * ‖x - y‖ ^ 2 * W z ≤ _ at hz
    linarith only [h₁, h₂, hz, sq_nonneg (m x + m y - 2 * m z)]

/-- The tangent bound on the scaled squared radius uses 4/e² < 13/24. -/
theorem root_radius_sq {a : ℝ} (ha : 0 < a) (z : E) :
    ‖z‖ ^ 2 ≤ (13 / 24 / a ^ 2) * harrisLyapunov a z := by
  let t := a * harrisRadius z
  have ht : a * ‖z‖ ≤ t := mul_le_mul_of_nonneg_left (norm_le_harrisRadius z) ha.le
  have h : a * ‖z‖ ≤ 2 * Real.exp (t / 2 - 1) := by
    linarith only [ht, Real.add_one_le_exp (t / 2 - 1)]
  have he : 4 ≤ 13 / 24 * Real.exp 1 ^ 2 := by
    nlinarith only [Real.exp_one_gt_d9]
  have h₁ : (a * ‖z‖) ^ 2 ≤ 13 / 24 * Real.exp t := by
    apply (pow_le_pow_left₀ (by positivity) h 2).trans
    rw [Real.exp_sub, mul_pow, div_pow, sq (Real.exp (t / 2)), ← Real.exp_add, add_halves]
    field_simp
    linarith only [he]
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha), mul_comm, ← mul_pow]
  exact h₁

/-- The exponential factor in a short Gaussian shift is linear in the
squared separation, with an explicit coefficient. -/
theorem root_shift_factor {a D t : ℝ} (ha : 0 < a) (ht : 12 / a ^ 2 ≤ t)
    (hD : 0 ≤ D) (hsmall : D ≤ t / 72) :
    Real.exp (D / (2 * t)) - 1 ≤ (6 / 143) * a ^ 2 * D := by
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) ht
  let s := D / (2 * t)
  have hs₀ : 0 ≤ s := by unfold s; positivity
  have hs₁ : s ≤ 1 / 144 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hsmall])
  have h₁ : 1 / (1 - s) ≤ 1 + (144 / 143) * s := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hs₁ hs₀]
  have h₂ : s ≤ a ^ 2 * D / 24 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos ha)).mp ht) hD]
  have h₃ := Real.exp_bound_div_one_sub_of_interval hs₀ (by linarith only [hs₁])
  change Real.exp s - 1 ≤ _
  linarith only [h₁, h₂, h₃]

private theorem root_weight_midpoint {a : ℝ} (ha : 0 < a) (c x y : E) :
    harrisLyapunov a (midpoint ℝ x y - c) / 48 + 15 / 2 ≤
      ((harrisLyapunov a (x - c) / 48 + 15 / 2) +
        (harrisLyapunov a (y - c) / 48 + 15 / 2)) / 2 := by
  have h := (harris_weight_convex a 1 ha.le zero_le_one c).2 (mem_univ x) (mem_univ y)
    (show 0 ≤ (1/2 : ℝ) by norm_num) (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul, one_mul] at h
  rw [midpoint_eq_smul_add, invOf_eq_inv, smul_add, ← one_div]
  linarith only [h]

private theorem root_projection (μ : Measure E) (a : ℝ) (ha : 0 < a) (c v : E)
    (hV : Integrable (fun z ↦ harrisLyapunov a (z - c)) μ) :
    MemLp (fun z ↦ ⟪v, z - c⟫) 2 μ ∧
    (∫ z, ⟪v, z - c⟫ ^ 2 ∂μ) ≤
      ‖v‖ ^ 2 * (13 / 24 / a ^ 2 * ∫ z, harrisLyapunov a (z - c) ∂μ) := by
  have hm : Measurable (fun z : E ↦ ⟪v, z - c⟫) := by fun_prop
  have hle (z : E) : ⟪v, z - c⟫ ^ 2 ≤ ‖v‖ ^ 2 * ((13 / 24 / a ^ 2) * harrisLyapunov a (z - c)) := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v (z-c)) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (root_radius_sq ha (z - c)) (sq_nonneg _)
  have hI := (hV.const_mul (13 / 24 / a ^ 2)).const_mul (‖v‖ ^ 2)
  have hi : Integrable (fun z ↦ ⟪v, z - c⟫ ^ 2) μ :=
    hI.mono' (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun z ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ⟪v, z - c⟫)] using hle z)
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi, ?_⟩
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_mono hi hI hle

private theorem root_pair_step (x y ξ : E) (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1 / 4) :
    let z := malaProposal U h x ξ - malaProposal U h y ξ
    ‖z - (x - y)‖ ^ 2 ≤ 4 / 7 * h * (L : ℝ) * (‖x - y‖ ^ 2 - ‖z‖ ^ 2) := by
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
  change ‖v - h • g - v‖ ^ 2 ≤ 4 / 7 * h * (L : ℝ) * (‖v‖ ^ 2 - ‖v - h • g‖ ^ 2)
  rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_sub_sq_real v (h • g),
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg hh.le, mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left hco (sq_nonneg h),
    mul_le_mul_of_nonneg_right hstep (mul_nonneg (sq_nonneg h) (sq_nonneg ‖g‖))]

/-- The squared displacement of the separation vector is bounded by the
total loss of squared separation multiplied by 4Lt/7 for elapsed time t. -/
private theorem root_pair_dissipation (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1 / 4)
    (n : ℕ) (x y : E) (w : ℕ → E) :
    let z := synchronousPosition U h x w n - synchronousPosition U h y w n
    ‖z - (x - y)‖ ^ 2 ≤ 4 / 7 * (n : ℝ) * h * (L : ℝ) * (‖x - y‖ ^ 2 - ‖z‖ ^ 2) := by
  let v (i : ℕ) := synchronousPosition U h x w i - synchronousPosition U h y w i
  let D (i : ℕ) := v (i + 1) - v i
  have hsum : (∑ i ∈ Finset.range n, ‖D i‖ ^ 2) ≤
      4 / 7 * h * (L : ℝ) * (‖v 0‖ ^ 2 - ‖v n‖ ^ 2) := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, 4 / 7 * h * (L : ℝ) * (‖v i‖ ^ 2 - ‖v (i + 1)‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ root_pair_step (synchronousPosition U h x w i)
          (synchronousPosition U h y w i) (w i) U L hconv hU hLip hh hstep
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i ↦ ‖v i‖ ^ 2)]
  have he : ∑ i ∈ Finset.range n, D i = v n - v 0 := Finset.sum_range_sub v n
  have hsq : (∑ i ∈ Finset.range n, ‖D i‖) ^ 2 ≤
      (n : ℝ) * ∑ i ∈ Finset.range n, ‖D i‖ ^ 2 := by
    simpa only [Finset.card_range] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i ↦ ‖D i‖))
  change ‖v n - v 0‖ ^ 2 ≤ 4 / 7 * (n : ℝ) * h * (L : ℝ) * (‖v 0‖ ^ 2 - ‖v n‖ ^ 2)
  rw [← he, mul_comm (4 / 7 : ℝ) (n : ℝ), mul_assoc (n : ℝ) _ h, mul_assoc (n : ℝ),
    mul_assoc (n : ℝ)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (Finset.range n) D) 2).trans
    (hsq.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg n)))

private theorem root_loss_of_projection (v z : E) (t δ : ℝ) (hδ : 0 < δ)
    (hbudget : (1 + t) * δ ≤ 2 / 5) (hn : ‖z‖ ≤ ‖v‖)
    (hdiss : ‖z - v‖ ^ 2 ≤ t * (‖v‖ ^ 2 - ‖z‖ ^ 2)) :
    ‖z‖ ^ 2 ≤ (1 - 5 * δ) * ‖v‖ ^ 2 + 5 * δ * ⟪v, z⟫ := by
  have hs : 0 ≤ ‖v‖ ^ 2 - ‖z‖ ^ 2 := sub_nonneg.mpr
    (pow_le_pow_left₀ (norm_nonneg _) hn 2)
  rw [norm_sub_rev z v, norm_sub_sq_real] at hdiss
  linarith only [mul_le_mul_of_nonneg_right hbudget hs, mul_le_mul_of_nonneg_left hdiss hδ.le]

private theorem root_compact_loss (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1 / 4)
    (n : ℕ) (x y : E) (δ : ℝ) (hδ : 0 < δ)
    (hbudget : (1 + 4 / 7 * (n : ℝ) * h * (L : ℝ)) * δ ≤ 2 / 5)
    (hmean : (∫ w, ⟪x - y, synchronousPosition U h x w n - synchronousPosition U h y w n⟫
      ∂synchronousGaussian) ≤ 4 * ‖x - y‖ ^ 2 / 5) :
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
  have hp := (hi.const_inner (𝕜 := ℝ) v).const_mul (5 * δ)
  calc
    _ ≤ ∫ w, ((1 - 5 * δ) * ‖v‖ ^ 2 + 5 * δ * ⟪v, z w⟫) ∂synchronousGaussian :=
      integral_mono hsq ((integrable_const _).add hp) fun w ↦
        root_loss_of_projection v (z w) _ δ hδ hbudget (hn w)
          (root_pair_dissipation U L hconv hU hLip hh hstep n x y w)
    _ ≤ _ := by
      rw [integral_add (integrable_const _) hp, integral_const, probReal_univ,
        one_smul, integral_const_mul]
      change (1 - 5 * δ) * ‖v‖ ^ 2 +
        5 * δ * (∫ w, ⟪v, z w⟫ ∂synchronousGaussian) ≤ (1 - δ) * ‖v‖ ^ 2
      change (∫ w, ⟪v, z w⟫ ∂synchronousGaussian) ≤ 4 * ‖v‖ ^ 2 / 5 at hmean
      linarith only [mul_le_mul_of_nonneg_left hmean hδ.le]

/-- With radial drift over a block, the synchronous pair loses a fraction δ
of its squared distance on the indicated sublevel. -/
theorem ula_root_local (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (c : E) (a : ℝ) (ha : 0 < a)
    {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1 / 4)
    (n : ℕ) (ht : (75 / 22) / a ^ 2 ≤ (n : ℝ) * h) (δ : ℝ) (hδ : 0 < δ)
    (hbudget : (1 + 4 / 7 * (n : ℝ) * h * (L : ℝ)) * δ ≤ 2 / 5)
    (hD : ∀ x, let μ := (ulaLawStep U h)^[n] (Measure.dirac x)
      Integrable (fun z ↦ harrisLyapunov a (z - c)) μ ∧
        (∫ z, harrisLyapunov a (z - c) ∂μ) ≤ harrisLyapunov a (x - c) / 48 + 15 / 2)
    (x y : E) (hxy : (harrisLyapunov a (x - c) + harrisLyapunov a (y - c)) / 2 ≤ 24) :
    (∫ w, ‖synchronousPosition U h x w n - synchronousPosition U h y w n‖ ^ 2
      ∂synchronousGaussian) ≤ (1 - δ) * ‖x - y‖ ^ 2 := by
  let V (z : E) := harrisLyapunov a (z - c)
  let W (z : E) := V z / 48 + 15 / 2
  let μ (z : E) := (ulaLawStep U h)^[n] (Measure.dirac z)
  let X (z : E) (w : ℕ → E) := synchronousPosition U h z w n
  let f := fun z : E ↦ ⟪x - y, z - c⟫
  let m (z : E) := ∫ w, f w ∂μ z
  have ht₀ : 0 < (n : ℝ) * h := lt_of_lt_of_le (by positivity) ht
  have hn : 0 < n := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at ht₀
  have hf : Measurable f := by unfold f; fun_prop
  have hf₂ (z : E) := root_projection (μ z) a ha c (x-y) (hD z).1
  have hloc (u v : E) (hd : ‖u - v‖ ^ 2 ≤ (n : ℝ) * h / 72) :
      (m u - m v) ^ 2 ≤ 2 / 25 * ‖x - y‖ ^ 2 * ‖u - v‖ ^ 2 * W v := by
    have hshift := convex_ula_shift_variance U L hU hconv hLip hh
      (by linarith only [hstep]) n hn u v f hf
      (hf₂ u).1 (hf₂ v).1
    rw [mul_assoc (2 : ℝ) (n : ℝ) h] at hshift
    have hcoef : Real.exp (‖u - v‖ ^ 2 / (2 * ((n : ℝ) * h))) - 1 ≤
        48 / 325 * a ^ 2 * ‖u - v‖ ^ 2 := by
      have hs := root_shift_factor (D := 88 / 25 * ‖u - v‖ ^ 2)
        (t := 88 / 25 * ((n : ℝ) * h)) ha
        (by rw [show 12 / a ^ 2 = 88 / 25 * ((75 / 22) / a ^ 2) by ring]; gcongr)
        (by positivity) (by linarith only [hd])
      rw [show (88 / 25 * ‖u - v‖ ^ 2) / (2 * (88 / 25 * ((n : ℝ) * h))) =
        ‖u - v‖ ^ 2 / (2 * ((n : ℝ) * h)) by ring] at hs
      linarith only [hs]
    have hex : 0 ≤ Real.exp (‖u - v‖ ^ 2 / (2 * ((n : ℝ) * h))) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by positivity))
    have hv : 0 ≤ W v := by
      have : 0 ≤ V v := Real.exp_nonneg _
      unfold W
      positivity
    apply hshift.trans
    calc
      _ ≤ (48 / 325 * a ^ 2 * ‖u - v‖ ^ 2) * (‖x - y‖ ^ 2 * (13 / 24 / a ^ 2 * W v)) := by
        refine mul_le_mul_of_nonneg_left ?_ hex |>.trans
          (mul_le_mul_of_nonneg_right hcoef (by positivity))
        apply le_trans (sub_le_self _ (sq_nonneg _))
        refine (hf₂ v).2.trans ?_
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hD v).2 (by positivity)) (sq_nonneg _)
      _ = _ := by field_simp; ring
  have hproj : (∫ z, f z ∂μ x) - (∫ z, f z ∂μ y) ≤ 4 * ‖x - y‖ ^ 2 / 5 := by
    have h₁ := dyadic_weighted_bound m W (by positivity) (by positivity)
      (root_weight_midpoint ha c) hloc x y
    have h₂ : (W x + W y) / 2 ≤ 8 := by unfold W V; linarith only [hxy]
    have h₃ : (m x - m y) ^ 2 ≤ (4 * ‖x - y‖ ^ 2 / 5) ^ 2 :=
      h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq (by ring))
    change m x - m y ≤ _
    nlinarith only [h₃, sq_nonneg ‖x - y‖]
  apply root_compact_loss U L hconv hU hLip hh hstep n x y δ hδ hbudget
  have hm (z : E) : Measurable (X z) :=
    (synchronousPosition_measurable U L hLip h n).comp (measurable_const.prodMk measurable_id)
  have hmap (z : E) : μ z = synchronousGaussian.map (X z) :=
    (synchronousPosition_map_dirac U L hLip h n z).symm
  have hi (z : E) : Integrable (fun w ↦ f (X z w)) synchronousGaussian := by
    have : IsProbabilityMeasure (μ z) :=
      ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac z) n
    have hi : Integrable f (μ z) := (hf₂ z).1.integrable (by norm_num)
    rw [hmap] at hi
    exact hi.comp_measurable (hm z)
  rw [hmap x, hmap y, integral_map (hm x).aemeasurable hf.aestronglyMeasurable,
    integral_map (hm y).aemeasurable hf.aestronglyMeasurable,
    ← integral_sub (hi x) (hi y)] at hproj
  refine le_trans (le_of_eq ?_) hproj
  apply integral_congr_ae
  exact Eventually.of_forall fun w ↦ by simp only [f, X, inner_sub_right,
    sub_sub_sub_cancel_right]

end ULA.Convex
