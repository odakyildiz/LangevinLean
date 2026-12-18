import UnadjustedLangevin.Convex.InverseProblems
import UnadjustedLangevin.StrictConvex.Gap

set_option linter.style.header false

/-! # A strictly convex family with zero curvature at the mode

Subtracting a regularized radius from the standard quadratic cancels the
quadratic term at zero. The perturbation to the gradient has norm at most one.
Consequently the same constants work at every dimension.
-/

noncomputable section

open MeasureTheory Set ULA.Convex
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.StrictConvex

/-- Equivalently, half the square of `√(1 + ‖x‖²) - 1`. -/
def flatCore (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x‖ ^ 2 / 2 - harrisRadius x + 1

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem radius_sq (x : E) : harrisRadius x ^ 2 = 1 + ‖x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem radius_gt (x : E) (hx : x ≠ 0) : 1 < harrisRadius x := by
  nlinarith only [one_le_harrisRadius x, radius_sq x, sq_pos_of_pos (norm_pos_iff.mpr hx)]

private theorem radius_eq :
    inversePosterior (0 : E →L[ℝ] E) 0 1 = harrisRadius := by
  ext x
  simp [inversePosterior]

private theorem radius_gradient (x : E) :
    HasGradientAt harrisRadius ((harrisRadius x)⁻¹ • x) x := by
  have h := inversePosterior_hasGradientAt (0 : E →L[ℝ] E) 0 1 x
  simpa [radius_eq, one_div] using h

/-- The perturbation of the quadratic gradient is radially bounded. -/
theorem flatCore_hasGradientAt (x : E) :
    HasGradientAt (flatCore d) (x - (harrisRadius x)⁻¹ • x) x := by
  have hq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
  have h := (hq.sub (radius_gradient x).hasFDerivAt).add_const 1
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  · ext z
    simp only [flatCore, Pi.sub_apply]
    ring
  · ext v
    simp only [InnerProductSpace.toDual_apply_apply, inner_sub_left, sub_apply,
      smul_apply, smul_eq_mul, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
    ring

private theorem flatCore_strict_support (x y : E) (hne : x ≠ y) :
    flatCore d x + ⟪gradient (flatCore d) x, y - x⟫ < flatCore d y := by
  have hr : 0 < harrisRadius x := zero_lt_one.trans_le (one_le_harrisRadius _)
  have hpos : 0 < (harrisRadius x - 1) * ‖y - x‖ ^ 2 + (harrisRadius y - harrisRadius x) ^ 2 := by
    by_cases hx : x = 0
    · subst x
      have hy := radius_gt y hne.symm
      rw [show harrisRadius (0 : E) = 1 by simp [harrisRadius]]
      simpa using sq_pos_of_pos (sub_pos.mpr hy)
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (radius_gt x hx))
      (sq_pos_of_pos (norm_sub_pos_iff.mpr hne.symm))) (sq_nonneg _)
  apply (mul_lt_mul_iff_right₀ (show 0 < 2 * harrisRadius x by positivity)).mp
  rw [(flatCore_hasGradientAt x).gradient, inner_sub_left, real_inner_smul_left,
    inner_sub_right, real_inner_self_eq_norm_sq, flatCore, flatCore]
  rw [norm_sub_sq_real, real_inner_comm x y] at hpos
  field_simp
  linarith only [hpos, radius_sq x, radius_sq y]

/-- The strict support inequalities at an interior point give strict Jensen. -/
theorem flatCore_strict (d : ℕ) : StrictConvexOn ℝ univ (flatCore d) := by
  refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
  let z := a • x + b • y
  have hv : a • (x - z) + b • (y - z) = 0 := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    exact sub_self z
  have hx : z ≠ x := by
    intro h
    rw [h, sub_self, smul_zero, zero_add] at hv
    exact hne.symm (sub_eq_zero.mp ((smul_eq_zero.mp hv).resolve_left hb.ne'))
  have hy : z ≠ y := by
    intro h
    rw [h, sub_self, smul_zero, add_zero] at hv
    exact hne (sub_eq_zero.mp ((smul_eq_zero.mp hv).resolve_left ha.ne'))
  have hi := congrArg (fun v ↦ ⟪gradient (flatCore d) z, v⟫) hv
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at hi
  change flatCore d z < a * flatCore d x + b * flatCore d y
  linarith only [hi, congrArg (fun t ↦ t * flatCore d z) hab,
    mul_lt_mul_of_pos_left (flatCore_strict_support z x hx) ha,
    mul_lt_mul_of_pos_left (flatCore_strict_support z y hy) hb]

variable (d)

/-- The regularized radius has a cocoercive gradient, so its complement
relative to the identity is nonexpansive. -/
theorem flatCore_lipschitz : LipschitzWith 1 (gradient (flatCore d)) := by
  have hc : ConvexOn ℝ univ (harrisRadius : E → ℝ) := by
    simpa [radius_eq] using inversePosterior_convex (0 : E →L[ℝ] E) 0 1
  have hl : LipschitzWith 1 (gradient (harrisRadius : E → ℝ)) := by
    simpa [radius_eq, inversePosteriorLipschitzBound] using
      inversePosterior_gradient_lipschitz (0 : E →L[ℝ] E) 0 1
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hco := convex_gradient_cocoercive _ 1 hc
    (fun z ↦ (radius_gradient z).differentiableAt) hl x y
  rw [NNReal.coe_one, one_mul, real_inner_comm, (radius_gradient x).gradient,
    (radius_gradient y).gradient] at hco
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
    (flatCore_hasGradientAt x).gradient, (flatCore_hasGradientAt y).gradient, sub_sub_sub_comm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real]
  linarith only [hco, sq_nonneg ‖(harrisRadius x)⁻¹ • x - (harrisRadius y)⁻¹ • y‖]

/-- The Gibbs density is bounded by a constant times a Gaussian. -/
theorem flatCore_partition : gibbsPartition (flatCore d) ≠ ⊤ := by
  have hd : Differentiable ℝ (flatCore d) := fun x ↦ (flatCore_hasGradientAt x).differentiableAt
  have hi := (integrable_exp_neg_mul_norm_sq (H := E) (1 / 4) (by norm_num)).const_mul
    (Real.exp 1)
  have h : Integrable (fun x : E ↦ Real.exp (-flatCore d x)) volume := by
    refine hi.mono' (Real.continuous_exp.comp hd.continuous.neg).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold flatCore
    linarith only [radius_sq x, sq_nonneg (harrisRadius x - 2)]
  exact ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦
    Real.exp_nonneg _)).mp h.hasFiniteIntegral).ne

variable {d} in
/-- Uniform monotonicity at separations of at least four. -/
theorem flatCore_far (x y : E) (hxy : 4 ≤ ‖x - y‖) :
    1 / 2 * ‖x - y‖ ^ 2 ≤ ⟪gradient (flatCore d) x - gradient (flatCore d) y, x - y⟫ := by
  have h (z : E) : ‖(harrisRadius z)⁻¹ • z‖ ≤ 1 := by
    have hr := zero_lt_one.trans_le (one_le_harrisRadius z)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hr, mul_one]
    exact norm_le_harrisRadius _
  rw [(flatCore_hasGradientAt x).gradient, (flatCore_hasGradientAt y).gradient,
    sub_sub_sub_comm, inner_sub_left, real_inner_self_eq_norm_sq]
  have hn := (norm_sub_le _ _).trans (add_le_add (h x) (h y))
  have hi := (real_inner_le_norm _ (x - y)).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  nlinarith only [hi, mul_le_mul_of_nonneg_right hxy (norm_nonneg (x - y))]

/-- At radii tending to zero the ratio of radial force to radius tends
to zero. Testing at radius `m / (1 + m)` rules out each proposed modulus. -/
theorem flatCore_not_strong [NeZero d] :
    ¬ ∃ m : ℝ, 0 < m ∧ StrongConvexOn univ m (flatCore d) := by
  rintro ⟨m, hm, hsc⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let t := m / (1 + m)
  let x := (t / ‖v‖) • v
  have hv' := norm_pos_iff.mpr hv
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < m := div_lt_self hm (by linarith)
  have hx : ‖x‖ = t := by
    unfold x
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv'.ne']
  have h := strong_gradient_monotone (fun z ↦ (flatCore_hasGradientAt z).differentiableAt) hsc x 0
  rw [sub_zero, (flatCore_hasGradientAt x).gradient, (flatCore_hasGradientAt 0).gradient,
    smul_zero, sub_zero, sub_zero, inner_sub_left, real_inner_self_eq_norm_sq,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hx, ← one_sub_mul] at h
  have hlow := (mul_le_mul_iff_left₀ (sq_pos_of_pos ht)).mp h
  have hr := one_le_harrisRadius x
  have hrad := radius_sq x
  rw [hx] at hrad
  have hupper : harrisRadius x ≤ 1 + t := by nlinarith only [hr, ht, hrad]
  have hprod := inv_mul_cancel₀ (zero_lt_one.trans_le hr).ne'
  nlinarith only [hupper, ht', mul_le_mul_of_nonneg_right hlow (zero_le_one.trans hr),
    mul_le_mul_of_nonneg_left hr hm.le, hprod]

/-- All constants are independent of the dimension, although no positive
global strong convexity modulus exists in even one fixed dimension. -/
theorem flatCore_data [NeZero d] :
    StrictConvexOn ℝ univ (flatCore d) ∧
    Differentiable ℝ (flatCore d) ∧
    LipschitzWith 1 (gradient (flatCore d)) ∧
    gibbsPartition (flatCore d) ≠ ⊤ ∧
    IsMinOn (flatCore d) univ 0 ∧
    (∀ x y : E, 4 ≤ ‖x - y‖ →
      1 / 2 * ‖x - y‖ ^ 2 ≤ ⟪gradient (flatCore d) x - gradient (flatCore d) y, x - y⟫) ∧
    ¬ ∃ m : ℝ, 0 < m ∧ StrongConvexOn univ m (flatCore d) := by
  refine ⟨flatCore_strict d, fun x ↦ (flatCore_hasGradientAt x).differentiableAt,
    flatCore_lipschitz d, flatCore_partition d, ?_, flatCore_far, flatCore_not_strong d⟩
  intro x _
  change flatCore d 0 ≤ flatCore d x
  rw [show flatCore d 0 = 0 by simp [flatCore, harrisRadius], flatCore]
  linarith only [radius_sq x, sq_nonneg (harrisRadius x - 1)]

variable {d} in
/-- At distance eight the quadratic contributes eight to the midpoint gap.
The regularized radius can remove at most four. -/
theorem flatCore_midpoint (x y : E) (hxy : ‖x - y‖ = 8) :
    4 ≤ (flatCore d x + flatCore d y) / 2 - flatCore d (midpoint ℝ x y) := by
  let z := midpoint ℝ x y
  have hr (u : E) (hu : dist u z = 4) : harrisRadius u ≤ harrisRadius z + 4 := by
    have hn := dist_triangle u z 0
    rw [hu, dist_zero_right, dist_zero_right] at hn
    have hz := one_le_harrisRadius z
    apply (sq_le_sq₀ (zero_le_one.trans (one_le_harrisRadius u)) (by linarith only [hz])).mp
    linarith only [radius_sq u, radius_sq z, norm_le_harrisRadius z,
      pow_le_pow_left₀ (norm_nonneg u) hn 2]
  have hx := hr x (by
    unfold z
    rw [dist_left_midpoint, dist_eq_norm, hxy]
    norm_num)
  have hy := hr y (by
    unfold z
    rw [dist_right_midpoint, dist_eq_norm, hxy]
    norm_num)
  have hq : ‖z‖ ^ 2 = (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 - 16 := by
    have hp := parallelogram_law_with_norm ℝ x y
    rw [hxy] at hp
    unfold z
    rw [midpoint_eq_smul_add, norm_smul, invOf_eq_inv, norm_inv,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hp]
  change 4 ≤ (flatCore d x + flatCore d y) / 2 - flatCore d z
  unfold flatCore
  linarith only [hx, hy, hq]

/-- Strict convexity and a uniform midpoint gap at one distance hold in
every positive dimension without any positive strong convexity modulus. -/
theorem flatCore_separates [NeZero d] :
    StrictConvexOn ℝ univ (flatCore d) ∧
    Differentiable ℝ (flatCore d) ∧
    LipschitzWith 1 (gradient (flatCore d)) ∧
    gibbsPartition (flatCore d) ≠ ⊤ ∧
    IsMinOn (flatCore d) univ 0 ∧
    MidpointGap (flatCore d) (1 / 8) 8 ∧
    ¬ ∃ m : ℝ, 0 < m ∧ StrongConvexOn univ m (flatCore d) := by
  obtain ⟨hs, hd, hl, hz, hc, _, hn⟩ := flatCore_data d
  refine ⟨hs, hd, hl, hz, hc, ?_, hn⟩
  intro x y hxy
  exact le_trans (by norm_num) (flatCore_midpoint x y hxy)

end ULA.StrictConvex
