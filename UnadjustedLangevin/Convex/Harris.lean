import UnadjustedLangevin.Convex.Comparison
import UnadjustedLangevin.Convex.Coercivity
import UnadjustedLangevin.LSI.EntropyMoment
import UnadjustedLangevin.GaussianProposalDensity

set_option linter.style.header false

/-! # Gaussian drift and weighted coupling for convex ULA -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ULA.Convex

section Coupling

variable {E : Type*}

/-- The weighted discrete cost used to couple two different states. -/
def harrisPairCost (V : E → ℝ) (weight : ℝ) (x y : E) : ℝ := by
  classical
  exact if x = y then 0 else 2 + weight * (V x + V y)

/-- The drift case and the small-set meeting case each contract the weighted cost. -/
theorem harris_pair_one_step {s cost retention offset weight threshold meeting rate : ℝ}
    (hs : 0 ≤ s) (hretention : 0 ≤ retention) (hweight : 0 ≤ weight)
    (hrate : 1 - meeting / 2 ≤ rate) (hgap : retention ≤ rate)
    (hsmall : weight * (retention * threshold + 2 * offset) ≤ meeting)
    (hlarge : 2 * (1 - rate) + 2 * weight * offset ≤
      weight * (rate - retention) * threshold)
    (hdrift : cost ≤ 2 + weight * (retention * s + 2 * offset))
    (hmeet : s ≤ threshold →
      cost ≤ 2 * (1 - meeting) + weight * (retention * s + 2 * offset)) :
    cost ≤ rate * (2 + weight * s) := by
  by_cases h : s ≤ threshold
  · have hweight_le : weight * (retention * s + 2 * offset) ≤ meeting :=
      (mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left h hretention) _) hweight).trans hsmall
    have hrate_nonneg : 0 ≤ rate := hretention.trans hgap
    have hextra : 0 ≤ rate * (weight * s) := by positivity
    nlinarith [hmeet h, hweight_le, hrate, hextra]
  · have hcoef : 0 ≤ weight * (rate - retention) :=
      mul_nonneg hweight (sub_nonneg.mpr hgap)
    have hthreshold := mul_le_mul_of_nonneg_left (le_of_not_ge h) hcoef
    nlinarith [hlarge, hdrift]

/-- Iterating a genuine strict weighted coupling step gives geometric bounded cost. -/
theorem harris_weighted_cost_decay (cost : ℕ → ℝ) {rate : ℝ} (hrate : 0 ≤ rate)
    (hstep : ∀ n, cost (n + 1) ≤ rate * cost n) (n : ℕ) :
    cost n ≤ rate ^ n * cost 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      cost (n + 1) ≤ rate * cost n := hstep n
      _ ≤ rate * (rate ^ n * cost 0) := mul_le_mul_of_nonneg_left ih hrate
      _ = rate ^ (n + 1) * cost 0 := by rw [pow_succ]; ring

end Coupling

section Radial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The regularized radius is smooth even at the origin. -/
def harrisRadius (x : H) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)

/-- Exponential radial weight for the Harris drift. -/
def harrisLyapunov (a : ℝ) (x : H) : ℝ := Real.exp (a * harrisRadius x)

omit [InnerProductSpace ℝ H] in
theorem one_le_harrisRadius (x : H) : 1 ≤ harrisRadius x := by
  unfold harrisRadius
  calc
    1 = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x‖])

omit [InnerProductSpace ℝ H] in
theorem norm_le_harrisRadius (x : H) : ‖x‖ ≤ harrisRadius x := by
  unfold harrisRadius
  calc
    ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)

/-- Linearization of the square root gives an upper bound for the radius after an increment. -/
theorem harrisRadius_add_le (x z : H) :
    harrisRadius (x + z) ≤ harrisRadius x +
      (inner ℝ x z + ‖z‖ ^ 2 / 2) / harrisRadius x := by
  have hx : 0 < harrisRadius x := zero_lt_one.trans_le (one_le_harrisRadius x)
  have hsq (y : H) : harrisRadius y ^ 2 = 1 + ‖y‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h : harrisRadius (x + z) - harrisRadius x ≤
      (inner ℝ x z + ‖z‖ ^ 2 / 2) / harrisRadius x := by
    apply (le_div_iff₀ hx).mpr
    nlinarith [hsq x, hsq (x + z), sq_nonneg (harrisRadius (x + z) - harrisRadius x),
      norm_add_sq_real x z]
  linarith

variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- The one-step exponential moment for an actual Gaussian perturbation.
The noise radius has scale `sqrt (2h)`, as in ULA. -/
theorem gaussian_radial_lyapunov_le (a h : ℝ) (ha : 0 ≤ a) (hh : 0 < h)
    (hsmall : 4 * a * h ≤ 1) (y : H) :
    (∫⁻ ξ, ENNReal.ofReal (harrisLyapunov a (y + Real.sqrt (2 * h) • ξ)) ∂stdGaussian H) ≤
      ENNReal.ofReal (harrisLyapunov a y *
        Real.exp (h * (2 * a ^ 2 + 2 * a * Module.finrank ℝ H / harrisRadius y))) := by
  let r := harrisRadius y
  let A : ℝ := 1 / (4 * h)
  let u : ℝ := 2 * a * h / r
  let t : ℝ := 1 - u
  let b := A - a / (2 * r)
  let p : H := (a / r) • y
  let d : ℝ := (Module.finrank ℝ H : ℝ) / 2
  have hr₁ : 1 ≤ r := one_le_harrisRadius y
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hA : 0 < A := by dsimp [A]; positivity
  have hu₀ : 0 ≤ u := by dsimp [u]; positivity
  have hu₁ : u ≤ 1 / 2 := by
    apply (div_le_iff₀ hr).mpr
    linarith
  have ht : 0 < t := by dsimp [t]; linarith
  have hAb : b = A * t := by
    dsimp [A, b, t, u]
    field_simp [hh.ne', hr.ne']
    ring
  have hb : 0 < b := hAb ▸ mul_pos hA ht
  let c := radialGaussianNormalizer (H := H) A
  have hc : 0 ≤ c := (radialGaussianNormalizer_pos A hA).le
  have hnorm : ‖p‖ ≤ a := by
    dsimp [p]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha hr.le)]
    calc
      a / r * ‖y‖ ≤ a / r * r :=
        mul_le_mul_of_nonneg_left (norm_le_harrisRadius y) (div_nonneg ha hr.le)
      _ = a := div_mul_cancel₀ a hr.ne'
  have h4 : (4 * h) * b = t := by
    rw [hAb]
    dsimp [A]
    field_simp [hh.ne']
  have hi : 1 / (4 * b) ≤ 2 * h := by
    apply (div_le_iff₀ (show 0 < 4 * b by positivity)).mpr
    dsimp [t] at h4
    nlinarith
  have htilt : ‖p‖ ^ 2 / (4 * b) ≤ h * (2 * a ^ 2) := by
    rw [div_eq_mul_inv, ← one_div]
    calc
      ‖p‖ ^ 2 * (1 / (4 * b)) ≤ a ^ 2 * (2 * h) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg p) hnorm 2) hi (by positivity) (by positivity)
      _ = h * (2 * a ^ 2) := by ring
  have hratio : c * (Real.pi / b) ^ d = (1 / t) ^ d := by
    have he : Real.pi / b = Real.pi / A * (1 / t) := by
      rw [hAb]
      field_simp [hA.ne', ht.ne']
    rw [he, Real.mul_rpow (by positivity) (by positivity)]
    dsimp [c, radialGaussianNormalizer, radialGaussianIntegral, d]
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hA, ← mul_assoc,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos (div_pos Real.pi_pos hA) _).ne', one_mul]
  have hlog : Real.log (1 / t) ≤ 2 * u := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have haux : 1 / t ≤ 1 + 2 * u := by
      apply (div_le_iff₀ ht).mpr
      dsimp [t]
      nlinarith [mul_nonneg hu₀ (show 0 ≤ 1 - 2 * u by linarith)]
    linarith
  have hpower : (1 / t) ^ d ≤ Real.exp (h * (2 * a * Module.finrank ℝ H / r)) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    have hdu := mul_le_mul_of_nonneg_right hlog (show 0 ≤ d by dsimp [d]; positivity)
    calc
      Real.log (1 / t) * d ≤ 2 * u * d := hdu
      _ = h * (2 * a * Module.finrank ℝ H / r) := by dsimp [u, d]; ring
  let f : H → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (harrisLyapunov a (y + z))
  have hf : Measurable f := by unfold f harrisLyapunov harrisRadius; fun_prop
  have hmap := lintegral_map (μ := stdGaussian H) hf
    (show Measurable (fun ξ : H ↦ (0 : H) + Real.sqrt (2 * h) • ξ) by fun_prop)
  rw [gaussian_proposal_radial_density h hh] at hmap
  have hld : Measurable (radialGaussianDensity A (0 : H)) := by
    unfold radialGaussianDensity
    fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ hld hf] at hmap
  have hsplit (z : H) :
      a * (r + (inner ℝ y z + ‖z‖ ^ 2 / 2) / r) - A * ‖z‖ ^ 2 =
        a * r + (-b * ‖z‖ ^ 2 + inner ℝ p z) := by
    dsimp [b, p]
    rw [real_inner_smul_left]
    field_simp [hr.ne']
    ring
  have hident :
      (∫⁻ ξ, ENNReal.ofReal (harrisLyapunov a (y + Real.sqrt (2 * h) • ξ)) ∂stdGaussian H) =
      ∫⁻ z : H, radialGaussianDensity A (0 : H) z * f z := by
    change _ = ∫⁻ z : H, (radialGaussianDensity A (0 : H) * f) z
    simpa only [f, zero_add, Function.comp_apply] using hmap.symm
  rw [hident]
  calc
    _ ≤ ∫⁻ z : H, ENNReal.ofReal (c * harrisLyapunov a y) *
          (ENNReal.ofReal (Real.exp (-b * ‖z‖ ^ 2)) *
            ENNReal.ofReal (Real.exp (inner ℝ p z))) := by
      apply lintegral_mono
      intro z
      simp only [radialGaussianDensity, sub_zero, f, harrisLyapunov]
      change ENNReal.ofReal (c * Real.exp (-A * ‖z‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (a * harrisRadius (y + z))) ≤ _
      rw [← ENNReal.ofReal_mul (mul_nonneg hc (Real.exp_nonneg (-A * ‖z‖ ^ 2))),
        ← ENNReal.ofReal_mul (Real.exp_nonneg (-b * ‖z‖ ^ 2)),
        ← ENNReal.ofReal_mul (mul_nonneg hc (Real.exp_nonneg (a * harrisRadius y)))]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = c * Real.exp (a * harrisRadius (y + z) - A * ‖z‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
        _ ≤ c * Real.exp (a * r + (-b * ‖z‖ ^ 2 + inner ℝ p z)) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc
          linarith [mul_le_mul_of_nonneg_left (harrisRadius_add_le y z) ha, hsplit z]
        _ = _ := by
          rw [Real.exp_add, Real.exp_add]
          ring
    _ = ENNReal.ofReal (c * harrisLyapunov a y) *
          (ENNReal.ofReal (Real.exp (‖p‖ ^ 2 / (4 * b))) *
            ENNReal.ofReal ((Real.pi / b) ^ d)) := by
      rw [lintegral_const_mul _ (by fun_prop), ULA.LSI.lintegral_radial_gaussian_mul_exp_inner b hb]
    _ = ENNReal.ofReal (harrisLyapunov a y *
          (Real.exp (‖p‖ ^ 2 / (4 * b)) * (1 / t) ^ d)) := by
      have hcv : 0 ≤ c * harrisLyapunov a y := mul_nonneg hc (Real.exp_nonneg _)
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul hcv]
      congr 1
      calc
        _ = harrisLyapunov a y * (Real.exp (‖p‖ ^ 2 / (4 * b)) *
            (c * (Real.pi / b) ^ d)) := by ring
        _ = _ := by rw [hratio]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      calc
        _ ≤ Real.exp (h * (2 * a ^ 2)) *
            Real.exp (h * (2 * a * Module.finrank ℝ H / r)) :=
          mul_le_mul (Real.exp_le_exp.mpr htilt) hpower (by positivity) (by positivity)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring

omit [MeasurableSpace H] [BorelSpace H] in
/-- Ordinary convexity, smoothness, and radial coercivity force an inward
Euler move outside the central ball. The potential is centered at a minimizer. -/
theorem convex_harris_euler_radius_drift
    (U : H → ℝ) (L : ℝ≥0) (h c b : ℝ) (hh : 0 ≤ h) (hc : 0 < c)
    (hstep : h * (L : ℝ) ≤ 1 / 2) (hconv : ConvexOn ℝ Set.univ U)
    (hU : Differentiable ℝ U) (hLip : LipschitzWith L (gradient U))
    (hcritical : gradient U 0 = 0) (x : H) (hx : 1 ≤ ‖x‖)
    (houter : 2 * b ≤ c * ‖x‖)
    (hcoerce : c * ‖x‖ - b ≤ inner ℝ (gradient U x) x) :
    ‖x‖ / 2 ≤ ‖x - h • gradient U x‖ ∧
      harrisRadius (x - h • gradient U x) ≤ harrisRadius x - h * c / 8 := by
  let g := gradient U x
  let y := x - h • g
  let q := inner ℝ g x
  have hq : c * ‖x‖ / 2 ≤ q := by dsimp [q, g]; linarith
  have hq₀ : 0 ≤ q := (by positivity : 0 ≤ c * ‖x‖ / 2).trans hq
  have hcoco : ‖g‖ ^ 2 ≤ (L : ℝ) * q := by
    simpa only [g, q, hcritical, sub_zero] using convex_gradient_cocoercive U L hconv hU hLip x 0
  have hgrad : ‖g‖ ≤ (L : ℝ) * ‖x‖ := by
    simpa only [g, dist_eq_norm, hcritical, sub_zero] using hLip.dist_le_mul x 0
  change ‖x‖ / 2 ≤ ‖y‖ ∧ harrisRadius y ≤ harrisRadius x - h * c / 8
  constructor
  · have htri := norm_add_le y (h • g)
    have heq : y + h • g = x := by dsimp [y]; abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh] at htri
    have hmul := mul_le_mul_of_nonneg_left hgrad hh
    have hhstep := mul_le_mul_of_nonneg_right hstep (norm_nonneg x)
    nlinarith
  · have hsq (z : H) : harrisRadius z ^ 2 = 1 + ‖z‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hysq : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 - h * q := by
      dsimp only [y]
      rw [norm_sub_sq_real, real_inner_smul_right, ← real_inner_comm x g,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg hh, mul_pow]
      change ‖x‖ ^ 2 - 2 * (h * q) + h ^ 2 * ‖g‖ ^ 2 ≤ _
      have hm := mul_le_mul_of_nonneg_left hcoco (sq_nonneg h)
      have hs := mul_le_mul_of_nonneg_right hstep (mul_nonneg hh hq₀)
      nlinarith
    have hr : harrisRadius x ≤ 2 * ‖x‖ := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      change harrisRadius x ^ 2 ≤ (2 * ‖x‖) ^ 2
      rw [hsq]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (norm_nonneg x)]
    have hyle : harrisRadius y ≤ harrisRadius x := by
      apply Real.sqrt_le_sqrt
      have hm := mul_nonneg hh hq₀
      linarith
    have hdifference : h * c * ‖x‖ / 2 ≤
        (harrisRadius x - harrisRadius y) * (harrisRadius x + harrisRadius y) := by
      nlinarith [hsq x, hsq y, mul_le_mul_of_nonneg_left hq hh]
    have hbound : (harrisRadius x - harrisRadius y) * (harrisRadius x + harrisRadius y) ≤
        (harrisRadius x - harrisRadius y) * (4 * ‖x‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hyle)
    have hcanc : h * c / 8 ≤ harrisRadius x - harrisRadius y := by
      apply (mul_le_mul_iff_right₀ (show 0 < 4 * ‖x‖ by linarith)).mp
      nlinarith only [hdifference.trans hbound]
    linarith

/-- The Gaussian ULA step contracts the exponential radius outside a ball. -/
theorem convex_harris_ula_lyapunov_outside
    (U : H → ℝ) (L : ℝ≥0) (a h c b : ℝ) (ha : 0 ≤ a) (hh : 0 < h)
    (hc : 0 < c) (hasmall : a ≤ c / 64) (hnoise : 4 * a * h ≤ 1)
    (hstep : h * (L : ℝ) ≤ 1 / 2) (hconv : ConvexOn ℝ Set.univ U)
    (hU : Differentiable ℝ U) (hLip : LipschitzWith L (gradient U))
    (hcritical : gradient U 0 = 0) (x : H) (hx : 1 ≤ ‖x‖)
    (houter : 2 * b ≤ c * ‖x‖) (hsize : 64 * (Module.finrank ℝ H : ℝ) ≤ c * ‖x‖)
    (hcoerce : c * ‖x‖ - b ≤ inner ℝ (gradient U x) x) :
    (∫⁻ ξ, ENNReal.ofReal
        (harrisLyapunov a (x - h • gradient U x + Real.sqrt (2 * h) • ξ)) ∂stdGaussian H) ≤
      ENNReal.ofReal (Real.exp (-a * c * h / 32) * harrisLyapunov a x) := by
  let y := x - h • gradient U x
  have ⟨hysize, hydecline⟩ :=
    convex_harris_euler_radius_drift U L h c b hh.le hc hstep hconv hU hLip hcritical
      x hx houter hcoerce
  have hyr : 0 < harrisRadius y := zero_lt_one.trans_le (one_le_harrisRadius y)
  have hsmall₁ : 32 * (Module.finrank ℝ H : ℝ) ≤ c * harrisRadius y := by
    have haux := mul_le_mul_of_nonneg_left (hysize.trans (norm_le_harrisRadius y)) hc.le
    nlinarith
  have hsmall₂ : 2 * a * (Module.finrank ℝ H : ℝ) / harrisRadius y ≤ a * c / 16 := by
    apply (div_le_iff₀ hyr).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsmall₁ ha]
  have hsmall₃ : 2 * a ^ 2 ≤ a * c / 32 := by
    nlinarith [mul_le_mul_of_nonneg_left hasmall ha]
  refine (gaussian_radial_lyapunov_le a h ha hh hnoise y).trans ?_
  apply ENNReal.ofReal_le_ofReal
  unfold harrisLyapunov
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hydecline ha,
    mul_le_mul_of_nonneg_left hsmall₂ hh.le, mul_le_mul_of_nonneg_left hsmall₃ hh.le]

omit [MeasurableSpace H] [BorelSpace H] in
/-- A linear lower bound on a convex potential yields the required radial
gradient bound by the supporting plane at the current point. -/
theorem convex_radial_gradient_of_linear_lower_bound (U : H → ℝ)
    (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U) (c b : ℝ)
    (hlinear : ∀ x, c * ‖x‖ - b ≤ U x - U 0) (x : H) :
    c * ‖x‖ - b ≤ inner ℝ (gradient U x) x := by
  have hs := ULA.convex_first_order hconv hU x 0
  rw [sub_eq_add_neg, zero_add, map_neg, ← inner_gradient_left] at hs
  exact (hlinear x).trans (by linarith)

omit [MeasurableSpace H] [BorelSpace H] in
/-- At a centered critical point, the convex Euler map does not increase the radius. -/
theorem convex_harris_euler_radius_nonincreasing (U : H → ℝ) (L : ℝ≥0) (h : ℝ)
    (hh : 0 ≤ h) (hstep : h * (L : ℝ) ≤ 2)
    (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hcritical : gradient U 0 = 0) (x : H) :
    harrisRadius (x - h • gradient U x) ≤ harrisRadius x := by
  let g := gradient U x
  let q := inner ℝ g x
  have hcoco : ‖g‖ ^ 2 ≤ (L : ℝ) * q := by
    simpa only [g, q, hcritical, sub_zero] using convex_gradient_cocoercive U L hconv hU hLip x 0
  have hfirst := ULA.convex_first_order hconv hU x 0
  have hzero := ULA.convex_first_order hconv hU 0 x
  rw [sub_eq_add_neg, zero_add, map_neg, ← inner_gradient_left] at hfirst
  rw [sub_zero, ← inner_gradient_left, hcritical, inner_zero_left, add_zero] at hzero
  have hq : 0 ≤ q := by dsimp [q, g]; linarith
  unfold harrisRadius
  apply Real.sqrt_le_sqrt
  change 1 + ‖x - h • g‖ ^ 2 ≤ _
  rw [norm_sub_sq_real, real_inner_smul_right, ← real_inner_comm x g,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hh, mul_pow]
  change 1 + (‖x‖ ^ 2 - 2 * (h * q) + h ^ 2 * ‖g‖ ^ 2) ≤ _
  have hm := mul_le_mul_of_nonneg_left hcoco (sq_nonneg h)
  have hs := mul_le_mul_of_nonneg_right hstep (mul_nonneg hh hq)
  nlinarith

omit [MeasurableSpace H] [BorelSpace H] in
/-- The Euler path log density relative to the corresponding Gaussian walk.
Convexity telescopes the linear drift terms into the endpoint energies. -/
theorem convex_gaussian_bridge_log_weight_lower (U : H → ℝ)
    (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (h : ℝ) (hh : 0 < h) (z : ℕ → H) (n : ℕ) :
    (U (z 0) - U (z n)) / 2 -
        h / 4 * (∑ i ∈ Finset.range n, ‖gradient U (z i)‖ ^ 2) ≤
      ∑ i ∈ Finset.range n, (‖z (i + 1) - z i‖ ^ 2 / (4 * h) -
        ‖z (i + 1) - z i + h • gradient U (z i)‖ ^ 2 / (4 * h)) := by
  have hstep (i : ℕ) :
      (U (z i) - U (z (i + 1))) / 2 - h / 4 * ‖gradient U (z i)‖ ^ 2 ≤
      ‖z (i + 1) - z i‖ ^ 2 / (4 * h) -
        ‖z (i + 1) - z i + h • gradient U (z i)‖ ^ 2 / (4 * h) := by
    have hu := ULA.convex_first_order hconv hU (z i) (z (i + 1))
    rw [← inner_gradient_left] at hu
    rw [norm_add_sq_real, real_inner_smul_right,
      ← real_inner_comm (z (i + 1) - z i) (gradient U (z i)),
      norm_smul, Real.norm_eq_abs, abs_of_pos hh, mul_pow]
    apply (mul_le_mul_iff_right₀ (show 0 < 4 * h by positivity)).mp
    field_simp [hh.ne']
    nlinarith [mul_le_mul_of_nonneg_left hu hh.le]
  convert (Finset.sum_le_sum (s := Finset.range n) (fun i _ ↦ hstep i)) using 1
  simp only [Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_div]
  rw [← Finset.sum_sub_distrib]
  have ht : (∑ i ∈ Finset.range n, (U (z i) - U (z (i + 1)))) =
      U (z 0) - U (z n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [ht]

/-- A pointwise lower bound on the Gaussian ULA path density relative to the
free Gaussian walk. Integration of this factor uses the conditional Gaussian
bridge law. -/
theorem convex_gaussian_bridge_density_product_lower (U : H → ℝ)
    (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (h : ℝ) (hh : 0 < h) (z : ℕ → H) (n : ℕ) :
    (∏ i ∈ Finset.range n, gaussianProposalDensity h (z i) (z (i + 1))) *
        ENNReal.ofReal (Real.exp ((U (z 0) - U (z n)) / 2 -
          h / 4 * (∑ i ∈ Finset.range n, ‖gradient U (z i)‖ ^ 2))) ≤
      ∏ i ∈ Finset.range n,
        gaussianProposalDensity h (z i - h • gradient U (z i)) (z (i + 1)) := by
  let e (i : ℕ) := ‖z (i + 1) - z i‖ ^ 2 / (4 * h) -
    ‖z (i + 1) - z i + h • gradient U (z i)‖ ^ 2 / (4 * h)
  have heq (i : ℕ) :
      gaussianProposalDensity h (z i - h • gradient U (z i)) (z (i + 1)) =
        gaussianProposalDensity h (z i) (z (i + 1)) * ENNReal.ofReal (Real.exp (e i)) := by
    unfold gaussianProposalDensity
    rw [← ENNReal.ofReal_mul (mul_nonneg (gaussianProposalNormalizer_pos h hh).le
      (Real.exp_nonneg _)), mul_assoc, ← Real.exp_add]
    congr 2
    dsimp [e]
    have hshift : z (i + 1) - (z i - h • gradient U (z i)) =
        z (i + 1) - z i + h • gradient U (z i) := by abel
    rw [hshift]
    ring_nf
  have hexp (s : Finset ℕ) :
      (∏ i ∈ s, ENNReal.ofReal (Real.exp (e i))) =
        ENNReal.ofReal (Real.exp (∑ i ∈ s, e i)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
  simp_rw [heq]
  rw [Finset.prod_mul_distrib, hexp]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (convex_gaussian_bridge_log_weight_lower U hconv hU h hh z n))) _

/-- A single Gaussian ULA step has an exponential Lyapunov drift with a
uniform additive term proportional to the step size. -/
theorem convex_harris_ula_lyapunov_drift
    (U : H → ℝ) (L : ℝ≥0) (a h hmax c b R : ℝ) (ha : 0 ≤ a) (hh : 0 < h)
    (hhmax : h ≤ hmax) (hc : 0 < c) (hasmall : a ≤ c / 64) (hnoise : 4 * a * h ≤ 1)
    (hstep : h * (L : ℝ) ≤ 1 / 2) (hconv : ConvexOn ℝ Set.univ U)
    (hU : Differentiable ℝ U) (hLip : LipschitzWith L (gradient U)) (hcritical : gradient U 0 = 0)
    (hR : 1 ≤ R) (houter : 2 * b ≤ c * R) (hsize : 64 * (Module.finrank ℝ H : ℝ) ≤ c * R)
    (hlinear : ∀ x, c * ‖x‖ - b ≤ U x - U 0) (x : H) :
    (∫⁻ ξ, ENNReal.ofReal
        (harrisLyapunov a (x - h • gradient U x + Real.sqrt (2 * h) • ξ)) ∂stdGaussian H) ≤
      ENNReal.ofReal (Real.exp (-(a * c / 32) * h) * harrisLyapunov a x +
        h * ((2 * a ^ 2 + 2 * a * Module.finrank ℝ H) *
          Real.exp (hmax * (2 * a ^ 2 + 2 * a * Module.finrank ℝ H)) + a * c / 32) *
          Real.exp (a * Real.sqrt (1 + R ^ 2))) := by
  let M : ℝ := 2 * a ^ 2 + 2 * a * Module.finrank ℝ H
  let k : ℝ := a * c / 32
  let Vbound := Real.exp (a * Real.sqrt (1 + R ^ 2))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  change _ ≤ ENNReal.ofReal (Real.exp (-k * h) * harrisLyapunov a x +
    h * (M * Real.exp (hmax * M) + k) * Vbound)
  by_cases hx : R ≤ ‖x‖
  · have hxscale := mul_le_mul_of_nonneg_left hx hc.le
    refine (convex_harris_ula_lyapunov_outside U L a h c b ha hh hc hasmall hnoise
      hstep hconv hU hLip hcritical x (hR.trans hx) (houter.trans hxscale) (hsize.trans hxscale)
      (convex_radial_gradient_of_linear_lower_bound U hconv hU c b hlinear x)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have heq : -a * c * h / 32 = -k * h := by dsimp [k]; ring
    rw [heq]
    exact le_add_of_nonneg_right (by positivity)
  · let y := x - h • gradient U x
    have hr := convex_harris_euler_radius_nonincreasing U L h hh.le
      (hstep.trans (by norm_num)) hconv hU hLip hcritical x
    have hV : harrisLyapunov a y ≤ harrisLyapunov a x :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr ha)
    have hry : 1 ≤ harrisRadius y := one_le_harrisRadius y
    have hine : 2 * a ^ 2 + 2 * a * Module.finrank ℝ H / harrisRadius y ≤ M := by
      dsimp only [M]
      refine add_le_add le_rfl ((div_le_iff₀ (zero_lt_one.trans_le hry)).mpr ?_)
      have hm := mul_le_mul_of_nonneg_left hry
        (show 0 ≤ 2 * a * Module.finrank ℝ H by positivity)
      linarith
    refine (gaussian_radial_lyapunov_le a h ha hh hnoise y).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hcentral : harrisLyapunov a x ≤ Vbound := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ ha
      apply Real.sqrt_le_sqrt
      exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg x) (le_of_not_ge hx) 2)
    have hpos := Real.add_one_le_exp (-h * M)
    have hm := mul_le_mul_of_nonneg_right hpos (Real.exp_nonneg (h * M))
    rw [← Real.exp_add, show -h * M + h * M = 0 by ring, Real.exp_zero] at hm
    have hn := Real.add_one_le_exp (-k * h)
    have hdelta : Real.exp (h * M) - Real.exp (-k * h) ≤
        h * (M * Real.exp (hmax * M) + k) := by
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hhmax hM)
      have hmul := mul_le_mul_of_nonneg_left hexp (mul_nonneg hh.le hM)
      nlinarith
    have hD₀ : 0 ≤ Real.exp (h * M) - Real.exp (-k * h) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hh.le hM, mul_nonneg hh.le hk]))
    calc
      _ ≤ harrisLyapunov a x * Real.exp (h * M) :=
        mul_le_mul hV (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hine hh.le))
          (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (-k * h) * harrisLyapunov a x +
          (Real.exp (h * M) - Real.exp (-k * h)) * harrisLyapunov a x := by ring
      _ ≤ _ := add_le_add_right (mul_le_mul hdelta hcentral (Real.exp_nonneg _) (by positivity)) _

/-- A normalizable convex potential with Lipschitz gradient admits an actual
uniform one-step Harris drift after measuring radius from a minimizer. -/
theorem convex_gibbs_ula_has_harris_drift (U : H → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) :
    ∃ center : H, ∃ a k B hmax : ℝ, 0 < a ∧ 0 < k ∧ 0 ≤ B ∧ 0 < hmax ∧
      ∀ h, 0 < h → h ≤ hmax → ∀ x : H,
        (∫⁻ ξ, ENNReal.ofReal (harrisLyapunov a
          (x - h • gradient U x + Real.sqrt (2 * h) • ξ - center)) ∂stdGaussian H) ≤
        ENNReal.ofReal (Real.exp (-k * h) * harrisLyapunov a (x - center) + h * B) := by
  obtain ⟨center, hmin, c, hc, b, hb, hcoerce⟩ :=
    convex_gibbs_exists_minimizer_coercivity U hU.continuous hconv hZ
  let W : H → ℝ := fun x ↦ U (x + center)
  have hWconv : ConvexOn ℝ Set.univ W := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
    have hw := hconv.2 (Set.mem_univ (x + center)) (Set.mem_univ (y + center)) hs ht hst
    have heq : s • (x + center) + t • (y + center) = (s • x + t • y) + center := by
      rw [smul_add, smul_add]
      have heq' : s • center + t • center = center := by rw [← add_smul, hst, one_smul]
      calc
        _ = (s • x + t • y) + (s • center + t • center) := by abel
        _ = _ := by rw [heq']
    simpa only [W, heq] using hw
  have hW : Differentiable ℝ W := hU.comp (differentiable_id.add_const center)
  have hgradient (x : H) : gradient W x = gradient U (x + center) := by
    have hg := (hU (x + center)).hasGradientAt.hasFDerivAt
    have hf := hg.comp x ((hasFDerivAt_id x).add_const center)
    rw [ContinuousLinearMap.comp_id] at hf
    exact (hasGradientAt_iff_hasFDerivAt.mpr (show HasFDerivAt W _ x from hf)).gradient
  have hcritical : gradient W 0 = 0 := by
    have hloc : IsLocalMin U center := Filter.Eventually.of_forall hmin
    rw [hgradient, zero_add, gradient, hloc.fderiv_eq_zero, map_zero]
  have hWLip : LipschitzWith L (gradient W) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [hgradient, dist_add_right] using hLip.dist_le_mul (x + center) (y + center)
  have hWlower (x : H) : c * ‖x‖ - b ≤ W x - W 0 := by
    simpa only [W, zero_add, add_sub_cancel_right] using hcoerce (x + center)
  let a := c / 64
  let k := a * c / 32
  let R := max 1 (max (2 * b / c) (64 * Module.finrank ℝ H / c))
  let M : ℝ := 2 * a ^ 2 + 2 * a * Module.finrank ℝ H
  let hmax := min (1 / (4 * a)) (1 / (2 * (L : ℝ)))
  let B := (M * Real.exp (hmax * M) + k) * Real.exp (a * Real.sqrt (1 + R ^ 2))
  have ha : 0 < a := by dsimp [a]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨center, a, k, B, hmax, ha, hk, by dsimp [B, M]; positivity,
    lt_min (by positivity) (by positivity), fun h hh hle x ↦ ?_⟩
  have hn : h ≤ 1 / (4 * a) := hle.trans (min_le_left _ _)
  have hl : h ≤ 1 / (2 * (L : ℝ)) := hle.trans (min_le_right _ _)
  have hnoise : 4 * a * h ≤ 1 := by
    nlinarith [(le_div_iff₀ (show 0 < 4 * a by positivity)).mp hn]
  have hstep : h * (L : ℝ) ≤ 1 / 2 := by
    linarith [(le_div_iff₀ (show 0 < 2 * (L : ℝ) by positivity)).mp hl]
  have hR : 1 ≤ R := le_max_left _ _
  have houter : 2 * b ≤ c * R := by
    have hx : 2 * b / c ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    nlinarith [(div_le_iff₀ hc).mp hx]
  have hsize : 64 * (Module.finrank ℝ H : ℝ) ≤ c * R := by
    have hx : 64 * Module.finrank ℝ H / c ≤ R :=
      (le_max_right _ _).trans (le_max_right _ _)
    nlinarith [(div_le_iff₀ hc).mp hx]
  have hdrift := convex_harris_ula_lyapunov_drift W L a h hmax c b R ha.le hh hle hc le_rfl
    hnoise hstep hWconv hW hWLip hcritical hR houter hsize hWlower (x - center)
  have htranslate (ξ : H) :
      x - center - h • gradient W (x - center) + Real.sqrt (2 * h) • ξ =
        x - h • gradient U x + Real.sqrt (2 * h) • ξ - center := by
    rw [hgradient, sub_add_cancel]
    abel
  simpa only [htranslate, B, M, k, mul_assoc] using hdrift

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
/-- The radial weight controls the usual quadratic cost after a missed meeting. -/
theorem harris_norm_sq_le_pairCost (a weight : ℝ) (ha : 0 < a) (hw : 0 < weight) (x y : H) :
    ‖x - y‖ ^ 2 ≤ (4 / (weight * a ^ 2)) *
      harrisPairCost (harrisLyapunov a) weight x y := by
  classical
  by_cases h : x = y
  · subst y
    simp [harrisPairCost]
  have hv (z : H) : a ^ 2 * ‖z‖ ^ 2 ≤ 2 * harrisLyapunov a z := by
    have hmono := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (norm_le_harrisRadius z) ha.le)
    unfold harrisLyapunov
    have hz : 0 ≤ a * ‖z‖ := mul_nonneg ha.le (norm_nonneg z)
    calc
      _ = (a * ‖z‖) ^ 2 := by ring
      _ ≤ 2 * Real.exp (a * ‖z‖) := by linarith [Real.quadratic_le_exp_of_nonneg hz]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by norm_num)
  have hnorm : ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have ht := pow_le_pow_left₀ (norm_nonneg (x - y)) (norm_sub_le x y) 2
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  rw [harrisPairCost, ite_eq_right h, div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos hw (sq_pos_of_pos ha))).mpr
  have hnw := mul_le_mul_of_nonneg_right hnorm (show 0 ≤ weight * a ^ 2 by positivity)
  have hx := mul_le_mul_of_nonneg_left (hv x) hw.le
  have hy := mul_le_mul_of_nonneg_left (hv y) hw.le
  nlinarith

end Radial

section CoupledLaw

variable {E : Type*} [MeasurableSpace E]

/-- The law obtained by repeatedly applying a single coupled transition. -/
def harrisCoupledLaw (K : Kernel E E) (γ : Measure E) : ℕ → Measure E
  | 0 => γ
  | n + 1 => K ∘ₘ harrisCoupledLaw K γ n

/-- A one-step weighted drift of an actual kernel iterates to all horizons. -/
theorem harris_lintegral_iterate_le (K : Kernel E E) (γ : Measure E)
    (cost : E → ℝ≥0∞) (hcost : Measurable cost) (rate : ℝ≥0∞)
    (hcontract : ∀ x, (∫⁻ y, cost y ∂K x) ≤ rate * cost x) (n : ℕ) :
    (∫⁻ y, cost y ∂harrisCoupledLaw K γ n) ≤
      rate ^ n * (∫⁻ y, cost y ∂γ) := by
  induction n with
  | zero => simp [harrisCoupledLaw]
  | succ n ih =>
    rw [harrisCoupledLaw, Measure.lintegral_bind K.aemeasurable hcost.aemeasurable]
    calc
      _ ≤ ∫⁻ x, rate * cost x ∂harrisCoupledLaw K γ n := lintegral_mono hcontract
      _ = rate * (∫⁻ x, cost x ∂harrisCoupledLaw K γ n) := lintegral_const_mul _ hcost
      _ ≤ _ := by
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_right ih _

end CoupledLaw

section Transport

variable {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H]

/-- Transfer a weighted coupling cost to a finite bound for extended Wasserstein distance. -/
theorem wasserstein2_le_sqrt_harris_cost {μ ν : Measure H} (γ : Coupling μ ν)
    (cost : H × H → ℝ≥0∞) (hcost : Measurable cost) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hdom : ∀ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ≤ ENNReal.ofReal A * cost p)
    (hbound : (∫⁻ p, cost p ∂γ.joint) ≤ ENNReal.ofReal B) :
    wasserstein2 μ ν ≤ ENNReal.ofReal (Real.sqrt (A * B)) := by
  have hmoment :
      (∫⁻ p : H × H, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂γ.joint)
        ≤ ENNReal.ofReal (A * B) := by
    calc
      _ ≤ ∫⁻ p, ENNReal.ofReal A * cost p ∂γ.joint := lintegral_mono hdom
      _ = ENNReal.ofReal A * (∫⁻ p, cost p ∂γ.joint) := lintegral_const_mul _ hcost
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal B := mul_le_mul_right hbound _
      _ = _ := (ENNReal.ofReal_mul hA).symm
  have hcostγ : couplingCost γ.joint ≤ ENNReal.ofReal (Real.sqrt (A * B)) := by
    unfold couplingCost
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (by fun_prop),
      Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA hB) (show 0 ≤ (1 / 2 : ℝ) by norm_num)]
    norm_num only [ENNReal.toReal_ofNat]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    convert hmoment using 2
    ext p
    rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  exact (wasserstein2_le_couplingCost γ).trans hcostγ

/-- The real-valued form of the finite weighted coupling bound. -/
theorem wasserstein2Real_le_sqrt_harris_cost {μ ν : Measure H} (γ : Coupling μ ν)
    (cost : H × H → ℝ≥0∞) (hcost : Measurable cost) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hdom : ∀ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ≤ ENNReal.ofReal A * cost p)
    (hbound : (∫⁻ p, cost p ∂γ.joint) ≤ ENNReal.ofReal B) :
    wasserstein2Real μ ν ≤ Real.sqrt (A * B) := by
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (wasserstein2_le_sqrt_harris_cost γ cost hcost A B hA hB hdom hbound)

/-- A contracting weighted coupling kernel gives geometric Wasserstein
mixing of its marginal laws. The specified coupling construction must
identify those marginals and supply the one-step weighted contraction. -/
theorem wasserstein2_harris_decay
    (K : Kernel (H × H) (H × H)) (γ : Measure (H × H))
    (cost : H × H → ℝ≥0∞) (hcost : Measurable cost)
    (rate A B : ℝ) (hrate : 0 ≤ rate) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcontract : ∀ p, (∫⁻ q, cost q ∂K p) ≤ ENNReal.ofReal rate * cost p)
    (hdom : ∀ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ≤ ENNReal.ofReal A * cost p)
    (hinit : (∫⁻ p, cost p ∂γ) ≤ ENNReal.ofReal B)
    (n : ℕ) (μ ν : Measure H)
    (hleft : (harrisCoupledLaw K γ n).map Prod.fst = μ)
    (hright : (harrisCoupledLaw K γ n).map Prod.snd = ν) :
    wasserstein2 μ ν ≤ ENNReal.ofReal (Real.sqrt (A * (rate ^ n * B))) := by
  let γn : Coupling μ ν := ⟨harrisCoupledLaw K γ n, hleft, hright⟩
  apply wasserstein2_le_sqrt_harris_cost γn cost hcost A _ hA (by positivity) hdom
  have htime := harris_lintegral_iterate_le K γ cost hcost (ENNReal.ofReal rate) hcontract n
  refine htime.trans ?_
  rw [ENNReal.ofReal_mul (pow_nonneg hrate _), ENNReal.ofReal_pow hrate]
  exact mul_le_mul_right hinit _

/-- The real-valued geometric bound from a contracting weighted coupling kernel. -/
theorem wasserstein2Real_harris_decay
    (K : Kernel (H × H) (H × H)) (γ : Measure (H × H))
    (cost : H × H → ℝ≥0∞) (hcost : Measurable cost)
    (rate A B : ℝ) (hrate : 0 ≤ rate) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcontract : ∀ p, (∫⁻ q, cost q ∂K p) ≤ ENNReal.ofReal rate * cost p)
    (hdom : ∀ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ≤ ENNReal.ofReal A * cost p)
    (hinit : (∫⁻ p, cost p ∂γ) ≤ ENNReal.ofReal B)
    (n : ℕ) (μ ν : Measure H)
    (hleft : (harrisCoupledLaw K γ n).map Prod.fst = μ)
    (hright : (harrisCoupledLaw K γ n).map Prod.snd = ν) :
    wasserstein2Real μ ν ≤ Real.sqrt (A * (rate ^ n * B)) := by
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (wasserstein2_harris_decay K γ cost hcost rate A B hrate hA hB hcontract hdom hinit
      n μ ν hleft hright)

end Transport

end ULA.Convex
