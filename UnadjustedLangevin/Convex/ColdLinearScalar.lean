import UnadjustedLangevin.Convex.ColdGaussianPotential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option linter.style.header false

/-! # A one-dimensional log-cosh potential with linear tails -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex.ColdLinear

def linearPart (a x : ℝ) := Real.log (Real.cosh (a * x))

def linearSlope (a x : ℝ) := Real.sinh (a * x) / Real.cosh (a * x) * a

lemma linearPart_deriv (a x : ℝ) : HasDerivAt (linearPart a) (linearSlope a x) x :=
  ((Real.hasDerivAt_cosh (a * x)).log (Real.cosh_pos _).ne').comp x
    (hasDerivAt_id' x |>.const_mul a |>.congr_deriv (by ring))

lemma linearSlope_deriv (a x : ℝ) :
    HasDerivAt (linearSlope a) (a ^ 2 / Real.cosh (a * x) ^ 2) x := by
  have h := ((Real.hasDerivAt_sinh (a*x)).div (Real.hasDerivAt_cosh (a*x))
    (Real.cosh_pos _).ne').comp x ((hasDerivAt_id' x).const_mul a)
  apply (h.mul_const a).congr_deriv
  rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq]
  ring

lemma linearPart_convex (a : ℝ) : ConvexOn ℝ univ (linearPart a) := by
  have hd : Differentiable ℝ (linearPart a) := fun x ↦ (linearPart_deriv a x).differentiableAt
  have h' : deriv (linearPart a) = linearSlope a := funext fun x ↦ (linearPart_deriv a x).deriv
  refine convexOn_of_deriv2_nonneg' convex_univ hd.differentiableOn ?_ ?_
  · rw [h']
    exact fun x _ ↦ (linearSlope_deriv a x).differentiableAt.differentiableWithinAt
  · intro x _
    change 0 ≤ deriv (deriv (linearPart a)) x
    rw [h', (linearSlope_deriv a x).deriv]
    positivity

lemma linearSlope_lip {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    LipschitzWith 1 (linearSlope a) := by
  apply lipschitzWith_of_nnnorm_deriv_le fun x ↦ (linearSlope_deriv a x).differentiableAt
  intro x
  change ‖deriv (linearSlope a) x‖ ≤ (1 : ℝ)
  rw [(linearSlope_deriv a x).deriv, Real.norm_of_nonneg (by positivity)]
  exact div_le_one_of_le₀
    (pow_le_pow_left₀ ha.le (ha'.trans (Real.one_le_cosh _)) _) (by positivity)

lemma linearSlope_lower {a : ℝ} (ha : 0 < a) (x : ℝ) : -a ≤ linearSlope a x := by
  have h : -1 ≤ Real.sinh (a*x) / Real.cosh (a*x) := by
    rw [le_div_iff₀ (Real.cosh_pos _), Real.cosh_eq, Real.sinh_eq]
    linarith only [Real.exp_pos (a*x)]
  simpa only [linearSlope, neg_mul, one_mul] using mul_le_mul_of_nonneg_right h ha.le

lemma linearPart_partition {a : ℝ} (ha : 0 < a) :
    0 < (∫ y, Real.exp (-linearPart a y)) ∧
      (∫ y, Real.exp (-linearPart a y)) ≤ 4 / a := by
  let D (y : ℝ) := Real.exp (-linearPart a y)
  have hm : Continuous D :=
    (Real.continuous_exp.comp (show Continuous (linearPart a) from
      (show Differentiable ℝ (linearPart a) from
        fun x ↦ (linearPart_deriv _ _).differentiableAt).continuous).neg)
  have hb (x : ℝ) : D x ≤ 2 * Real.exp (a*x) ∧ D x ≤ 2 * Real.exp (-a*x) := by
    unfold D linearPart
    rw [Real.exp_neg, Real.exp_log (Real.cosh_pos _), Real.cosh_eq]
    have h₁ := Real.exp_pos (a*x)
    have h₂ := Real.exp_pos (-(a*x))
    have heq : Real.exp (a*x) * Real.exp (-(a*x)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    constructor
    · rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith only [heq, sq_nonneg (Real.exp (a*x))]
    · rw [neg_mul, inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith only [heq, sq_nonneg (Real.exp (-(a*x)))]
  have h₁ := (integrableOn_exp_mul_Iic ha 0).const_mul (2 : ℝ)
  have h₂ := (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).const_mul (2 : ℝ)
  have hn (x : ℝ) : ‖D x‖ = D x := Real.norm_of_nonneg (Real.exp_nonneg _)
  have hL : IntegrableOn D (Iic 0) :=
    h₁.mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ (hn x).le.trans (hb x).1)
  have hR : IntegrableOn D (Ioi 0) :=
    h₂.mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ (hn x).le.trans (hb x).2)
  have hD : Integrable D := by
    simpa only [Iic_union_Ioi, integrableOn_univ] using hL.union hR
  refine ⟨integral_exp_pos hD, ?_⟩
  rw [← integral_add_compl measurableSet_Iic hD, compl_Iic]
  apply (add_le_add (setIntegral_mono hL h₁ (fun x ↦ (hb x).1))
    (setIntegral_mono hR h₂ (fun x ↦ (hb x).2))).trans_eq
  rw [integral_const_mul, integral_const_mul, integral_exp_mul_Iic ha,
    integral_exp_mul_Ioi (neg_neg_of_pos ha), mul_zero, mul_zero, Real.exp_zero]
  ring

lemma linearPart_center (a : ℝ) : (∫ x, Real.exp (-linearPart a x) * x) = 0 := by
  have h := integral_neg_eq_self (fun x ↦ Real.exp (-linearPart a x) * x) volume
  simp only [linearPart, mul_neg, Real.cosh_neg, integral_neg] at h
  exact eq_zero_of_neg_eq h

end ULA.Convex.ColdLinear
