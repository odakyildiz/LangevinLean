import UnadjustedLangevin.Convex.ModeHinge
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Conditional second moments of transverse coordinates in the tapered family

The conditional density is even. Beyond radius `1 + |s|` each half of its
tail is exactly exponential with rate one.
-/

noncomputable section

open MeasureTheory Set Filter Real
open scoped Topology NNReal

namespace ULA.Convex

/-- Unnormalized density of a transverse coordinate at taper parameter `s`. -/
def axialFibreDensity (s y : ℝ) : ℝ :=
  exp (-axialHinge (y-s) - axialHinge (-y-s))

private lemma fibre_even (s y : ℝ) : axialFibreDensity s (-y) = axialFibreDensity s y := by
  unfold axialFibreDensity
  rw [neg_neg]
  congr 1
  ring

private lemma fibre_abs (s y : ℝ) : axialFibreDensity s |y| = axialFibreDensity s y := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, fibre_even]

private lemma fibre_tail {s y : ℝ} (h : 1 + |s| ≤ y) :
    axialFibreDensity s y = exp (s + 1 / 2) * exp (-y) := by
  unfold axialFibreDensity
  rw [hinge_linear (by linarith [le_abs_self s] : 1 ≤ y - s),
    hinge_zero (by linarith [neg_le_abs s] : -y - s ≤ 0), ← exp_add]
  congr 1
  ring

/-- All absolute moments of the unnormalized conditional law are finite. -/
theorem axialFibreDensity_integrable_abs_pow (s : ℝ) (n : ℕ) :
    Integrable (fun y : ℝ ↦ |y| ^ n * axialFibreDensity s y) := by
  have habs : Integrable (fun y : ℝ ↦ |y| ^ n * exp (-|y|)) := by
    by_contra hn
    have hh := integral_comp_abs (f := fun y : ℝ ↦ y ^ n * exp (-y))
    rw [integral_undef hn] at hh
    have he := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (a := (n : ℝ) + 1) (r := 1) (by positivity) zero_lt_one
    simp only [add_sub_cancel_right, Real.rpow_natCast, one_mul, Real.one_rpow,
      div_one, one_mul] at he
    rw [he] at hh
    linarith [Real.Gamma_pos_of_pos (show 0 < (n : ℝ) + 1 by positivity)]
  refine (habs.const_mul (exp (s + 1/2))).mono' (by unfold axialFibreDensity; fun_prop) ?_
  filter_upwards with y
  have hnon : 0 ≤ |y| ^ n * axialFibreDensity s y :=
    mul_nonneg (pow_nonneg (abs_nonneg _) _) (exp_nonneg _)
  rw [Real.norm_of_nonneg hnon,
    ← fibre_abs s y, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (abs_nonneg _) _)
  rw [axialFibreDensity, ← exp_add, exp_le_exp]
  linarith [hinge_lower (|y|-s), hinge_nonneg (-|y|-s)]

private lemma tail_mass (s a : ℝ) (ha : 1 + |s| ≤ a) :
    (∫ y in Ioi a, axialFibreDensity s y) = exp (s + 1/2) * exp (-a) := by
  calc
    _ = ∫ y in Ioi a, exp (s + 1/2) * exp (-y) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ hy ↦ fibre_tail (ha.trans hy.le)
    _ = _ := by rw [integral_const_mul, integral_exp_neg_Ioi]

private lemma half_mass_gt (s : ℝ) : 0 < ∫ y in Ioi 0, axialFibreDensity s y := by
  have hi : Integrable (axialFibreDensity s) := by
    simpa using axialFibreDensity_integrable_abs_pow s 0
  have hR : 0 ≤ 1 + |s| := by positivity
  have h := setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ ↦ exp_nonneg _)
    (ae_of_all _ fun _ hx ↦ (Ioi_subset_Ioi hR) hx)
  rw [tail_mass s (1 + |s|) le_rfl] at h
  exact (mul_pos (exp_pos _) (exp_pos _)).trans_le h

/-- Evenness gives twice the half-line mass and a zero first moment. -/
theorem axialFibreDensity_mass_and_mean (s : ℝ) :
    (∫ y, axialFibreDensity s y) = 2 * ∫ y in Ioi 0, axialFibreDensity s y ∧
    0 < (∫ y, axialFibreDensity s y) ∧ (∫ y, y * axialFibreDensity s y) = 0 := by
  have hm := integral_comp_abs (f := axialFibreDensity s)
  simp only [fibre_abs] at hm
  refine ⟨hm, hm.symm ▸ mul_pos (by norm_num) (half_mass_gt s), ?_⟩
  have hh := integral_neg_eq_self (fun y ↦ y * axialFibreDensity s y) volume
  simp only [fibre_even, neg_mul, integral_neg] at hh
  linarith

/-- The normalized mass above `R + u` on either side of the origin is at
most `exp(-u)` times that half's mass, with `R = 1 + |s|`. -/
theorem axialFibreDensity_tail_ratio_le (s u : ℝ) (hu : 0 ≤ u) :
    (∫ y in Ioi (1 + |s| + u), axialFibreDensity s y) /
      (∫ y in Ioi 0, axialFibreDensity s y) ≤ exp (-u) := by
  have hi : Integrable (axialFibreDensity s) := by
    simpa using axialFibreDensity_integrable_abs_pow s 0
  have hR : 0 ≤ 1 + |s| := by positivity
  have hh := setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ ↦ exp_nonneg _)
    (ae_of_all _ fun _ hx ↦ (Ioi_subset_Ioi hR) hx)
  apply (div_le_iff₀ (half_mass_gt s)).mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (exp_nonneg _))
  rw [tail_mass s _ (by linarith), tail_mass s _ le_rfl, neg_add (1 + |s|) u,
    exp_add (-(1 + |s|)) (-u)]
  apply le_of_eq
  ring

private lemma exp_second_tail (a : ℝ) :
    (∫ y in Ioi a, y ^ 2 * exp (-y)) = (a ^ 2 + 2*a + 2) * exp (-a) := by
  let F (x : ℝ) := -(x ^ 2 + 2*x + 2) * exp (-x)
  have hd (x : ℝ) : HasDerivAt F (x ^ 2 * exp (-x)) x := by
    unfold F
    convert (((((hasDerivAt_id x).pow 2).add ((hasDerivAt_id x).const_mul 2)).add_const 2).neg.mul
      (hasDerivAt_id x).neg.exp) using 1
    · ext z
      simp
    · simp
      ring
  have htop : Tendsto F atTop (𝓝 0) := by
    have hp := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).add
      (((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 2).add
      ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul 2))
    convert hp.neg using 1
    · ext x
      simp [F]
      ring
    · simp
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x (_ : x ∈ Ici a) ↦ hd x)
    (fun x _ ↦ mul_nonneg (sq_nonneg x) (exp_nonneg _)) htop]
  dsimp [F]
  ring

/-- The normalized second moment of the actual transverse density, also its
variance by symmetry, is at most the conditional second moment of its tail. -/
theorem axialFibreDensity_secondMoment_le (s : ℝ) :
    (∫ y : ℝ, y ^ 2 * axialFibreDensity s y) / (∫ y, axialFibreDensity s y) ≤
      (1 + |s|) ^ 2 + 2*(1 + |s|) + 2 := by
  let R := 1 + |s|
  let C := R ^ 2 + 2*R + 2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hi : Integrable (axialFibreDensity s) := by
    simpa using axialFibreDensity_integrable_abs_pow s 0
  have hj : Integrable (fun y ↦ y ^ 2 * axialFibreDensity s y) := by
    simpa only [sq_abs] using axialFibreDensity_integrable_abs_pow s 2
  have hbody : (∫ y in (0:ℝ)..R, y ^ 2 * axialFibreDensity s y) ≤
      ∫ y in (0:ℝ)..R, C * axialFibreDensity s y := by
    apply intervalIntegral.integral_mono_on hR hj.intervalIntegrable
      (hi.const_mul C).intervalIntegrable
    intro y hy
    apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
    have := (sq_le_sq₀ hy.1 hR).mpr hy.2
    dsimp [C]
    linarith
  have htail : (∫ y in Ioi R, y ^ 2 * axialFibreDensity s y) =
      ∫ y in Ioi R, C * axialFibreDensity s y := by
    calc
      _ = ∫ y in Ioi R, exp (s + 1/2) * (y^2 * exp (-y)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y hy
        dsimp only
        rw [fibre_tail (s := s) hy.le]
        ring
      _ = _ := by
        rw [integral_const_mul, exp_second_tail, integral_const_mul, tail_mass s R le_rfl]
        dsimp [C]
        ring
  have hall := add_le_add hbody htail.le
  rw [intervalIntegral.integral_interval_add_Ioi hj.integrableOn hj.integrableOn,
    intervalIntegral.integral_interval_add_Ioi (hi.const_mul C).integrableOn
      (hi.const_mul C).integrableOn, integral_const_mul] at hall
  have hm := integral_comp_abs (f := axialFibreDensity s)
  have hn := integral_comp_abs (f := fun y ↦ y^2 * axialFibreDensity s y)
  simp only [fibre_abs, sq_abs] at hm hn
  rw [hm, hn]
  apply (div_le_iff₀ (mul_pos (by norm_num) (half_mass_gt s))).mpr
  dsimp only [C, R] at hall
  linarith

/-- A scalar observable in one coordinate of a finite product density. -/
theorem integral_product_density_coordinate {ι : Type*} [Fintype ι] (D : ι → ℝ → ℝ)
    (j : ι) (c : ℝ) (f : ℝ → ℝ) (hD : (∫ y, D j y) ≠ 0) :
    (∫ x : ι → ℝ, (c * ∏ i, D i (x i)) * f (x j)) =
      (∫ x : ι → ℝ, c * ∏ i, D i (x i)) * ((∫ y, D j y * f y) / ∫ y, D j y) := by
  classical
  let T (i : ι) (y : ℝ) := if i = j then f y else 1
  have heq (x : ι → ℝ) : (c * ∏ i, D i (x i)) * f (x j) =
      c * ∏ i, (D i (x i) * T i (x i)) := by
    rw [Finset.prod_mul_distrib]
    simp [T, mul_assoc]
  simp_rw [heq]
  rw [integral_const_mul, integral_const_mul, integral_fintype_prod_volume_eq_prod D,
    integral_fintype_prod_volume_eq_prod (fun i y ↦ D i y * T i y)]
  rw [← Finset.prod_erase_mul (s := Finset.univ) (fun i ↦ ∫ y, D i y * T i y)
    (Finset.mem_univ j), ← Finset.prod_erase_mul (s := Finset.univ) (fun i ↦ ∫ y, D i y)
    (Finset.mem_univ j)]
  have he : (∏ i ∈ Finset.univ.erase j, ∫ y, D i y * T i y) =
      ∏ i ∈ Finset.univ.erase j, ∫ y, D i y := by
    exact Finset.prod_congr rfl fun i hi ↦ by simp [T, (Finset.mem_erase.mp hi).1]
  rw [he]
  simp only [T, ite_true]
  field_simp

/-- The unnormalized standard Gaussian has equal zeroth and second moments. -/
theorem integral_gaussian_density_sq :
    (∫ y : ℝ, exp (-(1/2) * y ^ 2) * y ^ 2) = ∫ y : ℝ, exp (-(1/2) * y ^ 2) := by
  open ProbabilityTheory in
  have hv := variance_eq_integral (μ := gaussianReal 0 1) (X := id) measurable_id.aemeasurable
  open ProbabilityTheory in
  simp only [variance_id_gaussianReal, NNReal.coe_one, id_eq,
    integral_id_gaussianReal, sub_zero] at hv
  open ProbabilityTheory in
  simp only [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0),
    smul_eq_mul] at hv
  have hn := ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have he (y : ℝ) : ProbabilityTheory.gaussianPDFReal 0 1 y =
      (sqrt (2 * π))⁻¹ * exp (-(1/2) * y ^ 2) := by
    simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    congr 2
    ring
  simp_rw [he, mul_assoc] at hv
  simp_rw [he] at hn
  rw [integral_const_mul] at hv hn
  have hpos : 0 < (sqrt (2 * π))⁻¹ := by positivity
  exact (mul_left_cancel₀ hpos.ne' (hv.symm.trans hn.symm))

end ULA.Convex
