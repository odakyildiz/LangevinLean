import UnadjustedLangevin.Convex.Coercivity
import UnadjustedLangevin.Convex.BlockMoments
import UnadjustedLangevin.LSI.GaussianDrift
import UnadjustedLangevin.TransportMoments
import Mathlib.Analysis.Calculus.ParametricIntegral

set_option linter.style.header false

/-!
# The first-order lower bound for stationary convex ULA

The Gibbs second-moment identity follows by differentiating the partition
integral under dilation about a minimizer. The analogous ULA identity
contains the additional step-size term.
-/

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ULA.Convex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

omit [CompleteSpace H] in
private theorem density_integrable (U : H → ℝ) (hU : Continuous U)
    (hZ : gibbsPartition U ≠ ⊤) : Integrable (fun x ↦ Real.exp (-U x)) volume :=
  ⟨(Real.continuous_exp.comp hU.neg).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)).mpr hZ.lt_top⟩

omit [CompleteSpace H] in
private theorem partition_toReal_eq (U : H → ℝ) (hU : Continuous U)
    (hZ : gibbsPartition U ≠ ⊤) :
    (gibbsPartition U).toReal = ∫ x, Real.exp (-U x) := by
  change (∫⁻ x : H, ENNReal.ofReal (Real.exp (-U x))).toReal = _
  rw [← ofReal_integral_eq_lintegral_ofReal (density_integrable U hU hZ)
    (Eventually.of_forall fun _ ↦ Real.exp_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.exp_nonneg _)]

omit [CompleteSpace H] in
private theorem density_weighted_sq_integrable (U : H → ℝ) (hU : Continuous U)
    (hconv : ConvexOn ℝ univ U) (hZ : gibbsPartition U ≠ ⊤) (c : H) :
    Integrable (fun x ↦ Real.exp (-U x) * ‖x - c‖ ^ 2) volume := by
  have hpos := integral_exp_pos (density_integrable U hU hZ)
  have hZ₀ : gibbsPartition U ≠ 0 := by
    intro hz
    rw [← partition_toReal_eq U hU hZ, hz, ENNReal.toReal_zero] at hpos
    exact (lt_irrefl 0) hpos
  have hI := convex_gibbs_integrable_norm_pow U hU hconv hZ c 2
  rw [gibbsMeasure, integrable_smul_measure (ENNReal.inv_ne_zero.mpr hZ)
    (ENNReal.inv_ne_top.mpr hZ₀)] at hI
  have hWeight : Measurable (gibbsWeight U) :=
    (Real.continuous_exp.comp hU.neg).measurable.ennreal_ofReal
  simpa only [gibbsWeight, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' hWeight
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hI

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private theorem critical_gradient_norm_le (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (c : H) (hcrit : gradient U c = 0) (z : H) :
    ‖gradient U z‖ ≤ (L : ℝ) * ‖z - c‖ := by
  simpa only [dist_eq_norm, hcrit, sub_zero] using hLip.dist_le_mul z c

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private theorem convex_potential_dilation_mono (U : H → ℝ) (hU : Differentiable ℝ U)
    (hconv : ConvexOn ℝ univ U) (c r : H) (hcrit : gradient U c = 0)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (hst : s ≤ t) :
    U (c + s • r) ≤ U (c + t • r) := by
  let a := s / t
  have ha₀ : 0 ≤ a := div_nonneg hs ht.le
  have ha₁ : a ≤ 1 := (div_le_iff₀ ht).mpr (by simpa using hst)
  have hconvex := hconv.2 (Set.mem_univ c) (Set.mem_univ (c + t • r))
    (sub_nonneg.mpr ha₁) ha₀ (sub_add_cancel 1 a)
  have ha : a * t = s := div_mul_cancel₀ s ht.ne'
  have heq : (1 - a) • c + a • (c + t • r) = c + s • r := by
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul, ha]
  rw [heq, smul_eq_mul, smul_eq_mul] at hconvex
  have hmin := ULA.convex_first_order hconv hU c (c + t • r)
  rw [← inner_gradient_left, hcrit, inner_zero_left, add_zero] at hmin
  nlinarith only [hconvex, mul_le_mul_of_nonneg_left hmin (sub_nonneg.mpr ha₁)]

set_option maxHeartbeats 1000000 in
-- Differentiating the normalized integral uses several local integrands and bounds.
/-- The Gibbs virial identity follows from the derivative of its partition
integral under a dilation about a critical point of the convex potential. -/
theorem convex_gibbs_integral_radial_score (U : H → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U) (hLip : LipschitzWith L (gradient U))
    (hZ : gibbsPartition U ≠ ⊤) (c : H) (hcrit : gradient U c = 0) :
    (∫ x, ⟪gradient U x, x - c⟫ ∂gibbsMeasure U) = (Module.finrank ℝ H : ℝ) := by
  let F (t : ℝ) (x : H) := Real.exp (-U (c + t • (x - c)))
  let F' (t : ℝ) (x : H) := -(Real.exp (-U (c + t • (x - c))) *
    ⟪gradient U (c + t • (x - c)), x - c⟫)
  let Z := ∫ x, Real.exp (-U x)
  let d := Module.finrank ℝ H
  have hZU : 0 < Z := integral_exp_pos (density_integrable U hU.continuous hZ)
  have hUcont := hU.continuous
  have hgcont := hLip.continuous
  have hOne (x : H) : c + (1 : ℝ) • (x - c) = x := by rw [one_smul]; abel
  have hF0 : Integrable (F 1) volume := by
    simpa only [F, hOne] using density_integrable U hUcont hZ
  have hFcont (t : ℝ) : Continuous (F t) := by unfold F; fun_prop
  have hF'cont : Continuous (F' 1) := by unfold F'; fun_prop
  have hderiv (t : ℝ) (x : H) : HasDerivAt (fun v ↦ F v x) (F' t x) t := by
    have hline : HasDerivAt (fun v : ℝ ↦ c + v • (x - c)) (x - c) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - c)).const_add c
    have hval := (hU (c + t • (x - c))).hasFDerivAt.comp_hasDerivAt t hline
    simpa only [F, F', Function.comp_def, inner_gradient_left, mul_neg, Pi.neg_apply] using
      hval.neg.exp
  let D (x : H) := (2 * (L : ℝ)) * Real.exp (-U (c + (1 / 2 : ℝ) • (x - c))) * ‖x - c‖ ^ 2
  have hD : Integrable D volume := by
    let q (x : H) := Real.exp (-U x) * ‖x - c‖ ^ 2
    have hq : Integrable q volume := density_weighted_sq_integrable U hUcont hconv hZ c
    have hqHalf := ((hq.comp_add_left c).comp_smul
      (show (1 / 2 : ℝ) ≠ 0 by norm_num)).comp_sub_right c
    apply (hqHalf.const_mul (8 * (L : ℝ))).congr
    refine Eventually.of_forall fun x ↦ ?_
    change 8 * (L : ℝ) * q (c + (1 / 2 : ℝ) • (x - c)) = D x
    have hcancel : (c + (1 / 2 : ℝ) • (x - c)) - c = (1 / 2 : ℝ) • (x - c) := by abel
    simp only [q, D, hcancel, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
    ring
  have hBound (t : ℝ) (ht : t ∈ Ioo (1 / 2 : ℝ) 2) (x : H) : ‖F' t x‖ ≤ D x := by
    have ht₀ : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans ht.1
    have hUmono := convex_potential_dilation_mono U hU hconv c (x - c) hcrit
      (by norm_num : (0 : ℝ) ≤ 1 / 2) ht₀ ht.1.le
    have hnorm := critical_gradient_norm_le U L hLip c hcrit (c + t • (x - c))
    rw [show (c + t • (x - c)) - c = t • (x - c) by abel, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht₀] at hnorm
    have hgust := abs_real_inner_le_norm (gradient U (c + t • (x - c))) (x - c)
    have hprod : |⟪gradient U (c + t • (x - c)), x - c⟫| ≤
        2 * (L : ℝ) * ‖x - c‖ ^ 2 := by
      refine hgust.trans ?_
      have hnorm' := mul_le_mul_of_nonneg_right hnorm (norm_nonneg (x - c))
      have htl := mul_le_mul_of_nonneg_left ht.2.le (show 0 ≤ (L : ℝ) * ‖x - c‖ ^ 2 by positivity)
      nlinarith only [hnorm', htl]
    unfold F' D
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    have he := Real.exp_le_exp.mpr (neg_le_neg hUmono)
    nlinarith only [mul_le_mul he hprod (abs_nonneg _) (Real.exp_nonneg _)]
  have hInterval : Ioo (1 / 2 : ℝ) 2 ∈ 𝓝 (1 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have hDifferentiation := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := D) hInterval
    (Eventually.of_forall fun t ↦ (hFcont t).aestronglyMeasurable) hF0
    hF'cont.aestronglyMeasurable
    (Eventually.of_forall fun x t ht ↦ hBound t ht x) hD
    (Eventually.of_forall fun x t _ ↦ hderiv t x)).2
  have hPartition (t : ℝ) (ht : 0 < t) : (∫ x, F t x) = (t ^ d)⁻¹ * Z := by
    let p (x : H) := Real.exp (-U (c + x))
    calc
      _ = ∫ r, p (t • r) ∂volume :=
        integral_sub_right_eq_self (fun r ↦ p (t • r)) c
      _ = _ := by
        rw [Measure.integral_comp_smul_of_nonneg (volume : Measure H) p t (hR := ht.le),
          smul_eq_mul]
        unfold p Z
        rw [integral_add_left_eq_self (fun x : H ↦ Real.exp (-U x)) c]
  have hDerivative : HasDerivAt (fun t : ℝ ↦ (t ^ d)⁻¹ * Z) (-(d : ℝ) * Z) 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).pow d).inv (by simp)).mul_const Z
  have hn : ∀ᶠ t : ℝ in 𝓝 1, 0 < t := Ioi_mem_nhds zero_lt_one
  have hSame : (fun t ↦ ∫ x, F t x) =ᶠ[𝓝 1] (fun t : ℝ ↦ (t ^ d)⁻¹ * Z) :=
    hn.mono (fun t ht ↦ hPartition t ht)
  have hEq := hDifferentiation.unique (hDerivative.congr_of_eventuallyEq hSame)
  have hDens : (∫ x, Real.exp (-U x) * ⟪gradient U x, x - c⟫) = (d : ℝ) * Z := by
    change (∫ x, -(Real.exp (-U (c + (1 : ℝ) • (x - c))) *
      ⟪gradient U (c + (1 : ℝ) • (x - c)), x - c⟫)) = _ at hEq
    simp_rw [hOne, integral_neg] at hEq
    linarith only [hEq]
  rw [gibbsMeasure, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul
      (f := gibbsWeight U) (Real.continuous_exp.comp hUcont.neg).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [gibbsWeight, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
  rw [hDens, partition_toReal_eq U hUcont hZ]
  change Z⁻¹ * ((d : ℝ) * Z) = (d : ℝ)
  field_simp [hZU.ne']

private theorem radial_score_memLp_gradient (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (c : H) (hcrit : gradient U c = 0)
    (μ : Measure H) (hMom : MemLp (fun x : H ↦ x - c) 2 μ) : MemLp (gradient U) 2 μ := by
  refine (hMom.const_smul (L : ℝ)).of_le hLip.continuous.aestronglyMeasurable ?_
  refine Eventually.of_forall fun x ↦ ?_
  simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg L.coe_nonneg] using
    critical_gradient_norm_le U L hLip c hcrit x

omit [FiniteDimensional ℝ H] in
private theorem radial_score_integrable (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (c : H) (hcrit : gradient U c = 0)
    (μ : Measure H) (hMom : MemLp (fun x : H ↦ x - c) 2 μ) :
    Integrable (fun x ↦ ⟪gradient U x, x - c⟫) μ := by
  have hInt := (hMom.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul (L : ℝ)
  have hm : Continuous (fun x : H ↦ ⟪gradient U x, x - c⟫) := by
    exact hLip.continuous.inner (continuous_id.sub continuous_const)
  refine hInt.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have h := (abs_real_inner_le_norm (gradient U x) (x - c)).trans
    (mul_le_mul_of_nonneg_right (critical_gradient_norm_le U L hLip c hcrit x) (norm_nonneg _))
  simpa only [pow_two, mul_assoc] using h

/-- The centered second moment after one Euler step contains the noise variance
and the squared deterministic displacement. Expanding the latter isolates
the radial score and the squared gradient. -/
theorem convex_ula_radial_moment_step (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (c : H) (hcrit : gradient U c = 0)
    (h : ℝ) (hh : 0 < h) (ν : Measure H) [IsProbabilityMeasure ν]
    (hMom : MemLp (fun x : H ↦ x - c) 2 ν) :
    2 * h * (Module.finrank ℝ H : ℝ) ≤ (∫ x, ‖x - c‖ ^ 2 ∂ulaLawStep U h ν) ∧
    (∫ x, ‖x - c‖ ^ 2 ∂ulaLawStep U h ν) =
      (∫ x, ‖x - c‖ ^ 2 ∂ν) - 2 * h * (∫ x, ⟪gradient U x, x - c⟫ ∂ν) +
      h ^ 2 * (∫ x, ‖gradient U x‖ ^ 2 ∂ν) + 2 * h * (Module.finrank ℝ H : ℝ) := by
  let g := gradient U
  let Y (x : H) := (x - c) - h • g x
  let Q (x : H) := ‖x - c‖ ^ 2
  have hY : MemLp Y 2 ν :=
    hMom.sub ((radial_score_memLp_gradient U L hLip c hcrit ν hMom).const_smul h)
  have hscore : Integrable (fun x ↦ ⟪g x, x - c⟫) ν :=
    radial_score_integrable U L hLip c hcrit ν hMom
  have hQInt : Integrable Q ν := hMom.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hGInt : Integrable (fun x ↦ ‖g x‖ ^ 2) ν :=
    (radial_score_memLp_gradient U L hLip c hcrit ν hMom).integrable_norm_pow
      (by norm_num : (2 : ℕ) ≠ 0)
  have hMoment : (∫ x, Q x ∂ulaLawStep U h ν) = (∫ x, ‖Y x‖ ^ 2 ∂ν) +
      2 * h * (Module.finrank ℝ H : ℝ) := by
    have hprop : Measurable (fun p : H × H ↦ malaProposal U h p.1 p.2) :=
      malaProposal_measurable U h L hLip
    have hqm : Continuous Q := by unfold Q; fun_prop
    calc
      _ = ∫ p : H × H, Q (malaProposal U h p.1 p.2) ∂ν.prod (stdGaussian H) :=
        integral_map hprop.aemeasurable hqm.aestronglyMeasurable
      _ = ∫ p : H × H, ‖(1 : ℝ) • Y p.1 + Real.sqrt (2 * h) • p.2‖ ^ 2
          ∂ν.prod (stdGaussian H) := by
        apply integral_congr_ae
        refine Eventually.of_forall fun p ↦ ?_
        change Q (malaProposal U h p.1 p.2) =
          ‖(1 : ℝ) • Y p.1 + Real.sqrt (2 * h) • p.2‖ ^ 2
        rw [one_smul]
        unfold Q Y g malaProposal
        abel_nf
      _ = _ := by
        rw [ULA.LSI.integral_norm_sq_affine_stdGaussian ν Y hY, one_pow, one_mul,
          Real.sq_sqrt (by positivity)]
  refine ⟨(le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)).trans_eq hMoment.symm, ?_⟩
  have hExpand (x : H) : ‖Y x‖ ^ 2 =
      Q x - 2 * h * ⟪g x, x - c⟫ + h ^ 2 * ‖g x‖ ^ 2 := by
    simp only [Y, Q, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm (x - c)]
    ring
  simp_rw [hExpand] at hMoment
  have hscaleInt : Integrable (fun x ↦ 2 * h * ⟪g x, x - c⟫) ν :=
    hscore.const_mul (2 * h)
  have hsubInt : Integrable (fun x ↦ Q x - 2 * h * ⟪g x, x - c⟫) ν :=
    hQInt.sub hscaleInt
  rw [integral_add hsubInt (hGInt.const_mul (h ^ 2)), integral_sub hQInt hscaleInt,
    integral_const_mul, integral_const_mul] at hMoment
  exact hMoment

/-- The stationary second moment of the Euler scheme gives the Gibbs virial
identity with an additional positive discretization term. -/
theorem convex_ula_invariant_radial_score (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (c : H) (hcrit : gradient U c = 0)
    (h : ℝ) (hh : 0 < h) (ν : Measure H) [IsProbabilityMeasure ν]
    (hinvariant : ulaLawStep U h ν = ν) (hMom : MemLp (fun x : H ↦ x - c) 2 ν) :
    (∫ x, ⟪gradient U x, x - c⟫ ∂ν) = (Module.finrank ℝ H : ℝ) +
      h / 2 * (∫ x, ‖gradient U x‖ ^ 2 ∂ν) := by
  have hMoment := (convex_ula_radial_moment_step U L hLip c hcrit h hh ν hMom).2
  rw [hinvariant] at hMoment
  apply (mul_left_cancel₀ hh.ne')
  nlinarith only [hMoment]

private theorem integral_mul_le_sqrt_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f g : Ω → ℝ) (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hf₀ : ∀ ω, 0 ≤ f ω) (hg₀ : ∀ ω, 0 ≤ g ω) :
    (∫ ω, f ω * g ω ∂P) ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) *
      Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have hc : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hf' : MemLp f (ENNReal.ofReal 2) P := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal 2) P := by simpa using hg
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using
    integral_mul_le_Lp_mul_Lq_of_nonneg hc (Eventually.of_forall hf₀)
      (Eventually.of_forall hg₀) hf' hg'

omit [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] in
private theorem lpNorm_two_eq_sqrt_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → H) (hf : MemLp f 2 P) :
    lpNorm f 2 P = Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable,
    Real.sqrt_eq_rpow]
  norm_num [Real.rpow_two]

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private theorem radial_score_secant_bound (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (c : H) (hcrit : gradient U c = 0) (x y : H) :
    |⟪gradient U x, x - c⟫ - ⟪gradient U y, y - c⟫| ≤
      (L : ℝ) * (‖x - c‖ + ‖y - c‖) * ‖x - y‖ := by
  have hdecomp : ⟪gradient U x, x - c⟫ - ⟪gradient U y, y - c⟫ =
      ⟪gradient U x - gradient U y, x - c⟫ + ⟪gradient U y, x - y⟫ := by
    rw [inner_sub_left, inner_sub_right]
    simp only [inner_sub_right]
    ring
  rw [hdecomp]
  have hG : ‖gradient U x - gradient U y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hLip.dist_le_mul x y
  have hG' := critical_gradient_norm_le U L hLip c hcrit y
  calc
    _ ≤ |⟪gradient U x - gradient U y, x - c⟫| + |⟪gradient U y, x - y⟫| := abs_add_le ..
    _ ≤ ‖gradient U x - gradient U y‖ * ‖x - c‖ + ‖gradient U y‖ * ‖x - y‖ :=
      add_le_add (abs_real_inner_le_norm ..) (abs_real_inner_le_norm ..)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hG (norm_nonneg (x - c)),
      mul_le_mul_of_nonneg_right hG' (norm_nonneg (x - y))]

/-- Cauchy--Schwarz bounds the radial score by the product of two RMS norms. -/
theorem integral_radial_score_le_sqrt_moments (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (c : H) (hcrit : gradient U c = 0)
    (ν : Measure H) (hMom : MemLp (fun x : H ↦ x - c) 2 ν) :
    (∫ x, ⟪gradient U x, x - c⟫ ∂ν) ≤
      Real.sqrt (∫ x, ‖gradient U x‖ ^ 2 ∂ν) * Real.sqrt (∫ x, ‖x - c‖ ^ 2 ∂ν) := by
  have hg := radial_score_memLp_gradient U L hLip c hcrit ν hMom
  have hscore := radial_score_integrable U L hLip c hcrit ν hMom
  have hmul : Integrable (fun x ↦ ‖gradient U x‖ * ‖x - c‖) ν :=
    hg.norm.integrable_mul hMom.norm
  exact (integral_mono hscore hmul (fun x ↦ real_inner_le_norm ..)).trans
    (integral_mul_le_sqrt_sq ν _ _ hg.norm hMom.norm
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))

set_option maxHeartbeats 1000000 in
-- The explicit coupling computation keeps the two marginal moment bounds separate.
omit [FiniteDimensional ℝ H] in
/-- The change in radial score between two laws is controlled by the transport
cost of any coupling when both centered second moments are at most S. -/
theorem radial_score_integral_gap_transport (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (c : H) (hcrit : gradient U c = 0)
    (μ ν : Measure H) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (fun x : H ↦ x - c) 2 μ) (hν : MemLp (fun x : H ↦ x - c) 2 ν)
    (S : ℝ) (hμS : (∫ x, ‖x - c‖ ^ 2 ∂μ) ≤ S)
    (hνS : (∫ x, ‖x - c‖ ^ 2 ∂ν) ≤ S)
    (γ : Coupling μ ν) :
    (∫ x, ⟪gradient U x, x - c⟫ ∂μ) - (∫ x, ⟪gradient U x, x - c⟫ ∂ν) ≤
      2 * (L : ℝ) * Real.sqrt S * (couplingCost γ.joint).toReal := by
  let P := γ.joint
  have : IsProbabilityMeasure P := γ.isProbabilityMeasure
  let X (p : H × H) := p.1 - c
  let Y (p : H × H) := p.2 - c
  let G (p : H × H) := p.1 - p.2
  let V (p : H × H) := ‖X p‖ + ‖Y p‖
  let Q (x : H) := ⟪gradient U x, x - c⟫
  have hQcont : Continuous Q := hLip.continuous.inner (continuous_id.sub continuous_const)
  have hX : MemLp X 2 P :=
    hμ.comp_measurePreserving ⟨measurable_fst, γ.fst⟩
  have hY : MemLp Y 2 P :=
    hν.comp_measurePreserving ⟨measurable_snd, γ.snd⟩
  have hG : MemLp G 2 P := by
    refine (hX.sub hY).ae_eq (Eventually.of_forall fun p ↦ ?_)
    change p.1 - c - (p.2 - c) = p.1 - p.2
    abel
  have hV : MemLp V 2 P := hX.norm.add hY.norm
  have hμi : Integrable Q μ := radial_score_integrable U L hLip c hcrit μ hμ
  have hνi : Integrable Q ν := radial_score_integrable U L hLip c hcrit ν hν
  have hi₁ : Integrable (fun p : H × H ↦ Q p.1) P :=
    MeasurePreserving.integrable_comp_of_integrable ⟨measurable_fst, γ.fst⟩ hμi
  have hi₂ : Integrable (fun p : H × H ↦ Q p.2) P :=
    MeasurePreserving.integrable_comp_of_integrable ⟨measurable_snd, γ.snd⟩ hνi
  have hQmap₁ : (∫ p : H × H, Q p.1 ∂P) = ∫ x, Q x ∂μ := by
    rw [← γ.fst]
    exact (integral_map measurable_fst.aemeasurable hQcont.aestronglyMeasurable).symm
  have hQmap₂ : (∫ p : H × H, Q p.2 ∂P) = ∫ x, Q x ∂ν := by
    rw [← γ.snd]
    exact (integral_map measurable_snd.aemeasurable hQcont.aestronglyMeasurable).symm
  have hmul : Integrable (fun p ↦ V p * ‖G p‖) P := hV.integrable_mul hG.norm
  have hdiff : ∫ p : H × H, Q p.1 - Q p.2 ∂P ≤ (L : ℝ) * ∫ p, V p * ‖G p‖ ∂P := by
    rw [← integral_const_mul]
    refine integral_mono (hi₁.sub hi₂) (hmul.const_mul _) (fun p ↦ ?_)
    have hb := (le_abs_self (Q p.1 - Q p.2)).trans
      (radial_score_secant_bound U L hLip c hcrit p.1 p.2)
    simpa only [Q, V, X, Y, G, mul_assoc] using hb
  have hXV : (∫ p, ‖X p‖ ^ 2 ∂P) ≤ S := by
    have hF : Continuous (fun x : H ↦ ‖x - c‖ ^ 2) := by fun_prop
    calc
      _ = ∫ x, ‖x - c‖ ^ 2 ∂P.map Prod.fst :=
        (integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable).symm
      _ ≤ S := by rw [show P.map Prod.fst = μ from γ.fst]; exact hμS
  have hYV : (∫ p, ‖Y p‖ ^ 2 ∂P) ≤ S := by
    have hF : Continuous (fun x : H ↦ ‖x - c‖ ^ 2) := by fun_prop
    calc
      _ = ∫ x, ‖x - c‖ ^ 2 ∂P.map Prod.snd :=
        (integral_map measurable_snd.aemeasurable hF.aestronglyMeasurable).symm
      _ ≤ S := by rw [show P.map Prod.snd = ν from γ.snd]; exact hνS
  have hVB : (∫ p, V p ^ 2 ∂P) ≤ 4 * S := by
    have hx := (hX.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul 2
    have hy := (hY.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul 2
    have hVint : Integrable (fun p ↦ V p ^ 2) P := hV.integrable_sq
    have hbound := integral_mono hVint (hx.add hy) (fun p ↦ by
      change (‖X p‖ + ‖Y p‖) ^ 2 ≤ 2 * ‖X p‖ ^ 2 + 2 * ‖Y p‖ ^ 2
      nlinarith only [sq_nonneg (‖X p‖ - ‖Y p‖)])
    have hbound' : (∫ p, V p ^ 2 ∂P) ≤
        ∫ p, 2 * ‖X p‖ ^ 2 + 2 * ‖Y p‖ ^ 2 ∂P := hbound
    rw [integral_add hx hy, integral_const_mul, integral_const_mul] at hbound'
    linarith only [hbound', hXV, hYV]
  have hSqrtV : Real.sqrt (∫ p, V p ^ 2 ∂P) ≤ 2 * Real.sqrt S := by
    calc
      _ ≤ Real.sqrt (4 * S) := Real.sqrt_le_sqrt hVB
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hHolder := integral_mul_le_sqrt_sq P V (fun p ↦ ‖G p‖) hV hG.norm
    (fun p ↦ add_nonneg (norm_nonneg (X p)) (norm_nonneg (Y p))) (fun _ ↦ norm_nonneg _)
  rw [integral_sub hi₁ hi₂, hQmap₁, hQmap₂] at hdiff
  calc
    _ ≤ (L : ℝ) * ∫ p, V p * ‖G p‖ ∂P := hdiff
    _ ≤ (L : ℝ) * (Real.sqrt (∫ p, V p ^ 2 ∂P) * Real.sqrt (∫ p, ‖G p‖ ^ 2 ∂P)) :=
      mul_le_mul_of_nonneg_left hHolder L.coe_nonneg
    _ ≤ (L : ℝ) * (2 * Real.sqrt S * Real.sqrt (∫ p, ‖G p‖ ^ 2 ∂P)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hSqrtV (Real.sqrt_nonneg _)) L.coe_nonneg
    _ = _ := by
      rw [← lpNorm_two_eq_sqrt_sq P G hG]
      change (L : ℝ) * (2 * Real.sqrt S * lpNorm G 2 P) =
        2 * (L : ℝ) * Real.sqrt S * lpNorm G 2 P
      ring

/-- A uniform bound on the two centered second moments yields an explicit
linear lower bound on the stationary Wasserstein bias. -/
theorem convex_ula_invariant_wasserstein2_lower (U : H → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : H) (hcrit : gradient U c = 0) (h : ℝ) (hh : 0 < h)
    (ν : Measure H) [IsProbabilityMeasure ν] (hinvariant : ulaLawStep U h ν = ν)
    (hMom : MemLp (fun x : H ↦ x - c) 2 ν) (S : ℝ) (hS : 0 < S)
    (hνS : (∫ x, ‖x - c‖ ^ 2 ∂ν) ≤ S)
    (hπS : (∫ x, ‖x - c‖ ^ 2 ∂gibbsMeasure U) ≤ S) :
    ENNReal.ofReal ((Module.finrank ℝ H : ℝ) ^ 2 / (4 * (L : ℝ) * S * Real.sqrt S) * h) ≤
      wasserstein2 ν (gibbsMeasure U) := by
  let π := gibbsMeasure U
  have : IsProbabilityMeasure π :=
    isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hπ : MemLp (fun x : H ↦ x - c) 2 π := by
    apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
    exact convex_gibbs_integrable_norm_pow U hU.continuous hconv hZ c 2
  let d : ℝ := Module.finrank ℝ H
  let G := ∫ x, ‖gradient U x‖ ^ 2 ∂ν
  have hG : 0 ≤ G := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hD : 0 ≤ d := by dsimp [d]; positivity
  have hIν := convex_ula_invariant_radial_score U L hLip c hcrit h hh ν hinvariant hMom
  have hIπ := convex_gibbs_integral_radial_score U L hconv hU hLip hZ c hcrit
  have hscore := integral_radial_score_le_sqrt_moments U L hLip c hcrit ν hMom
  rw [hIν] at hscore
  have hgd : d ≤ Real.sqrt G * Real.sqrt S := by
    have h' : d ≤ d + h / 2 * G := le_add_of_nonneg_right (by positivity)
    exact (h'.trans hscore).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hνS) (Real.sqrt_nonneg G))
  have hGsquare : d ^ 2 ≤ G * S := by
    have h' := pow_le_pow_left₀ hD hgd 2
    rwa [mul_pow, Real.sq_sqrt hG, Real.sq_sqrt hS.le] at h'
  have hGbound : d ^ 2 / S ≤ G := (div_le_iff₀ hS).mpr hGsquare
  apply le_iInf
  intro γ
  have hGap := radial_score_integral_gap_transport U L hLip c hcrit ν π hMom hπ
    S hνS hπS γ
  rw [hIν, hIπ] at hGap
  have hV : MemLp (fun p : H × H ↦ p.1 - p.2) 2 γ.joint := by
    have hleft := hMom.comp_measurePreserving (f := Prod.fst) ⟨measurable_fst, γ.fst⟩
    have hright := hπ.comp_measurePreserving (f := Prod.snd) ⟨measurable_snd, γ.snd⟩
    refine (hleft.sub hright).ae_eq (Eventually.of_forall fun p ↦ ?_)
    change p.1 - c - (p.2 - c) = p.1 - p.2
    abel
  change _ ≤ eLpNorm (fun p : H × H ↦ p.1 - p.2) 2 γ.joint
  rw [← ofReal_lpNorm hV]
  apply ENNReal.ofReal_le_ofReal
  have hcoef : 0 < 2 * (L : ℝ) * Real.sqrt S := by positivity
  apply (mul_le_mul_iff_right₀ hcoef).mp
  have hLower := mul_le_mul_of_nonneg_left hGbound (show 0 ≤ h / 2 by positivity)
  have hUpper : h / 2 * G ≤ 2 * (L : ℝ) * Real.sqrt S *
      lpNorm (fun p : H × H ↦ p.1 - p.2) 2 γ.joint := by
    change d + h / 2 * G - d ≤
      2 * (L : ℝ) * Real.sqrt S * lpNorm (fun p : H × H ↦ p.1 - p.2) 2 γ.joint at hGap
    linarith only [hGap]
  change (2 * (L : ℝ) * Real.sqrt S) * (d ^ 2 / (4 * (L : ℝ) * S * Real.sqrt S) * h) ≤ _
  have hEq : (2 * (L : ℝ) * Real.sqrt S) * (d ^ 2 / (4 * (L : ℝ) * S * Real.sqrt S) * h) =
      h / 2 * (d ^ 2 / S) := by
    field_simp [hL.ne', hS.ne', (Real.sqrt_pos.2 hS).ne']
    ring
  rw [hEq]
  exact hLower.trans hUpper

/-- Real-valued form of the invariant-bias lower bound. Finite second
moments ensure that the extended Wasserstein distance is finite. -/
theorem convex_ula_invariant_wasserstein2Real_lower (U : H → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : H) (hcrit : gradient U c = 0) (h : ℝ) (hh : 0 < h)
    (ν : Measure H) [IsProbabilityMeasure ν] (hinvariant : ulaLawStep U h ν = ν)
    (hMom : MemLp (fun x : H ↦ x - c) 2 ν) (S : ℝ) (hS : 0 < S)
    (hνS : (∫ x, ‖x - c‖ ^ 2 ∂ν) ≤ S)
    (hπS : (∫ x, ‖x - c‖ ^ 2 ∂gibbsMeasure U) ≤ S) :
    (Module.finrank ℝ H : ℝ) ^ 2 / (4 * (L : ℝ) * S * Real.sqrt S) * h ≤
      wasserstein2Real ν (gibbsMeasure U) := by
  have := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hν : MemLp (id : H → H) 2 ν := by
    refine (hMom.add (memLp_const c)).ae_eq (Eventually.of_forall fun x ↦ ?_)
    change x - c + c = x
    abel
  have hπ := convex_gibbs_memLp_id U hU.continuous hconv hZ 2 (by norm_num)
  have hf := wasserstein2_ne_top_of_memLp ν (gibbsMeasure U) hν hπ
  have hbound := ENNReal.toReal_mono hf
    (convex_ula_invariant_wasserstein2_lower U L hL hconv hU hLip hZ c hcrit h hh
      ν hinvariant hMom S hS hνS hπS)
  rwa [ENNReal.toReal_ofReal (by positivity)] at hbound

omit [CompleteSpace H] in
/-- An exponential radial moment bounds the centered second moment of a law. -/
theorem centered_sq_moment_le_of_radial_lyapunov (ν : Measure H)
    (c : H) (a M : ℝ) (ha : 0 < a) (hM : 0 ≤ M)
    (hm : (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - c)) ∂ν) ≤ ENNReal.ofReal M) :
    MemLp (fun x : H ↦ x - c) 2 ν ∧ (∫ x, ‖x - c‖ ^ 2 ∂ν) ≤ (2 / a ^ 2) * M := by
  let V (x : H) := harrisLyapunov a (x - c)
  have hV : Continuous V := by unfold V harrisLyapunov harrisRadius; fun_prop
  have hV₀ (x : H) : 0 ≤ V x := Real.exp_nonneg _
  have hVi : Integrable V ν := ⟨hV.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hV₀)).mpr
      (hm.trans_lt ENNReal.ofReal_lt_top)⟩
  have hVb : (∫ x, V x ∂ν) ≤ M := by
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [← ofReal_integral_eq_lintegral_ofReal hVi (Eventually.of_forall hV₀),
      ENNReal.toReal_ofReal (integral_nonneg hV₀), ENNReal.toReal_ofReal hM] at hr
    exact hr
  have hq (x : H) : ‖x - c‖ ^ 2 ≤ (2 / a ^ 2) * V x := by
    have h := Real.pow_div_factorial_le_exp (a * harrisRadius (x - c)) (by
      exact mul_nonneg ha.le (zero_le_one.trans (one_le_harrisRadius _))) 2
    have hrad := (norm_le_harrisRadius (x - c))
    have hs := pow_le_pow_left₀ (norm_nonneg _) hrad 2
    change _ ≤ 2 / a ^ 2 * Real.exp (a * harrisRadius (x - c))
    have ha₂ : 0 < a ^ 2 := by positivity
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ ha₂).mpr
    norm_num [Nat.factorial] at h
    rw [mul_pow] at h
    nlinarith only [h, mul_le_mul_of_nonneg_left hs ha₂.le]
  have hqi : Integrable (fun x : H ↦ ‖x - c‖ ^ 2) ν :=
    (hVi.const_mul (2 / a ^ 2)).mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x - c‖)]
      exact hq x)
  refine ⟨(memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hqi, ?_⟩
  have hmon := integral_mono hqi (hVi.const_mul (2 / a ^ 2)) hq
  rw [integral_const_mul] at hmon
  exact hmon.trans (mul_le_mul_of_nonneg_left hVb (by positivity))


/-- The Gibbs assumptions yield a strictly positive stationary bias constant
that is uniform over sufficiently small steps in positive dimension. -/
theorem convex_gibbs_ula_invariant_wasserstein2Real_lower [Nontrivial H]
    (U : H → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) :
    ∃ cBias hmax : ℝ, 0 < cBias ∧ 0 < hmax ∧
      ∀ h : ℝ, 0 < h → h ≤ hmax → ∀ ν : ProbabilityMeasure H,
        ulaLawStep U h (ν : Measure H) = (ν : Measure H) →
        cBias * h ≤ wasserstein2Real (ν : Measure H) (gibbsMeasure U) := by
  obtain ⟨c, a, _, _, M, hmax, hcrit, ha, _, _, _, hM, hmax₀, _, _, hπR, hR⟩ :=
    convex_gibbs_ula_block_moment_setup U L hL hconv hU hLip hZ
  let S := 1 + (2 / (2 * a) ^ 2) * M
  have hS : 0 < S := by dsimp [S]; positivity
  have hRleS : (2 / (2 * a) ^ 2) * M ≤ S := by dsimp [S]; linarith
  have hdim : 0 < (Module.finrank ℝ H : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := H))
  let cBias := (Module.finrank ℝ H : ℝ) ^ 2 / (4 * (L : ℝ) * S * Real.sqrt S)
  refine ⟨cBias, hmax, by dsimp [cBias]; positivity, hmax₀, ?_⟩
  intro h hh hle ν hInv
  have hνR := (hR h hh hle).2.2 ν hInv
  simp_rw [harrisLyapunov_sq] at hνR hπR
  obtain ⟨hνMom, hνS⟩ := centered_sq_moment_le_of_radial_lyapunov (ν : Measure H)
    c (2 * a) M (by positivity) hM hνR
  obtain ⟨_, hπS⟩ := centered_sq_moment_le_of_radial_lyapunov (gibbsMeasure U)
    c (2 * a) M (by positivity) hM hπR
  exact convex_ula_invariant_wasserstein2Real_lower U L hL hconv hU hLip hZ c hcrit h hh
    (ν : Measure H) hInv hνMom S hS (hνS.trans hRleS) (hπS.trans hRleS)

end ULA.Convex
