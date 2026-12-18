import UnadjustedLangevin.StrongConvex.Contraction
import UnadjustedLangevin.StrictConvex.Bounds

set_option linter.style.header false

/-! # The invariant law, its first-order bias and convergence from any point

One synchronous step controls the second moment and the transport distance.
A block of at least one time unit contracts the initial error by exp(−m).
The stationary quadrature estimate controls the displacement of the Gibbs law
over that block.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set ULA.Convex
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.StrongConvex

/-- Time at most two suffices for a block of at least one time unit. -/
def maxStep (L : ℝ≥0) := min 1 (1 / (L : ℝ))

/-- Upper bias coefficient obtained by summing the geometric block errors. -/
def biasUpper (m : ℝ) (L : ℝ≥0) :=
  convexUlaUnweightedBlockConstant 1 L / (1 - Real.exp (-m))

/-- A common coefficient on the dimension and the starting distance. -/
def startFactor (m : ℝ) := 1 + Real.sqrt (2 / m)

variable {d : ℕ} [NeZero d] {U : EuclideanSpace ℝ (Fin d) → ℝ}
  {c : EuclideanSpace ℝ (Fin d)} {m h : ℝ} {L : ℝ≥0}
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem A1.constants (p : A1 U m L) :
    0 < maxStep L ∧ 0 < biasUpper m L ∧ 0 < startFactor m := by
  have hL := p.pos
  have hm := p.curvature
  have hgap := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hm))
  exact ⟨by unfold maxStep; positivity,
    by unfold biasUpper convexUlaUnweightedBlockConstant convexUlaGradientGridCap; positivity,
    by unfold startFactor; positivity⟩

omit [NeZero d] in
/-- The quadratic drift retains the factor 1−mh and adds the Gaussian variance. -/
theorem A1.drift (p : A1 U m L) (hc : IsMinOn U univ c)
    (hh : 0 < h) (hL : h * (L : ℝ) ≤ 1) (x : E) :
    (∫⁻ z, ENNReal.ofReal (1 + ‖malaProposal U h x z - c‖ ^ 2) ∂stdGaussian E) ≤
      ENNReal.ofReal ((1 - m * h) * (1 + ‖x - c‖ ^ 2) + (m * h + 2 * h * d)) := by
  have hg : gradient U c = 0 := by
    rw [gradient, (hc.isLocalMin Filter.univ_mem).fderiv_eq_zero, map_zero]
  let V (y : E) := 1 + ‖y - c‖ ^ 2
  let ν := ulaLawStep U h (Measure.dirac x)
  have : IsProbabilityMeasure ν :=
    ulaLawStep_iterate_isProbability U L p.smooth h (Measure.dirac x) 1
  have hX : MemLp (fun y : E ↦ y) 2 (Measure.dirac x) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr (integrable_dirac (by simp))
  have hν : MemLp (fun y : E ↦ y - c) 2 ν :=
    (ulaLawStep_memLp_two U L p.smooth h _ hX).sub (memLp_const c)
  have hI : Integrable V ν := (integrable_const _).add hν.norm.integrable_sq
  have hνeq : ν = (stdGaussian E).map (malaProposal U h x) := by
    rw [show ν = ulaLawStep U h (Measure.dirac x) by rfl, ulaLawStep, Measure.dirac_prod,
      Measure.map_map (malaProposal_measurable U h L p.smooth) (by fun_prop)]
    rfl
  have hv : ENNReal.ofReal (∫ y, V y ∂ν) =
      ∫⁻ z, ENNReal.ofReal (V (malaProposal U h x z)) ∂stdGaussian E := by
    rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun y ↦ by unfold V; positivity),
      hνeq, lintegral_map (by unfold V; fun_prop) (by unfold malaProposal; fun_prop)]
  change (∫⁻ z, ENNReal.ofReal (V (malaProposal U h x z)) ∂stdGaussian E) ≤ _
  rw [← hv]
  apply ENNReal.ofReal_le_ofReal
  have hstep := (convex_ula_radial_moment_step U L p.smooth c hg h hh
    (Measure.dirac x) (hX.sub (memLp_const c))).2
  rw [finrank_euclideanSpace_fin, integral_dirac, integral_dirac, integral_dirac] at hstep
  have hco := convex_gradient_cocoercive U L p.convex_data.1 p.diff p.smooth x c
  have hsc := strong_gradient_monotone p.diff p.strong x c
  rw [hg, sub_zero] at hco hsc
  have hi := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hco) p.pos
  unfold V
  rw [integral_add (integrable_const _) hν.norm.integrable_sq, integral_const,
    probReal_univ, one_smul]
  unfold ν
  rw [hstep]
  linarith only [mul_le_mul_of_nonneg_left hsc hh.le,
    mul_le_mul_of_nonneg_left hco (sq_nonneg h),
    mul_le_mul_of_nonneg_right hL (mul_nonneg hh.le hi)]

/-- Every invariant law has finite second moment, even before uniqueness is known. -/
theorem A1.moment (p : A1 U m L) (hc : IsMinOn U univ c)
    (hh : 0 < h) (hL : h * (L : ℝ) ≤ 1) (ν : Measure E) [IsProbabilityMeasure ν]
    (hi : ulaLawStep U h ν = ν) :
    MemLp (fun y : E ↦ y) 2 ν ∧
      (∫ y, ‖y - c‖ ^ 2 ∂ν) ≤ 2 / m * d := by
  have hm := p.curvature
  have hmL := strongConvex_le_lipschitz p.diff p.strong p.smooth
  have hA : 0 ≤ 1 - m * h := by linarith only [hL, mul_le_mul_of_nonneg_left hmL hh.le]
  let V (y : E) := 1 + ‖y - c‖ ^ 2
  have hv := ula_invariant_radial_moment_le U L p.smooth h V
    (by unfold V; fun_prop) (fun y ↦ by unfold V; positivity) (1 - m * h)
    (m * h + 2 * h * d) hA (sub_lt_self _ (mul_pos hm hh)) (by positivity)
    (p.drift hc hh hL) ν hi
  have hV : Integrable V ν :=
    ⟨by unfold V; fun_prop, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun y ↦ show 0 ≤ V y by unfold V; positivity)).mpr
      (hv.trans_lt ENNReal.ofReal_lt_top)⟩
  have hi' : Integrable (fun y ↦ ‖y - c‖ ^ 2) ν := by
    simpa [V, Pi.sub_def] using hV.sub (integrable_const (1 : ℝ))
  have hc' : MemLp (fun y ↦ y - c) 2 ν :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hi'
  refine ⟨by simpa [Pi.add_def] using hc'.add (memLp_const c), ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hV
    (ae_of_all _ fun y ↦ by unfold V; positivity), sub_sub_cancel] at hv
  have hbound := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hv
  unfold V at hbound
  rw [integral_add (integrable_const _) hi', integral_const, probReal_univ, one_smul] at hbound
  field_simp at hbound ⊢
  linarith only [hbound]

/-- Existence and uniqueness throughout the full 1/L step range. -/
theorem A1.invariant (p : A1 U m L) (hc : IsMinOn U univ c)
    (hh : 0 < h) (hL : h * (L : ℝ) ≤ 1) :
    ∃! ν : ProbabilityMeasure E, ulaLawStep U h ν = ν := by
  have hm := p.curvature
  have hmL := strongConvex_le_lipschitz p.diff p.strong p.smooth
  have hA : 0 ≤ 1 - m * h := by linarith only [hL, mul_le_mul_of_nonneg_left hmL hh.le]
  let V (y : E) := 1 + ‖y - c‖ ^ 2
  let μ : ProbabilityMeasure E := ⟨Measure.dirac c, inferInstance⟩
  have hinit : (∫⁻ y, ENNReal.ofReal (V y) ∂(μ : Measure E)) ≤
      ENNReal.ofReal (1 + 2 / m * d) := by
    change (∫⁻ y, ENNReal.ofReal (V y) ∂Measure.dirac c) ≤ _
    rw [lintegral_dirac]
    apply ENNReal.ofReal_le_ofReal
    simpa [V] using (show 0 ≤ 2 / m * d by positivity)
  obtain ⟨ν, hi, _⟩ := ula_exists_invariant_of_radial_drift U L p.smooth h μ
    c V (by unfold V; fun_prop) 1 (1 + 2 / m * d) one_pos (by positivity)
    (fun y ↦ by unfold V; nlinarith only [sq_nonneg (‖y - c‖ - 1)])
    (1 - m * h) (m * h + 2 * h * d) hA (by positivity)
    (by apply le_of_eq; field_simp; ring) (p.drift hc hh hL) hinit
  refine ⟨ν, hi, ?_⟩
  intro ρ hr
  change ulaLawStep U h ρ = ρ at hr
  have hf := wasserstein2_ne_top_of_memLp (ρ : Measure E) (ν : Measure E)
    (p.moment hc hh hL ρ hr).1 (p.moment hc hh hL ν hi).1
  have ht := p.contract hh hL (ρ : Measure E) (ν : Measure E)
  rw [hr, hi] at ht
  have hw := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) ht
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA] at hw
  apply eq_of_wasserstein2_eq_zero
  suffices hw0 : (wasserstein2 (ρ : Measure E) (ν : Measure E)).toReal = 0 from
    ((ENNReal.toReal_eq_zero_iff _).mp hw0).resolve_right hf
  by_contra hn
  linarith only [hw, mul_pos (mul_pos hm hh) (lt_of_le_of_ne' ENNReal.toReal_nonneg hn)]

/-- The finite-time error of a block starting at the target is linear in h.
Geometric contraction absorbs the error still present at the start of the block. -/
theorem A1.bias_upper (p : A1 U m L) (hc : IsMinOn U univ c)
    (hh : 0 < h) (hle : h ≤ maxStep L) (ν : Measure E) [IsProbabilityMeasure ν]
    (hi : ulaLawStep U h ν = ν) :
    wasserstein2 ν (gibbsMeasure U) ≤ ENNReal.ofReal (biasUpper m L * Real.sqrt d * h) := by
  have hL := p.pos
  have hm := p.curvature
  have hs : h * (L : ℝ) ≤ 1 := (le_div_iff₀ hL).mp (hle.trans (min_le_right _ _))
  have h1 := hle.trans (min_le_left _ _)
  have := isProbabilityMeasure_gibbsMeasure U m hm p.diff p.strong
  let k := convexUlaBlockLength h
  obtain ⟨_, ht, ht'⟩ := convex_ula_block_length_bounds hh h1
  have hdef := convex_ula_gibbs_unweighted_block_defect U L p.diff p.convex_data.1 p.smooth
    p.target.2.1 k hh h1 (by linarith only [hs]) ht'
  rw [Fintype.card_fin] at hdef
  have hd : convexUlaUnweightedBlockConstant d L ≤
      convexUlaUnweightedBlockConstant 1 L * Real.sqrt d := by
    unfold convexUlaUnweightedBlockConstant
    have hg := StrictConvex.grid_bound d L
    calc
      _ ≤ (1 + 2 * (L : ℝ)) * (4 * (convexUlaGradientGridCap 1 L * Real.sqrt d) *
          Real.sqrt 2) := by gcongr
      _ = _ := by ring
  have hf := wasserstein2_ne_top_of_memLp ν _ (p.moment hc hh hs ν hi).1
    (memLp_id_gibbsMeasure U m hm p.diff p.strong)
  have hcoup := p.iterate hh hs ν (gibbsMeasure U) k
  rw [Function.iterate_fixed hi] at hcoup
  have hr : Real.exp (-(m * k * h)) ≤ Real.exp (-m) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left ht hm.le])
  have := ulaLawStep_iterate_isProbability U L p.smooth h (gibbsMeasure U) k
  have htri := WassersteinMixing.wasserstein2_triangle ν
    ((ulaLawStep U h)^[k] (gibbsMeasure U)) (gibbsMeasure U)
  have hb := htri.trans (add_le_add (hcoup.trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hr) _)) hdef)
  have hp : 0 ≤ convexUlaUnweightedBlockConstant d L :=
    by unfold convexUlaUnweightedBlockConstant convexUlaGradientGridCap; positivity
  have hf' := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Real.exp (-m))) hf
  have hw := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf', ENNReal.ofReal_ne_top⟩) hb
  rw [ENNReal.toReal_add hf' ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal (by positivity)] at hw
  refine (ENNReal.ofReal_toReal hf).ge.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold biasUpper
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hm)))]
  linarith only [hw, mul_le_mul_of_nonneg_right hd hh.le]

/-- The initial error is at most the starting displacement plus the root
second moment of the numerical equilibrium about the mode. -/
theorem A1.transient (p : A1 U m L) (hc : IsMinOn U univ c)
    (hh : 0 < h) (hL : h * (L : ℝ) ≤ 1) (ν : Measure E) [IsProbabilityMeasure ν]
    (hi : ulaLawStep U h ν = ν) (x : E) (n : ℕ) :
    wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) ν ≤
      ENNReal.ofReal ((‖x - c‖ + Real.sqrt (2 / m) * Real.sqrt d) *
        Real.exp (-(m * n * h))) := by
  obtain ⟨hX, hM⟩ := p.moment hc hh hL ν hi
  have hm := p.curvature
  have hY : MemLp (fun y ↦ c - y) 2 ν := (memLp_const c).sub hX
  have hR : eLpNorm (fun y ↦ c - y) 2 ν ≤
      ENNReal.ofReal (Real.sqrt (2 / m) * Real.sqrt d) := by
    have heq : eLpNorm (fun y ↦ c - y) 2 ν =
        ENNReal.ofReal (Real.sqrt (∫ y, ‖c - y‖ ^ 2 ∂ν)) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div] using
        hY.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    simp_rw [heq, norm_sub_rev c]
    rw [← Real.sqrt_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hM)
  have hstart := wasserstein2_le_random_cost ν (fun _ ↦ x) id measurable_const measurable_id
  rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at hstart
  have heq : (fun y : E ↦ x - id y) = (fun _ ↦ x - c) + (fun y ↦ c - y) := by
    funext y
    simp
  rw [heq] at hstart
  have hbound := hstart.trans ((eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    (add_le_add le_rfl hR))
  rw [eLpNorm_const _ (by norm_num) (NeZero.ne ν), measure_univ, ENNReal.one_rpow, mul_one,
    ← ofReal_norm, ← ENNReal.ofReal_add (by positivity) (by positivity)] at hbound
  have hit := p.iterate hh hL (Measure.dirac x) ν n
  rw [Function.iterate_fixed hi] at hit
  refine hit.trans ((mul_le_mul_right hbound _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]

end ULA.StrongConvex
