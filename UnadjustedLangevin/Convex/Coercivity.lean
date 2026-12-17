import UnadjustedLangevin.Gibbs
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

set_option linter.style.header false

/-!
# Coercivity of a normalizable convex Gibbs density

A sublevel set containing a ball cannot have finite volume and be unbounded:
halfway points along an unbounded sequence give disjoint balls of equal volume.
Convexity then gives a linear lower bound along rays from the origin.
-/

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace ULA.Convex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

private theorem gibbsPartition_ne_zero_of_continuous (U : H → ℝ) (hU : Continuous U) :
    gibbsPartition U ≠ 0 := by
  apply ne_of_gt
  rw [gibbsPartition, lintegral_pos_iff_support
    (by exact (Real.continuous_exp.comp hU.neg).measurable.ennreal_ofReal)]
  have hSupport : Function.support (gibbsWeight U) = univ := by
    ext x
    simp [gibbsWeight, Function.mem_support, (Real.exp_pos _).not_ge]
  rw [hSupport]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

/-- The Gibbs density with finite partition function defines a probability law. -/
theorem isProbabilityMeasure_gibbs_of_finite_partition (U : H → ℝ) (hU : Continuous U)
    (hZ : gibbsPartition U ≠ ⊤) : IsProbabilityMeasure (gibbsMeasure U) := by
  constructor
  rw [gibbsMeasure, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ]
  exact ENNReal.inv_mul_cancel (gibbsPartition_ne_zero_of_continuous U hU) hZ

private theorem convex_finite_volume_isBounded {s : Set H} (hConvex : Convex ℝ s)
    (hFinite : volume s ≠ ⊤) {r : ℝ} (hr : 0 < r) (hBall : ball (0 : H) r ⊆ s) :
    Bornology.IsBounded s := by
  by_contra hUnbounded
  have hFar (c : ℝ) : ∃ x ∈ s, c < ‖x‖ := by
    by_contra h
    push Not at h
    exact hUnbounded (isBounded_iff_forall_norm_le.mpr ⟨c, h⟩)
  choose chooseFar hChooseMem hChooseNorm using hFar
  let points : ℕ → H := Nat.rec 0 (fun _ previous ↦ chooseFar (‖previous‖ + 2 * r))
  let center (i : ℕ) : H := (1 / 2 : ℝ) • points i
  have hPoints (i : ℕ) : points i ∈ s := by
    cases i with
    | zero => exact hBall (mem_ball_self hr)
    | succ i => exact hChooseMem _
  have hIncrease (i : ℕ) : ‖points i‖ + 2 * r < ‖points (i + 1)‖ := hChooseNorm _
  have hMono : Monotone (fun i ↦ ‖points i‖) := by
    apply (strictMono_nat_of_lt_succ (fun i ↦ ?_)).monotone
    linarith [hIncrease i]
  have hCenteredBall (i : ℕ) : ball (center i) (r / 2) ⊆ s := by
    intro y hy
    let z := (2 : ℝ) • (y - center i)
    have hZ : z ∈ ball (0 : H) r := by
      rw [mem_ball, dist_zero_right, show z = (2 : ℝ) • (y - center i) from rfl,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [mem_ball, dist_eq_norm] at hy
      linarith
    have hCombination := hConvex (hPoints i) (hBall hZ)
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    change center i + (1 / 2 : ℝ) • z ∈ s at hCombination
    have heq : (1 / 2 : ℝ) • z = y - center i := by
      dsimp [z]
      rw [smul_smul]
      norm_num
    have hSum : center i + (1 / 2 : ℝ) • z = y := by
      rw [heq]
      abel
    exact hSum ▸ hCombination
  have hSeparated (i j : ℕ) (hij : i < j) :
      r / 2 + r / 2 ≤ dist (center i) (center j) := by
    have hGap : ‖points i‖ + 2 * r < ‖points j‖ :=
      (hIncrease i).trans_le (hMono (Nat.succ_le_of_lt hij))
    have hReverse := norm_sub_norm_le (center j) (center i)
    rw [← dist_eq_norm, dist_comm (center j) (center i)] at hReverse
    simp only [center, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
      at hReverse
    linarith
  let balls (i : ℕ) := ball (center i) (r / 2)
  have hDisjoint : Pairwise (fun i j ↦ Disjoint (balls i) (balls j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact ball_disjoint_ball (hSeparated i j hij)
    · exact (ball_disjoint_ball (hSeparated j i hji)).symm
  have hVolume : volume (⋃ i, balls i) = ⊤ := by
    rw [measure_iUnion hDisjoint (fun _ ↦ measurableSet_ball)]
    simp only [balls, Measure.addHaar_ball_center]
    exact ENNReal.tsum_const_eq_top_of_ne_zero
      ((measure_ball_pos volume (0 : H) (by positivity : 0 < r / 2)).ne')
  have hSub : (⋃ i, balls i) ⊆ s := iUnion_subset hCenteredBall
  exact hFinite (top_unique (hVolume ▸ measure_mono hSub))

private theorem gibbs_sublevel_volume_ne_top (U : H → ℝ) (hU : Continuous U)
    (hZ : gibbsPartition U ≠ ⊤) (c : ℝ) : volume {x | U x ≤ c} ≠ ⊤ := by
  let s := {x | U x ≤ c}
  have hSet : MeasurableSet s := (isClosed_le hU continuous_const).measurableSet
  have hMass : ENNReal.ofReal (Real.exp (-c)) * volume s ≤ gibbsPartition U := by
    calc
      _ = ∫⁻ _x in s, ENNReal.ofReal (Real.exp (-c)) ∂volume := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x in s, gibbsWeight U x ∂volume := by
        apply setLIntegral_mono' hSet
        intro x hx
        change U x ≤ c at hx
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hx))
      _ ≤ _ := setLIntegral_le_lintegral _ _
  intro hTop
  have hNonzero : ENNReal.ofReal (Real.exp (-c)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  change volume s = ⊤ at hTop
  rw [hTop, ENNReal.mul_top hNonzero] at hMass
  exact hZ (top_unique hMass)

/-- A finite Gibbs partition makes every sublevel above the origin value compact. -/
theorem convex_gibbs_isCompact_sublevel (U : H → ℝ) (hU : Continuous U)
    (hConvex : ConvexOn ℝ univ U) (hZ : gibbsPartition U ≠ ⊤) {c : ℝ} (hc : U 0 < c) :
    IsCompact {x | U x ≤ c} := by
  apply isCompact_iff_isClosed_bounded.mpr
  refine ⟨isClosed_le hU continuous_const, ?_⟩
  have hOpen : IsOpen {x | U x < c} := isOpen_lt hU continuous_const
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hOpen 0 hc
  apply convex_finite_volume_isBounded (s := {x | U x ≤ c})
    (by simpa using hConvex.convex_le c) (gibbs_sublevel_volume_ne_top U hU hZ c) hr
  exact hBall.trans (fun x hx ↦ show U x ≤ c from le_of_lt hx)

/-- A normalizable continuous convex potential has a global minimizer. -/
theorem convex_gibbs_exists_minimizer (U : H → ℝ) (hU : Continuous U)
    (hConvex : ConvexOn ℝ univ U) (hZ : gibbsPartition U ≠ ⊤) :
    ∃ xMin, ∀ x, U xMin ≤ U x := by
  let s := {x | U x ≤ U 0 + 1}
  have h0 : (0 : H) ∈ s := by change U 0 ≤ U 0 + 1; linarith
  obtain ⟨xMin, hMin, hLeast⟩ :=
    (convex_gibbs_isCompact_sublevel U hU hConvex hZ (c := U 0 + 1) (by linarith)).exists_isMinOn
      ⟨0, h0⟩ hU.continuousOn
  refine ⟨xMin, fun x ↦ ?_⟩
  by_cases hx : x ∈ s
  · exact hLeast hx
  · exact (show U xMin ≤ U 0 + 1 from hMin).trans (le_of_not_ge hx)

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private theorem convex_gibbs_linear_lower_bound_outside (U : H → ℝ)
    (hConvex : ConvexOn ℝ univ U) {r : ℝ} (hr : 0 < r)
    (hSublevel : {x | U x ≤ U 0 + 1} ⊆ ball (0 : H) r)
    (x : H) (hx : r ≤ ‖x‖) : (1 / r) * ‖x‖ ≤ U x - U 0 := by
  have hNorm : 0 < ‖x‖ := hr.trans_le hx
  let t := r / ‖x‖
  have ht : 0 < t := div_pos hr hNorm
  have ht1 : t ≤ 1 := (div_le_one hNorm).mpr hx
  have hOutside : ¬ t • x ∈ ball (0 : H) r := by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
    change ¬ (r / ‖x‖) * ‖x‖ < r
    rw [div_mul_cancel₀ r hNorm.ne']
    exact lt_irrefl r
  have hAbove : U 0 + 1 < U (t • x) :=
    lt_of_not_ge (fun h ↦ hOutside (hSublevel h))
  have hChord := hConvex.2 (mem_univ (0 : H)) (mem_univ x)
    (sub_nonneg.mpr ht1) ht.le (sub_add_cancel 1 t)
  rw [smul_zero, zero_add, smul_eq_mul, smul_eq_mul] at hChord
  have hOne : 1 ≤ t * (U x - U 0) := by linarith
  calc
    (1 / r) * ‖x‖ = 1 / t := by dsimp [t]; field_simp
    _ ≤ U x - U 0 := (div_le_iff₀ ht).mpr (by rwa [mul_comm])

/-- Normalizability implies a positive linear coercivity rate, without a
lower Hessian bound or any additional tail hypothesis. -/
theorem convex_gibbs_linear_coercivity (U : H → ℝ) (hU : Continuous U)
    (hConvex : ConvexOn ℝ univ U) (hZ : gibbsPartition U ≠ ⊤) :
    ∃ ρ > 0, ∃ b ≥ 0, ∀ x, ρ * ‖x‖ - b ≤ U x - U 0 := by
  let s := {x | U x ≤ U 0 + 1}
  have hCompact : IsCompact s := convex_gibbs_isCompact_sublevel U hU hConvex hZ (by linarith)
  obtain ⟨r, hrSub⟩ := (isBounded_iff_subset_ball (0 : H)).mp hCompact.isBounded
  have hr : 0 < r := by
    have h0 : (0 : H) ∈ s := by change U 0 ≤ U 0 + 1; linarith
    simpa using hrSub h0
  obtain ⟨xMin, hMin⟩ := convex_gibbs_exists_minimizer U hU hConvex hZ
  refine ⟨1 / r, one_div_pos.mpr hr, 1 + U 0 - U xMin, by linarith [hMin 0], fun x ↦ ?_⟩
  by_cases hx : r ≤ ‖x‖
  · have hOutside := convex_gibbs_linear_lower_bound_outside U hConvex hr hrSub x hx
    linarith [hMin 0]
  · have hScale : (1 / r) * ‖x‖ ≤ 1 := by
      rw [one_div_mul_eq_div]
      exact (div_le_one hr).mpr (le_of_not_ge hx)
    linarith [hMin x]

/-- The global linear bound can be centered at a minimizer, as required for
the radial Lyapunov function. -/
theorem convex_gibbs_exists_minimizer_coercivity (U : H → ℝ) (hU : Continuous U)
    (hConvex : ConvexOn ℝ univ U) (hZ : gibbsPartition U ≠ ⊤) :
    ∃ xMin, (∀ x, U xMin ≤ U x) ∧
      ∃ ρ > 0, ∃ b ≥ 0, ∀ x, ρ * ‖x - xMin‖ - b ≤ U x - U xMin := by
  obtain ⟨xMin, hMin⟩ := convex_gibbs_exists_minimizer U hU hConvex hZ
  obtain ⟨ρ, hρ, b, hb, hBound⟩ := convex_gibbs_linear_coercivity U hU hConvex hZ
  refine ⟨xMin, hMin, ρ, hρ, b + ρ * ‖xMin‖, by positivity, fun x ↦ ?_⟩
  have hTriangle := mul_le_mul_of_nonneg_left (norm_sub_le x xMin) hρ.le
  linarith [hBound x, hMin 0]

/-- The supporting plane bound turns potential coercivity into an inward
radial gradient estimate at the same minimizer. -/
theorem convex_gibbs_exists_minimizer_radial_drift (U : H → ℝ) (hU : Differentiable ℝ U)
    (hConvex : ConvexOn ℝ univ U) (hZ : gibbsPartition U ≠ ⊤) :
    ∃ xMin, (∀ x, U xMin ≤ U x) ∧ gradient U xMin = 0 ∧
      ∃ ρ > 0, ∃ b ≥ 0, ∀ x,
        ρ * ‖x - xMin‖ - b ≤ inner ℝ (gradient U x) (x - xMin) := by
  obtain ⟨xMin, hMin, ρ, hρ, b, hb, hCoerce⟩ :=
    convex_gibbs_exists_minimizer_coercivity U hU.continuous hConvex hZ
  have hLocal : IsLocalMin U xMin :=
    (show IsMinOn U univ xMin from fun x _ ↦ hMin x).isLocalMin Filter.univ_mem
  have hCritical : gradient U xMin = 0 := by
    rw [gradient, hLocal.fderiv_eq_zero, map_zero]
  refine ⟨xMin, hMin, hCritical, ρ, hρ, b, hb, fun x ↦ (hCoerce x).trans ?_⟩
  have hPlane := convex_first_order hConvex hU x xMin
  rw [← inner_gradient_left, show xMin - x = -(x - xMin) by abel, inner_neg_right] at hPlane
  linarith

/-- Normalizability also gives an exponential moment of the regularized
radius. Convexity bounds the weighted density by a scaled copy of the
integrable Gibbs density. -/
theorem convex_gibbs_radial_exponential_integrable (U : H → ℝ) (hU : Continuous U)
    (hConvex : ConvexOn ℝ univ U) (hZ : gibbsPartition U ≠ ⊤) :
    ∃ a > 0, ∀ center : H,
      Integrable (fun x ↦ Real.exp (a * Real.sqrt (1 + ‖x - center‖ ^ 2))) (gibbsMeasure U) := by
  obtain ⟨ρ, hρ, b, _, hBound⟩ := convex_gibbs_linear_coercivity U hU hConvex hZ
  let a := ρ / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hDensity : Integrable (fun x ↦ Real.exp (-U x)) volume :=
    ⟨(Real.continuous_exp.comp hU.neg).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mpr hZ.lt_top⟩
  have hHalf : Integrable (fun x ↦ Real.exp (-U ((1 / 2 : ℝ) • x))) volume :=
    hDensity.comp_smul (by norm_num)
  refine ⟨a, ha, fun center ↦ ?_⟩
  have hWeighted : Integrable (fun x ↦
      Real.exp (-U x) * Real.exp (a * Real.sqrt (1 + ‖x - center‖ ^ 2))) volume := by
    refine (hHalf.const_mul (Real.exp (b / 2 + a * (1 + ‖center‖)))).mono'
      (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hSqrt : Real.sqrt (1 + ‖x - center‖ ^ 2) ≤ 1 + ‖x - center‖ := by
      apply Real.sqrt_le_left (by positivity) |>.mpr
      nlinarith [norm_nonneg (x - center)]
    have hRadius := hSqrt.trans (add_le_add_right (norm_sub_le x center) 1)
    have hScaled := mul_le_mul_of_nonneg_left hRadius ha.le
    have hChord := hConvex.2 (mem_univ (0 : H)) (mem_univ x)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rw [smul_zero, zero_add, smul_eq_mul, smul_eq_mul] at hChord
    dsimp [a] at hScaled ⊢
    linarith [hBound x]
  have hUnnormalized : Integrable (fun x ↦ Real.exp (a * Real.sqrt (1 + ‖x - center‖ ^ 2)))
      (volume.withDensity (gibbsWeight U)) := by
    apply (integrable_withDensity_iff_integrable_smul' (μ := (volume : Measure H))
      (f := gibbsWeight U) (Real.continuous_exp.comp hU.neg).measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr
    simpa only [gibbsWeight, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] using hWeighted
  rw [gibbsMeasure]
  apply hUnnormalized.smul_measure
  exact ENNReal.inv_ne_top.mpr (gibbsPartition_ne_zero_of_continuous U hU)

/-- All integer-order Gibbs moments follow from the exponential radius bound. -/
theorem convex_gibbs_integrable_norm_pow (U : H → ℝ) (hU : Continuous U)
    (hConvex : ConvexOn ℝ univ U) (hZ : gibbsPartition U ≠ ⊤) (center : H) (n : ℕ) :
    Integrable (fun x ↦ ‖x - center‖ ^ n) (gibbsMeasure U) := by
  obtain ⟨a, ha, hExp⟩ := convex_gibbs_radial_exponential_integrable U hU hConvex hZ
  refine ((hExp center).const_mul ((n.factorial : ℝ) / a ^ n)).mono'
    (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hRadius : ‖x - center‖ ≤ Real.sqrt (1 + ‖x - center‖ ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  have hFactorial : 0 < (n.factorial : ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ (pow_pos ha n)).mp
  calc
    _ = (a * ‖x - center‖) ^ n := by rw [mul_pow, mul_comm]
    _ ≤ Real.exp (a * ‖x - center‖) * n.factorial :=
      (div_le_iff₀ hFactorial).mp
        (Real.pow_div_factorial_le_exp (a * ‖x - center‖) (by positivity) n)
    _ ≤ Real.exp (a * Real.sqrt (1 + ‖x - center‖ ^ 2)) * n.factorial := by
      gcongr
    _ = _ := by field_simp [ha.ne']

/-- The actual Gibbs random vector is in every positive integer `Lp`,
including the second and third moments used by the MALA coupling. -/
theorem convex_gibbs_memLp_id (U : H → ℝ) (hU : Continuous U)
    (hConvex : ConvexOn ℝ univ U) (hZ : gibbsPartition U ≠ ⊤) (n : ℕ) (hn : n ≠ 0) :
    MemLp (fun x : H ↦ x) (n : ℝ≥0∞) (gibbsMeasure U) := by
  apply (integrable_norm_rpow_iff (p := (n : ℝ≥0∞)) (by fun_prop)
    (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)).mp
  simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, sub_zero] using
    convex_gibbs_integrable_norm_pow U hU hConvex hZ 0 n

end ULA.Convex
