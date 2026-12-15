import UnadjustedLangevin.Convex.Coercivity
import UnadjustedLangevin.Convex.Comparison
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

set_option linter.style.header false

/-!
# Averaged directional curvature for convex Gibbs potentials
-/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ULA.Convex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The derivative of a cocoercive gradient satisfies the same quadratic bound in each
direction. This gives the tangent estimate directly at the differentiability points. -/
theorem convex_gradient_fderiv_cocoercive (U : H → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (x v : H) :
    ‖fderiv ℝ (gradient U) x v‖ ^ 2 ≤ (L : ℝ) * ⟪v, fderiv ℝ (gradient U) x v⟫ := by
  by_cases hd : DifferentiableAt ℝ (gradient U) x
  swap
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp
  let g := gradient U
  let A := fderiv ℝ g x
  let D (t : ℝ) := t⁻¹ • (g (x + t • v) - g x)
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hg : HasDerivAt (fun t : ℝ ↦ g (x + t • v)) (A v) 0 := by
    have hbase : HasFDerivAt g A (x + (0 : ℝ) • v) := by
      simpa [g, A] using hd.hasFDerivAt
    exact hbase.comp_hasDerivAt 0 hline
  have ht : Tendsto D (𝓝[≠] 0) (𝓝 (A v)) := by
    simpa [D] using hg.tendsto_slope_zero
  refine le_of_tendsto_of_tendsto (ht.norm.pow 2) (tendsto_const_nhds.mul (tendsto_const_nhds.inner ht)) ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := ({0} : Set ℝ)ᶜ)] with t ht0
  have htne : t ≠ 0 := ht0
  have hc := convex_gradient_cocoercive U L hconv hU hLip (x + t • v) x
  change ‖g (x + t • v) - g x‖ ^ 2 ≤ (L : ℝ) * ⟪g (x + t • v) - g x, x + t • v - x⟫ at hc
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_comm] at hc
  have hc' := mul_le_mul_of_nonneg_left hc (sq_nonneg t⁻¹)
  have hinv : t⁻¹ ^ 2 * t = t⁻¹ := by field_simp
  change ‖D t‖ ^ 2 ≤ (L : ℝ) * ⟪v, D t⟫
  dsimp only [D]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
  calc
    _ ≤ t⁻¹ ^ 2 * ((L : ℝ) * (t * ⟪v, g (x + t • v) - g x⟫)) := hc'
    _ = _ := by
      rw [show t⁻¹ ^ 2 * ((L : ℝ) * (t * ⟪v, g (x + t • v) - g x⟫)) =
        (L : ℝ) * (t⁻¹ ^ 2 * t) * ⟪v, g (x + t • v) - g x⟫ by ring, hinv]
      ring

theorem convex_gradient_fderiv_inner_nonneg (U : H → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (x v : H) :
    0 ≤ ⟪v, fderiv ℝ (gradient U) x v⟫ := by
  exact nonneg_of_mul_nonneg_right
    ((sq_nonneg _).trans (convex_gradient_fderiv_cocoercive U L hconv hU hLip x v)) hL

theorem convex_gradient_fderiv_inner_le (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (x v : H) :
    ⟪v, fderiv ℝ (gradient U) x v⟫ ≤ (L : ℝ) * ‖v‖ ^ 2 := by
  calc
    _ ≤ ‖v‖ * ‖fderiv ℝ (gradient U) x v‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * ((L : ℝ) * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((fderiv ℝ (gradient U) x).le_opNorm v |>.trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hLip) (norm_nonneg v))) (norm_nonneg v)
    _ = _ := by ring


section Averaging

variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private theorem directional_gradient_at_ball_offset (U : H → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (c : H) (hcritical : gradient U c = 0)
    {ρ b A : ℝ} (hρ : 0 < ρ) (hA : 0 < A) (hscale : ρ * A = 2 * (ρ + b + L / 2))
    (hlinear : ∀ x, ρ * ‖x - c‖ - b ≤ U x - U c)
    (v y : H) (hv : ‖v‖ = 1) (hy : y ∈ closedBall c 1) :
    ρ / 2 ≤ ⟪v, gradient U (y + A • v)⟫ := by
  have hy' : ‖y - c‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hy
  have hmodel := ULA.Analysis.smooth_upper_bound U L hU hLip c y
  rw [hcritical, inner_zero_left, add_zero] at hmodel
  have hupper : U y ≤ U c + L / 2 := by
    have hy2 : ‖y - c‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg (y - c)) hy' 2
    linarith only [hmodel, mul_le_mul_of_nonneg_left hy2
      (div_nonneg L.coe_nonneg (by norm_num : (0 : ℝ) ≤ 2))]
  have hsum : ‖A • v‖ ≤ ‖y + A • v - c‖ + ‖y - c‖ := by
    have heq : (y + A • v - c) - (y - c) = A • v := by abel
    simpa only [heq] using norm_sub_le (y + A • v - c) (y - c)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hA, hv, mul_one] at hsum
  have hnorm : A - 1 ≤ ‖y + A • v - c‖ := by linarith only [hsum, hy']
  have hlower := (sub_le_sub_right (mul_le_mul_of_nonneg_left hnorm hρ.le) b).trans
    (hlinear (y + A • v))
  have hsupp := ULA.convex_first_order hconv hU (y + A • v) y
  rw [← inner_gradient_left, show y - (y + A • v) = -(A • v) by abel,
    inner_neg_right, real_inner_smul_right, real_inner_comm] at hsupp
  apply (mul_le_mul_iff_right₀ hA).mp
  nlinarith only [hscale, hupper, hlower, hsupp]

/-- The line segment half-length used to obtain a directional gradient increment. -/
def convexCurvatureSpan (L ρ b : ℝ) : ℝ := 2 * (ρ + b + L / 2) / ρ

/-- A ball containing all translates of the unit ball along the segment. -/
def convexCurvatureRadius (L ρ b : ℝ) : ℝ := convexCurvatureSpan L ρ b + 1

/-- The integrated curvature lower bound, per unit squared direction. -/
def convexCurvatureMass (c : H) (L ρ b : ℝ) : ℝ :=
  ρ * volume.real (closedBall c 1) / (2 * convexCurvatureSpan L ρ b)

omit [CompleteSpace H] in
/-- The explicit curvature mass in terms of the dimension for a nontrivial space. -/
theorem convexCurvatureMass_eq_gamma [Nontrivial H] (c : H) (L ρ b : ℝ) :
    convexCurvatureMass c L ρ b =
      ρ * ((Real.sqrt Real.pi) ^ Module.finrank ℝ H /
        Real.Gamma ((Module.finrank ℝ H : ℝ) / 2 + 1)) / (2 * convexCurvatureSpan L ρ b) := by
  unfold convexCurvatureMass Measure.real
  rw [InnerProductSpace.volume_closedBall]
  have hGamma : 0 < Real.Gamma ((Module.finrank ℝ H : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hball : 0 ≤ (Real.sqrt Real.pi) ^ Module.finrank ℝ H /
      Real.Gamma ((Module.finrank ℝ H : ℝ) / 2 + 1) := by positivity
  simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal hball]

/-- A centered global linear potential bound gives explicit uniform integrated curvature. -/
theorem convex_averaged_curvature_explicit (U : H → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U)
    (hU : Differentiable ℝ U) (hLip : LipschitzWith L (gradient U))
    (c : H) (hcritical : gradient U c = 0) (ρ b : ℝ) (hρ : 0 < ρ) (hb : 0 ≤ b)
    (hlinear : ∀ x, ρ * ‖x - c‖ - b ≤ U x - U c) :
    0 < convexCurvatureRadius L ρ b ∧ 0 < convexCurvatureMass c L ρ b ∧
      ∀ v : H, convexCurvatureMass c L ρ b * ‖v‖ ^ 2 ≤
        ∫ x in closedBall c (convexCurvatureRadius L ρ b),
          ⟪v, fderiv ℝ (gradient U) x v⟫ := by
  let A := convexCurvatureSpan L ρ b
  have hA : 0 < A := by dsimp [A, convexCurvatureSpan]; positivity
  have hscale : ρ * A = 2 * (ρ + b + (L : ℝ) / 2) := by
    dsimp only [A, convexCurvatureSpan]
    field_simp
  let B := closedBall c 1
  have : IsFiniteMeasure (volume.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall c 1).measure_lt_top⟩
  have hB : 0 < volume.real B := by
    exact ENNReal.toReal_pos (ne_of_gt ((measure_ball_pos volume c zero_lt_one).trans_le
      (measure_mono ball_subset_closedBall))) (isCompact_closedBall c 1).measure_lt_top.ne
  change 0 < A + 1 ∧ 0 < ρ * volume.real B / (2 * A) ∧
    ∀ v : H, ρ * volume.real B / (2 * A) * ‖v‖ ^ 2 ≤
      ∫ x in closedBall c (A + 1), ⟪v, fderiv ℝ (gradient U) x v⟫
  refine ⟨by positivity, by positivity, ?_⟩
  suffices hunit : ∀ v : H, ‖v‖ = 1 →
      ρ * volume.real B / (2 * A) ≤ ∫ x in closedBall c (A + 1),
        ⟪v, fderiv ℝ (gradient U) x v⟫ by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    let e := ‖v‖⁻¹ • v
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hvpos, inv_mul_cancel₀ hvpos.ne']
    have hsv : ‖v‖ • e = v := by dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul]
    have h := mul_le_mul_of_nonneg_left (hunit e he) (sq_nonneg ‖v‖)
    have hQscale (x : H) : ‖v‖ ^ 2 * ⟪e, fderiv ℝ (gradient U) x e⟫ =
        ⟪v, fderiv ℝ (gradient U) x v⟫ := by
      calc
        _ = ⟪‖v‖ • e, fderiv ℝ (gradient U) x (‖v‖ • e)⟫ := by
          simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
          ring
        _ = _ := by rw [hsv]
    calc
      _ = ‖v‖ ^ 2 * (ρ * volume.real B / (2 * A)) := mul_comm _ _
      _ ≤ _ := h
      _ = _ := by rw [← integral_const_mul]; simp only [hQscale]
  intro v hv
  let g := gradient U
  let F (t : ℝ) (y : H) : ℝ := ⟪v, g (y + t • v)⟫
  let Q (x : H) : ℝ := ⟪v, fderiv ℝ g x v⟫
  have hQmeas : Measurable Q := (innerSL ℝ v).continuous.measurable.comp
    (measurable_fderiv_apply_const ℝ g v)
  have hQnonneg (x : H) : 0 ≤ Q x :=
    convex_gradient_fderiv_inner_nonneg U L hL hconv hU hLip x v
  have hQupper (x : H) : Q x ≤ L := by
    simpa only [hv, one_pow, mul_one] using convex_gradient_fderiv_inner_le U L hLip x v
  have hFlip (y : H) : LipschitzWith L (fun t : ℝ ↦ F t y) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Real.dist_eq, show F s y - F t y = ⟪v, g (y + s • v) - g (y + t • v)⟫ by
      dsimp [F]; rw [inner_sub_right]]
    have hg := hLip.dist_le_mul (y + s • v) (y + t • v)
    rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one] at hg
    simpa only [hv, one_mul, Real.norm_eq_abs] using
      (abs_real_inner_le_norm v (g (y + s • v) - g (y + t • v))).trans
        (mul_le_mul_of_nonneg_left hg (norm_nonneg v))
  have hFy (t : ℝ) : Continuous (F t) :=
    (innerSL ℝ v).continuous.comp (hLip.continuous.comp (continuous_id.add continuous_const))
  have hFintegrable (t : ℝ) : Integrable (F t) (volume.restrict B) :=
    (hFy t).continuousOn.integrableOn_compact (isCompact_closedBall c 1)
  let f (t : ℝ) := ∫ y in B, F t y
  let f' (t : ℝ) := ∫ y in B, Q (y + t • v)
  have hderiv (t : ℝ) : HasDerivAt f (f' t) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_lip
      (μ := volume.restrict B) (F := F) (F' := fun y ↦ Q (y + t • v))
      (s := univ) (bound := fun _ ↦ (L : ℝ)) univ_mem
      (Eventually.of_forall fun s ↦ (hFy s).aestronglyMeasurable) (hFintegrable t)
      ((hQmeas.comp (measurable_id.add measurable_const)).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_) (integrable_const _) ?_).2
    · simpa [Real.nnabs_of_nonneg L.coe_nonneg] using (hFlip y).lipschitzOnWith (s := univ)
    · have had : ∀ᵐ y ∂(volume : Measure H), DifferentiableAt ℝ g (y + t • v) :=
        (measurePreserving_add_right volume (t • v)).quasiMeasurePreserving.ae
          (hLip.ae_differentiableAt (μ := volume))
      filter_upwards [ae_restrict_of_ae (s := B) had] with y hy
      have hline : HasDerivAt (fun s : ℝ ↦ y + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add y
      have hg' : HasFDerivAt g (fderiv ℝ g (y + t • v)) (y + t • v) := hy.hasFDerivAt
      have hchain : HasDerivAt (fun s : ℝ ↦ g (y + s • v))
          (fderiv ℝ g (y + t • v) v) t := by
        simpa only [Function.comp_def] using hg'.comp_hasDerivAt t hline
      exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hchain
  have hgap (y : H) (hy : y ∈ B) : ρ ≤ F A y - F (-A) y := by
    have hpos := directional_gradient_at_ball_offset U L hconv hU hLip c hcritical
      hρ hA hscale hlinear v y hv hy
    have hneg := directional_gradient_at_ball_offset U L hconv hU hLip c hcritical
      hρ hA hscale hlinear (-v) y (by simpa using hv) hy
    simp only [smul_neg, ← neg_smul, inner_neg_left] at hneg
    dsimp only [F]
    linarith only [hpos, hneg]
  have hfGap : ρ * volume.real B ≤ f A - f (-A) := by
    dsimp [f]
    rw [← integral_sub (hFintegrable A) (hFintegrable (-A))]
    simpa [mul_comm ρ] using
      (show (∫ _ in B, ρ) ≤ ∫ y in B, F A y - F (-A) y from
        integral_mono_ae (integrable_const ρ) ((hFintegrable A).sub (hFintegrable (-A)))
          ((ae_restrict_mem measurableSet_closedBall).mono hgap))
  obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope f f'
    (show -A < A by linarith only [hA])
    (continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn
    (fun t _ ↦ hderiv t)
  have hLower : ρ * volume.real B / (2 * A) ≤ f' t := by
    rw [heq, show A - -A = 2 * A by ring]
    exact div_le_div_of_nonneg_right hfGap (by positivity)
  have htranslate : f' t = ∫ x in closedBall (c + t • v) 1, Q x := by
    let mp := measurePreserving_add_right (volume : Measure H) (t • v)
    have hpre : (fun y : H ↦ y + t • v) ⁻¹' closedBall (c + t • v) 1 = B := by
      ext y
      simp [B, mem_closedBall]
    simpa only [mp.map_eq, hpre] using
      (setIntegral_map (μ := (volume : Measure H)) (s := closedBall (c + t • v) 1)
        measurableSet_closedBall hQmeas.aestronglyMeasurable mp.measurable.aemeasurable).symm
  have hsubset : closedBall (c + t • v) 1 ⊆ closedBall c (A + 1) := by
    intro y hy
    have hdist : dist (c + t • v) c ≤ A := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs]
      exact abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    exact (dist_triangle y (c + t • v) c).trans (by linarith only [mem_closedBall.mp hy, hdist])
  have : IsFiniteMeasure (volume.restrict (closedBall c (A + 1))) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall c (A + 1)).measure_lt_top⟩
  have hQint : IntegrableOn Q (closedBall c (A + 1)) volume :=
    Integrable.of_bound hQmeas.aestronglyMeasurable L (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hQnonneg x)] using hQupper x)
  rw [htranslate] at hLower
  exact hLower.trans (setIntegral_mono_set hQint
    (Eventually.of_forall hQnonneg) (Eventually.of_forall hsubset))

/-- Normalizability forces a uniformly positive direction-wise integral of the derivative
of the gradient over a single compact ball centered at a minimizer. -/
theorem convex_gibbs_averaged_curvature (U : H → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U)
    (hU : Differentiable ℝ U) (hLip : LipschitzWith L (gradient U))
    (hZ : gibbsPartition U ≠ ⊤) :
    ∃ c : H, (∀ x, U c ≤ U x) ∧ ∃ R η : ℝ, 0 < R ∧ 0 < η ∧
      ∀ v : H, η * ‖v‖ ^ 2 ≤
        ∫ x in closedBall c R, ⟪v, fderiv ℝ (gradient U) x v⟫ := by
  obtain ⟨c, hcmin, ρ, hρ, b, hb, hlinear⟩ :=
    convex_gibbs_exists_minimizer_coercivity U hU.continuous hconv hZ
  have hlocal : IsLocalMin U c := Filter.Eventually.of_forall hcmin
  have hcritical : gradient U c = 0 := by rw [gradient, hlocal.fderiv_eq_zero, map_zero]
  exact ⟨c, hcmin, convexCurvatureRadius L ρ b, convexCurvatureMass c L ρ b,
    convex_averaged_curvature_explicit U L hL hconv hU hLip c hcritical ρ b hρ hb hlinear⟩

end Averaging

end ULA.Convex
