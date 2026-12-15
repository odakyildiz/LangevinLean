import UnadjustedLangevin.Convex.QuantitativeScore
import UnadjustedLangevin.LSI.GaussianEntropy
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

set_option linter.style.header false

/-! # A fourth moment bound for the Gibbs gradient

We apply weak integration by parts to the compactly supported vector field
`χ(U) exp(-U) ‖∇U‖² ∇U`. A decreasing cutoff in energy has a nonpositive
contribution to the divergence. Rademacher's theorem suffices for the derivative
of the gradient.
-/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ULA.Convex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

omit [MeasurableSpace H] [BorelSpace H] in
private theorem compact_locallyLipschitz_lipschitz {f : H → ℝ}
    (hf : LocallyLipschitz f) (hs : HasCompactSupport f) : ∃ C, LipschitzWith C f := by
  obtain ⟨R, hR⟩ := hs.isBounded.subset_ball (0 : H)
  obtain ⟨K, hK⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : H) (R + 1))
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hf.continuous
  let C := max K (Real.toNNReal (2 * M))
  refine ⟨C, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  by_cases hfar : 1 ≤ dist x y
  · have hle : 2 * M ≤ (C : ℝ) :=
      (Real.le_coe_toNNReal _).trans (by exact_mod_cast le_max_right K (Real.toNNReal (2*M)))
    calc
      _ ≤ ‖f x‖ + ‖f y‖ := dist_le_norm_add_norm _ _
      _ ≤ (C : ℝ) := by linarith [hM x, hM y]
      _ ≤ _ := le_mul_of_one_le_right C.coe_nonneg hfar
  · by_cases hx : x ∈ tsupport f ∨ y ∈ tsupport f
    · have hxy : dist x 0 ≤ R + 1 ∧ dist y 0 ≤ R + 1 := by
        rcases hx with hx | hy
        · have hh := mem_ball.mp (hR hx)
          exact ⟨by linarith, by linarith [dist_triangle_left y 0 x, dist_comm y x]⟩
        · have hh := mem_ball.mp (hR hy)
          exact ⟨by linarith [dist_triangle x y 0], by linarith⟩
      exact (hK.dist_le_mul _ hxy.1 _ hxy.2).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left K (Real.toNNReal (2*M)))
          dist_nonneg)
    · push Not at hx
      simp [image_eq_zero_of_notMem_tsupport hx.1, image_eq_zero_of_notMem_tsupport hx.2,
        mul_nonneg C.coe_nonneg dist_nonneg]

/-- A compactly supported locally Lipschitz field has zero integral directional derivative. -/
private theorem integral_lineDeriv_compact (f : H → ℝ) (hf : LocallyLipschitz f)
    (hs : HasCompactSupport f) (v : H) :
    Integrable (fun x ↦ lineDeriv ℝ f x v) volume ∧ (∫ x, lineDeriv ℝ f x v) = 0 := by
  obtain ⟨K, hK⟩ := compact_locallyLipschitz_lipschitz hf hs
  have hh := LipschitzWith.integral_lineDeriv_mul_eq (μ := (volume : Measure H))
    (LipschitzWith.const (1 : ℝ)) hK hs (-v)
  have hz (x : H) (hx : x ∉ tsupport f) : lineDeriv ℝ f x v = 0 := by
    rw [(notMem_tsupport_iff_eventuallyEq.mp hx).lineDeriv_eq]
    simp [lineDeriv]
  constructor
  · have hi := (integrable_indicator_iff (isClosed_tsupport f).measurableSet).mpr
      ((hK.locallyIntegrable_lineDeriv (μ := (volume : Measure H)) v).integrableOn_isCompact hs)
    rwa [indicator_eq_self.mpr (fun x hx ↦ by by_contra ho; exact hx (hz x ho))] at hi
  · simpa [lineDeriv] using hh.symm

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private theorem div_gradient_cubic_le {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ H) (g : H) (A : H →L[ℝ] H) (L : ℝ) (hA : ‖A‖ ≤ L)
    (a b : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) :
    (∑ i : ι, (-b * ⟪e i, g⟫ ^ 2 * ‖g‖ ^ 2 +
      a * (2 * ⟪g, A (e i)⟫ * ⟪e i, g⟫ + ‖g‖ ^ 2 * ⟪e i, A (e i)⟫))) ≤
      a * (L * ((Fintype.card ι : ℝ) + 2) * ‖g‖ ^ 2 - ‖g‖ ^ 4) := by
  have hsum : ∑ i : ι, ⟪e i, g⟫ * ⟪g, A (e i)⟫ = ⟪g, A g⟫ := by
    conv_rhs => rw [← e.sum_repr' g]; lhs; rw [e.sum_repr' g]
    simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
  have hquad : ⟪g, A g⟫ ≤ L * ‖g‖ ^ 2 := by
    calc
      _ ≤ ‖g‖ * ‖A g‖ := real_inner_le_norm _ _
      _ ≤ ‖g‖ * (L * ‖g‖) := by gcongr; exact (A.le_opNorm _).trans (by gcongr)
      _ = _ := by ring
  have htr : ∑ i : ι, ⟪e i, A (e i)⟫ ≤ (Fintype.card ι : ℝ) * L := by
    calc
      _ ≤ ∑ _ : ι, L := Finset.sum_le_sum fun i _ ↦ by
        have hn := e.orthonormal.norm_eq_one i
        have := real_inner_le_norm (e i) (A (e i))
        simpa only [hn, one_mul, mul_one] using
          this.trans (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)) |>.trans
          (show ‖e i‖ * (‖A‖ * ‖e i‖) ≤ L by simpa [hn] using hA)
      _ = _ := by simp
  calc
    _ = -b * (∑ i : ι, ⟪e i, g⟫ ^ 2) * ‖g‖ ^ 2 +
        a * (2 * (∑ i : ι, ⟪e i, g⟫ * ⟪g, A (e i)⟫) +
          ‖g‖ ^ 2 * ∑ i : ι, ⟪e i, A (e i)⟫) := by
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib, mul_add]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      rw [hsum, e.sum_sq_inner_right]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (pow_nonneg (norm_nonneg g) 4),
        mul_le_mul_of_nonneg_left hquad ha,
        mul_le_mul_of_nonneg_left htr (mul_nonneg ha (sq_nonneg ‖g‖))]

private theorem compact_gradient_integral_nonneg [CompleteSpace H]
    (U : H → ℝ) (L : ℝ≥0) (hU : Differentiable ℝ U) (hLip : LipschitzWith L (gradient U))
    (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) (hw₀ : ∀ u, 0 ≤ w u)
    (hw' : ∀ u, deriv w u ≤ -w u) (hs : HasCompactSupport (w ∘ U)) :
    0 ≤ ∫ x, w (U x) * ((L : ℝ) * ((Module.finrank ℝ H : ℝ) + 2) * ‖gradient U x‖ ^ 2 -
      ‖gradient U x‖ ^ 4) := by
  let g := gradient U
  let e := stdOrthonormalBasis ℝ H
  let F (i : Fin (Module.finrank ℝ H)) (x : H) := w (U x) * ‖g x‖ ^ 2 * ⟪e i, g x⟫
  have hwu := hw.comp (LSI.contDiff_potential_of_lipschitz_gradient U L hU hLip)
  have hn : LocallyLipschitz (fun x ↦ ‖g x‖) :=
    (lipschitzWith_one_norm.comp hLip).locallyLipschitz
  have hzero (i) : Integrable (fun x ↦ lineDeriv ℝ (F i) x (e i)) volume ∧
      (∫ x, lineDeriv ℝ (F i) x (e i)) = 0 := by
    apply integral_lineDeriv_compact
    · have hmul {a b : H → ℝ} (ha : LocallyLipschitz a) (hb : LocallyLipschitz b) :
          LocallyLipschitz (fun x ↦ a x * b x) :=
        (show ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 * p.2) from by fun_prop).locallyLipschitz.comp
          (ha.prodMk hb)
      have hlin := ((innerSL ℝ (e i)).lipschitzWith.comp hLip).locallyLipschitz
      simpa only [F, pow_two, Function.comp_def, Pi.mul_def, innerSL_apply_apply] using
        hmul (hmul hwu.locallyLipschitz (hmul hn hn)) hlin
    · exact (hs.mul_right (f' := fun x ↦ ‖g x‖ ^ 2)).mul_right
  have hder (x : H) (hx : DifferentiableAt ℝ g x) (v : H) :
      lineDeriv ℝ (fun y ↦ w (U y) * ‖g y‖ ^ 2 * ⟪v, g y⟫) x v =
      deriv w (U x) * ⟪v, g x⟫ ^ 2 * ‖g x‖ ^ 2 +
        w (U x) * (2 * ⟪g x, fderiv ℝ g x v⟫ * ⟪v, g x⟫ +
          ‖g x‖ ^ 2 * ⟪v, fderiv ℝ g x v⟫) := by
    have hh := ((hw.differentiable one_ne_zero (U x)).hasDerivAt.comp_hasFDerivAt x
      (hU x).hasFDerivAt)
    have h1 := (hx.hasFDerivAt.inner ℝ hx.hasFDerivAt)
    have h2 := (hasFDerivAt_const (c := v) x).inner ℝ hx.hasFDerivAt
    have h3 := (((hh.mul h1).mul h2).hasLineDerivAt v).lineDeriv
    simp only [Function.comp_def, real_inner_self_eq_norm_sq, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, zero_apply,
      Pi.mul_apply, inner_zero_left, add_zero, smul_eq_mul,
      ← inner_gradient_left] at h3
    convert h3 using 1
    simp only [g, real_inner_comm (gradient U x) v,
      real_inner_comm (fderiv ℝ (gradient U) x v) (gradient U x)]
    ring
  have hle : (fun x ↦ ∑ i, lineDeriv ℝ (F i) x (e i)) ≤ᵐ[volume]
      fun x ↦ w (U x) * ((L : ℝ) * ((Module.finrank ℝ H : ℝ) + 2) * ‖g x‖ ^ 2 - ‖g x‖ ^ 4) := by
    filter_upwards [hLip.ae_differentiableAt (μ := (volume : Measure H))] with x hx
    simp only [F, hder x hx]
    simpa only [neg_neg, Fintype.card_fin] using div_gradient_cubic_le e (g x) (fderiv ℝ g x)
      L (norm_fderiv_le_of_lipschitz ℝ hLip) _ (-deriv w (U x)) (hw₀ _) (by linarith [hw' (U x)])
  have hcont : Continuous (fun x ↦ w (U x) * ((L : ℝ) * ((Module.finrank ℝ H : ℝ) + 2) *
      ‖g x‖ ^ 2 - ‖g x‖ ^ 4)) :=
    hwu.continuous.mul ((continuous_const.mul (hLip.continuous.norm.pow 2)).sub
      (hLip.continuous.norm.pow 4))
  have hi := integral_mono_ae (integrable_finsetSum _ (fun i _ ↦ (hzero i).1))
    (hcont.integrable_of_hasCompactSupport hs.mul_right) hle
  simpa only [integral_finsetSum _ (fun i _ ↦ (hzero i).1), (hzero _).2,
    Finset.sum_const_zero] using hi

/-- The sharp fourth gradient moment for a normalizable convex potential with
Lipschitz gradient. The integrability and the numerical bound both follow from A1. -/
theorem convex_gibbs_gradient_fourth_moment_le [CompleteSpace H]
    (U : H → ℝ) (L : ℝ≥0) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) :
    Integrable (fun x ↦ ‖gradient U x‖ ^ 4) (gibbsMeasure U) ∧
    (∫ x, ‖gradient U x‖ ^ 4 ∂gibbsMeasure U) ≤
      (L : ℝ) ^ 2 * (Module.finrank ℝ H : ℝ) * ((Module.finrank ℝ H : ℝ) + 2) := by
  let d : ℝ := Module.finrank ℝ H
  let c (n : ℕ) : ℝ := U 0 + 1 + n
  let χ (n : ℕ) (u : ℝ) := Real.smoothTransition (c n - u)
  let w (n : ℕ) (u : ℝ) := χ n u * Real.exp (-u)
  let P (x : H) := (L : ℝ) * (d + 2) * ‖gradient U x‖ ^ 2 - ‖gradient U x‖ ^ 4
  have hχ (n) : ContDiff ℝ 1 (χ n) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hpos (n) : 0 ≤ ∫ x, χ n (U x) * P x ∂gibbsMeasure U := by
    have hs : HasCompactSupport (w n ∘ U) := by
      have hK := convex_gibbs_isCompact_sublevel U hU.continuous hconv hZ (c := c n)
        (by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) n])
      refine HasCompactSupport.intro' hK hK.isClosed fun x hx ↦ ?_
      have hxu : c n < U x := lt_of_not_ge hx
      simp [w, χ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hxu.le)]
    have hw' (u : ℝ) : deriv (w n) u ≤ -w n u := by
      have hanti : Antitone (χ n) := fun x y hxy ↦
        Real.smoothTransition.monotone (sub_le_sub_left hxy _)
      have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_id u).neg.exp
      have hd := ((hχ n).differentiable one_ne_zero u).hasDerivAt.mul he
      change deriv (χ n * fun t ↦ Real.exp (-t)) u ≤ _
      rw [hd.deriv]
      dsimp [w]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (hanti.deriv_nonpos (x := u))
        (Real.exp_nonneg (-u))]
    have hi := compact_gradient_integral_nonneg U L hU hLip (w n)
      ((hχ n).mul (contDiff_id.neg.exp)) (fun u ↦
        mul_nonneg (Real.smoothTransition.nonneg _) (Real.exp_nonneg _)) hw' hs
    rw [gibbsMeasure, integral_smul_measure, smul_eq_mul,
      integral_withDensity_eq_integral_toReal_smul (f := gibbsWeight U)
        (Real.continuous_exp.comp hU.continuous.neg).measurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    apply mul_nonneg ENNReal.toReal_nonneg
    convert hi using 1
    apply integral_congr_ae
    filter_upwards with x
    simp only [gibbsWeight, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, w, P, d]
    ring
  obtain ⟨x₀, _, hcrit, _⟩ := convex_gibbs_exists_minimizer_radial_drift U hU hconv hZ
  have hi₄ : Integrable (fun x ↦ ‖gradient U x‖ ^ 4) (gibbsMeasure U) := by
    apply ((convex_gibbs_integrable_norm_pow U hU.continuous hconv hZ x₀ 4).const_mul
      ((L : ℝ) ^ 4)).mono' ((hLip.continuous.norm.pow 4).aestronglyMeasurable)
    filter_upwards with x
    have hh := hLip.dist_le_mul x x₀
    rw [hcrit, dist_zero_right, dist_eq_norm] at hh
    change ‖‖gradient U x‖ ^ 4‖ ≤ _
    simpa only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4), mul_pow]
      using pow_le_pow_left₀ (norm_nonneg _) hh 4
  have hi₂ := (memLp_gradient_gibbsMeasure U L hU hLip hZ).integrable_norm_pow
    (by norm_num : (2 : ℕ) ≠ 0)
  have hP : Integrable P (gibbsMeasure U) := (hi₂.const_mul _).sub hi₄
  have hlim := tendsto_integral_of_dominated_convergence (fun x ↦ ‖P x‖)
    (fun n ↦ ((hχ n).continuous.comp hU.continuous).aestronglyMeasurable.mul
      hP.aestronglyMeasurable)
    hP.norm (fun n ↦ Eventually.of_forall fun x ↦ show ‖χ n (U x) * P x‖ ≤ ‖P x‖ by
      rw [norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _))
    (Eventually.of_forall fun x ↦ show Tendsto (fun n ↦ χ n (U x) * P x) atTop (𝓝 (P x)) by
      obtain ⟨N, hN⟩ := exists_nat_ge (U x - U 0)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have hl : 1 ≤ c n - U x := by dsimp [c]; linarith [Nat.cast_le (α := ℝ).mpr hn]
      simp [χ, Real.smoothTransition.one_of_one_le hl])
  have hbound : 0 ≤ ∫ x, P x ∂gibbsMeasure U :=
    ge_of_tendsto hlim (Eventually.of_forall hpos)
  change 0 ≤ ∫ x, (L : ℝ) * (d + 2) * ‖gradient U x‖ ^ 2 - ‖gradient U x‖ ^ 4 ∂_ at hbound
  rw [integral_sub (hi₂.const_mul _) hi₄, integral_const_mul] at hbound
  refine ⟨hi₄, ?_⟩
  have h₂ := integral_norm_sq_gradient_gibbs_le U L hU hLip hZ
  have hcoeff : 0 ≤ (L : ℝ) * (d + 2) := by dsimp [d]; positivity
  dsimp only [d] at *
  nlinarith only [hbound, mul_le_mul_of_nonneg_left h₂ hcoeff]

/-- A stationary quadrature coefficient of order `√d` at fixed `L`. -/
def convexUlaGradientGridCap (d : ℕ) (L : ℝ≥0) : ℝ :=
  (L : ℝ) * ((((L : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) + 2)) ^ (1 / 4 : ℝ)) +
    Real.sqrt 2 * (3 * (d : ℝ) ^ 2) ^ (1 / 4 : ℝ))

/-- The dimension-explicit fourth moment directly bounds the coefficient used
in the stationary reversible-grid quadrature and weighted block error. -/
theorem stationaryBrownianDriftConstant_le_gradient_grid_cap
    {ι : Type*} [Fintype ι] (U : EuclideanSpace ℝ ι → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) :
    stationaryBrownianDriftConstant U L (gibbsMeasure U) ≤
      convexUlaGradientGridCap (Fintype.card ι) L := by
  have hfour := (convex_gibbs_gradient_fourth_moment_le U L hconv hU hLip hZ).2
  rw [finrank_euclideanSpace] at hfour
  unfold stationaryBrownianDriftConstant convexUlaGradientGridCap
  gcongr
  · rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hLip.continuous.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofNat, ← Real.rpow_natCast, Nat.cast_ofNat, one_div] using
      Real.rpow_le_rpow (integral_nonneg (fun x ↦ pow_nonneg (norm_nonneg (gradient U x)) 4))
        hfour (by norm_num : 0 ≤ (4 : ℝ)⁻¹)
  · exact stdGaussian_eLpNorm_four_le

end ULA.Convex
