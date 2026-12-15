import UnadjustedLangevin.Convex.ScoreBiasTest
import UnadjustedLangevin.Convex.ColdStepLimit
import UnadjustedLangevin.Convex.ColdSpread

set_option linter.style.header false

/-! # The change of the modified radial score in Wasserstein distance

The score is evaluated about an arbitrary point. In particular, its second
moment parameter can be taken about the mean even when the mean is not a
critical point of the potential.
-/

noncomputable section
open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Target gradient energy. -/
def scoreEnergy (U : E → ℝ) : ℝ := ∫ x, ‖gradient U x‖ ^ 2 ∂gibbsMeasure U

/-- Second moment about c. -/
def scoreMoment (U : E → ℝ) (c : E) : ℝ := ∫ x, ‖x - c‖ ^ 2 ∂gibbsMeasure U

/-- Virial functional arising in the one-step radial identity. -/
def scoreVirial (U : E → ℝ) (c : E) (t : ℝ) (μ : Measure E) : ℝ :=
  (∫ x, ⟪gradient U x, x - c⟫ ∂μ) - t / 2 * (∫ x, ‖gradient U x‖ ^ 2 ∂μ)

lemma score_gradient_mem (U : E → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
    (c : E) (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : MemLp (fun x ↦ x - c) 2 μ) : MemLp (gradient U) 2 μ := by
  have hm : MemLp (id : E → E) 2 μ := by
    refine (hμ.add (memLp_const c)).ae_eq (ae_of_all _ fun x ↦ ?_)
    simp
  exact (lpDrift_memLp μ _ hLip (hm.toLp id)).ae_eq
    (hm.coeFn_toLp.mono fun x hx ↦ congrArg (gradient U) hx)

private lemma score_mgf_center {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} {C : ℝ≥0}
    (h : HasSubgaussianMGF f C μ) : (∫ z, f z ∂μ) = 0 := by
  let m := ∫ z, f z ∂μ
  let t := m / ((C : ℝ) + 1)
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (ae_of_all μ fun _ ↦ mem_univ _) (h.integrable.const_mul t)
    (h.integrable_exp_mul t)
  have hb := Real.exp_le_exp.mp (hj.trans (h.mgf_le t))
  rw [integral_const_mul] at hb
  change t * m ≤ (C : ℝ) * t ^ 2 / 2 at hb
  have ht : t * ((C : ℝ) + 1) = m := div_mul_cancel₀ _ (by positivity)
  have hz : t = 0 := by
    rw [← ht] at hb
    nlinarith only [hb, mul_nonneg C.coe_nonneg (sq_nonneg t), sq_nonneg t]
  exact ht.symm.trans (by rw [hz, zero_mul])

lemma score_pairing_integrable (U : E → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (c : E) (μ : Measure E) [IsFiniteMeasure μ]
    (hm : MemLp (fun x ↦ x - c) 2 μ) :
    Integrable (fun z ↦ ⟪gradient U z, z - c⟫) μ := by
  have hg := score_gradient_mem U L hLip c μ hm
  have hc : Continuous (fun z ↦ ⟪gradient U z, z - c⟫) :=
    hLip.continuous.inner (continuous_id.sub continuous_const)
  refine (hg.norm.integrable_mul hm.norm).mono' hc.aestronglyMeasurable ?_
  exact ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm ..

/-- Gibbs radial identity with no critical-point condition on the center. -/
theorem gibbs_score_virial (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (c : E) :
    (∫ z, ⟪gradient U z, z - c⟫ ∂gibbsMeasure U) = (Module.finrank ℝ E : ℝ) := by
  obtain ⟨y, hmin⟩ := convex_gibbs_exists_minimizer U hU.continuous hconv hZ
  have hm : IsMinOn U univ y := fun z _ ↦ hmin z
  have hcrit : gradient U y = 0 := by
    rw [gradient, hm.isLocalMin Filter.univ_mem |>.fderiv_eq_zero, map_zero]
  have := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hy : MemLp (fun z ↦ z - y) 2 (gibbsMeasure U) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (convex_gibbs_integrable_norm_pow U hU.continuous hconv hZ y 2)
  have hc := gibbs_score_subgaussian U L hU hLip hZ (y - c)
  have hz := score_mgf_center hc
  rw [← convex_gibbs_integral_radial_score U L hconv hU hLip hZ y hcrit,
    ← add_zero (∫ z, ⟪gradient U z, z - y⟫ ∂gibbsMeasure U), ← hz,
    ← integral_add (score_pairing_integrable U L hLip y _ hy) hc.integrable]
  apply integral_congr_ae
  exact ae_of_all _ fun z ↦ by dsimp; rw [← inner_add_right, sub_add_sub_cancel]

theorem scoreEnergy_pos [Nonempty ι] (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) :
    0 < scoreEnergy U := by
  obtain ⟨c, hmin⟩ := convex_gibbs_exists_minimizer U hU.continuous hconv hZ
  have hm : IsMinOn U univ c := fun z _ ↦ hmin z
  have hcrit : gradient U c = 0 := by
    rw [gradient, hm.isLocalMin Filter.univ_mem |>.fderiv_eq_zero, map_zero]
  have hπ : MemLp (fun z ↦ z - c) 2 (gibbsMeasure U) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (convex_gibbs_integrable_norm_pow U hU.continuous hconv hZ c 2)
  have h := integral_radial_score_le_sqrt_moments U L hLip c hcrit _ hπ
  rw [gibbs_score_virial U L hconv hU hLip hZ c] at h
  have hd : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  exact Real.sqrt_pos.mp (pos_of_mul_pos_left (hd.trans_le h) (Real.sqrt_nonneg _))

private lemma score_inner_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : Ω → E} (μ : Measure E) (hp : MeasurePreserving p P μ) (X Y : Lp E 2 P)
    {f g : E → E} (hf : Continuous f) (hg : Continuous g)
    (hX : X =ᵐ[P] fun z ↦ f (p z)) (hY : Y =ᵐ[P] fun z ↦ g (p z)) :
    ⟪X, Y⟫ = ∫ x, ⟪f x, g x⟫ ∂μ := by
  rw [L2.inner_def, ← hp.map_eq, integral_map hp.measurable.aemeasurable
    (hf.inner hg).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hX, hY] with z hx hy
  rw [hx, hy]

private lemma score_coupling_gap (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (c : E)
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : MemLp (fun x ↦ x - c) 2 μ)
    {t : ℝ} (ht : 0 ≤ t) (htL : t * (L : ℝ) ≤ 1) (γ : Coupling μ (gibbsMeasure U)) :
    scoreVirial U c t μ - scoreVirial U c t (gibbsMeasure U) ≤
      scoreTest (Module.finrank ℝ E) (scoreMoment U c) (scoreEnergy U) L t
        (couplingCost γ.joint).toReal := by
  let P := γ.joint
  have : IsProbabilityMeasure P := γ.isProbabilityMeasure
  let π := gibbsMeasure U
  have : IsProbabilityMeasure π := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hπ : MemLp (fun z ↦ z - c) 2 π :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (convex_gibbs_integrable_norm_pow U hU.continuous hconv hZ c 2)
  have hx : MeasurePreserving Prod.fst P μ := ⟨measurable_fst, γ.fst⟩
  have hy : MeasurePreserving Prod.snd P π := ⟨measurable_snd, γ.snd⟩
  let X := (hμ.comp_measurePreserving hx).toLp _
  let Y := (hπ.comp_measurePreserving hy).toLp _
  let F := ((score_gradient_mem U L hLip c μ hμ).comp_measurePreserving hx).toLp _
  let G := ((score_gradient_mem U L hLip c π hπ).comp_measurePreserving hy).toLp _
  have hX : X =ᵐ[P] fun z ↦ z.1 - c := MemLp.coeFn_toLp _
  have hY : Y =ᵐ[P] fun z ↦ z.2 - c := MemLp.coeFn_toLp _
  have hF : F =ᵐ[P] fun z ↦ gradient U z.1 := MemLp.coeFn_toLp _
  have hG : G =ᵐ[P] fun z ↦ gradient U z.2 := MemLp.coeFn_toLp _
  have hc : ‖F - G‖ ^ 2 ≤ (L : ℝ) * ⟪F - G, X - Y⟫ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
    apply integral_mono_ae (L2.integrable_inner _ _) ((L2.integrable_inner _ _).const_mul _)
    filter_upwards [Lp.coeFn_sub F G, Lp.coeFn_sub X Y, hF, hG, hX, hY]
      with z hfg hxy hf hg hx' hy'
    simp only [hfg, hxy, Pi.sub_apply, hf, hg, hx', hy', sub_sub_sub_cancel_right,
      real_inner_self_eq_norm_sq]
    exact convex_gradient_cocoercive U L hconv hU hLip _ _
  have hcost : ‖X - Y‖ = (couplingCost γ.joint).toReal := by
    rw [Lp.norm_def]
    congr 1
    exact eLpNorm_congr_ae (by
      filter_upwards [Lp.coeFn_sub X Y, hX, hY] with z hxy hx' hy'
      simp only [hxy, Pi.sub_apply, hx', hy', sub_sub_sub_cancel_right])
  have hc₀ : Continuous (fun x : E ↦ x - c) := by fun_prop
  have hfm := score_inner_map μ hx F X hLip.continuous hc₀ hF hX
  have hgm := score_inner_map π hy G Y hLip.continuous hc₀ hG hY
  have hff := score_inner_map μ hx F F hLip.continuous hLip.continuous hF hF
  have hgg := score_inner_map π hy G G hLip.continuous hLip.continuous hG hG
  have hyy := score_inner_map π hy Y Y hc₀ hc₀ hY hY
  simp only [real_inner_self_eq_norm_sq] at hff hgg hyy
  have hs := score_inner_gap hL ht htL X Y F G hc
  rw [hfm, hgm, hff, hgg, hyy, hcost] at hs
  unfold π at hs
  have he := gibbs_score_virial U L hconv hU hLip hZ c
  unfold scoreMoment scoreEnergy scoreVirial
  rw [he] at hs ⊢
  exact hs

/-- A bound on the modified virial valid at any tolerance, obtained by
passing to the infimum over couplings via a right limit. -/
theorem scoreVirial_transport (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (c : E)
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : MemLp (fun x ↦ x - c) 2 μ)
    {t ε : ℝ} (ht : 0 ≤ t) (htL : t * (L : ℝ) ≤ 1) (hε : 0 ≤ ε)
    (hacc : wasserstein2 μ (gibbsMeasure U) ≤ ENNReal.ofReal ε) :
    scoreVirial U c t μ ≤ (Module.finrank ℝ E : ℝ) - t / 2 * scoreEnergy U +
      scoreTest (Module.finrank ℝ E) (scoreMoment U c) (scoreEnergy U) L t ε := by
  let f := scoreTest (Module.finrank ℝ E) (scoreMoment U c) (scoreEnergy U) L t
  have hc : Continuous f := by unfold f scoreTest; fun_prop
  have hu : scoreVirial U c t μ - scoreVirial U c t (gibbsMeasure U) ≤ f ε := by
    refine ge_of_tendsto (hc.continuousWithinAt (s := Ioi ε)) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have he : ε < r := hr
    have h' : wasserstein2 μ (gibbsMeasure U) < ENNReal.ofReal r :=
      hacc.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hε.trans_lt he)).mpr he)
    obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp h'
    have hk := ENNReal.toReal_mono ENNReal.ofReal_ne_top hγ.le
    rw [ENNReal.toReal_ofReal (hε.trans he.le)] at hk
    exact (score_coupling_gap U L hL hconv hU hLip hZ c μ hμ ht htL γ).trans
      (scoreTest_mono hL htL ENNReal.toReal_nonneg hk)
  rw [sub_le_iff_le_add', scoreVirial, scoreVirial,
    gibbs_score_virial U L hconv hU hLip hZ c] at hu
  exact hu

end ULA.Convex
