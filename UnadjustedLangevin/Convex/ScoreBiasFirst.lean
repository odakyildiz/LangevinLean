import UnadjustedLangevin.Convex.ScoreBiasEnvelope

set_option linter.style.header false

/-! # A transport estimate using the penalized radial test -/

noncomputable section
open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private lemma score_integral_cs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hf₀ : ∀ ω, 0 ≤ f ω) (hg₀ : ∀ ω, 0 ≤ g ω) :
    (∫ ω, f ω * g ω ∂P) ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) *
      Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have hc : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hf' : MemLp f (ENNReal.ofReal 2) P := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal 2) P := by simpa using hg
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using
    integral_mul_le_Lp_mul_Lq_of_nonneg hc (Eventually.of_forall hf₀)
      (Eventually.of_forall hg₀) hf' hg'

private lemma score_pointwise (U : E → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
    (c : E) {K h : ℝ} (hk : (L : ℝ) ≤ K) (hh : 0 ≤ h) (x y : E) :
    (scoreRadial U c x - h / 2 * ‖gradient U x‖ ^ 2) -
      (scoreRadial U c y - h / 2 * ‖gradient U y‖ ^ 2) ≤
      scoreSecant (scoreRadial U c) K y * ‖x - y‖ +
      h * (L : ℝ) * (‖gradient U y‖ * ‖x - y‖) + K * ‖x - y‖ ^ 2 := by
  have hb (y) : 0 ≤ scoreMajorant U L c y := by unfold scoreMajorant; positivity
  have hs := (scoreSecant_spec hb (scoreMajorant_bound U L hLip c) hk y).2.2 x
  rw [Real.norm_eq_abs] at hs
  have hl : ‖gradient U y‖ - ‖gradient U x‖ ≤ (L : ℝ) * ‖x - y‖ := by
    have hp := hLip.dist_le_mul y x
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev y x] at hp
    exact (norm_sub_norm_le _ _).trans hp
  linarith only [(le_abs_self _).trans hs,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ h * ‖gradient U y‖ by positivity),
    mul_nonneg hh (sq_nonneg (‖gradient U y‖ - ‖gradient U x‖))]

private lemma score_virial_map (U : E → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (c : E) (h : ℝ)
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : MemLp (fun x ↦ x - c) 2 μ)
    {P : Measure (E × E)} {p : E × E → E} (hp : MeasurePreserving p P μ) :
    let F := fun x ↦ scoreRadial U c x - h / 2 * ‖gradient U x‖ ^ 2
    Integrable (fun z ↦ F (p z)) P ∧
      (∫ z, F (p z) ∂P) = scoreVirial U c h μ := by
  intro F
  have hr := score_pairing_integrable U L hLip c μ hμ
  have hg := (score_gradient_mem U L hLip c μ hμ).integrable_norm_pow
    (by norm_num : (2 : ℕ) ≠ 0)
  have hf : Integrable F μ := hr.sub (hg.const_mul _)
  refine ⟨hp.integrable_comp_of_integrable hf, ?_⟩
  have ht : (∫ z, F (p z) ∂P) = ∫ z, F z ∂μ := by
    rw [← hp.map_eq]
    apply (integral_map hp.measurable.aemeasurable _).symm
    rw [hp.map_eq]
    exact hf.aestronglyMeasurable
  rw [ht]
  unfold F scoreRadial scoreVirial
  rw [integral_sub hr (hg.const_mul _), integral_const_mul]

set_option maxHeartbeats 600000 in
-- The paired integrals over the joint law require several nested coercions.
private lemma score_secant_coupling (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (μ : Measure E) [IsProbabilityMeasure μ] (hμ : MemLp (fun x ↦ x - c) 2 μ)
    {K h : ℝ} (hk : (L : ℝ) ≤ K) (hh : 0 ≤ h)
    (γ : Coupling μ (gibbsMeasure U)) :
    let w := (couplingCost γ.joint).toReal
    scoreVirial U c h μ - scoreVirial U c h (gibbsMeasure U) ≤
      (scoreSecantRMS U c K + h * (L : ℝ) * Real.sqrt (scoreEnergy U)) * w + K * w ^ 2 := by
  intro w
  let P := γ.joint
  let π := gibbsMeasure U
  have : IsProbabilityMeasure π := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hπ : MemLp (fun z ↦ z - c) 2 π :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (convex_gibbs_integrable_norm_pow U hU.continuous hconv hZ c 2)
  have hx : MeasurePreserving Prod.fst P μ := ⟨measurable_fst, γ.fst⟩
  have hy : MeasurePreserving Prod.snd P π := ⟨measurable_snd, γ.snd⟩
  let D (z : E × E) := z.1 - z.2
  let M := scoreSecant (scoreRadial U c) K
  let G (x : E) := ‖gradient U x‖
  have hD : MemLp D 2 P := by
    refine ((hμ.comp_measurePreserving hx).sub (hπ.comp_measurePreserving hy)).ae_eq ?_
    exact ae_of_all _ fun z ↦ sub_sub_sub_cancel_right z.1 z.2 c
  have hM := scoreSecant_mem U L hconv hU hLip hZ c hk
  have hG := (memLp_gradient_gibbsMeasure U L hU hLip hZ).norm
  have hm : MemLp (fun z ↦ M z.2) 2 P := hM.comp_measurePreserving hy
  have hg : MemLp (fun z ↦ G z.2) 2 P := hG.comp_measurePreserving hy
  have hb (y) : 0 ≤ scoreMajorant U L c y := by unfold scoreMajorant; positivity
  have hu (y) : 0 ≤ M y := (scoreSecant_spec hb (scoreMajorant_bound U L hLip c) hk y).1
  have hw : Real.sqrt (∫ z, ‖D z‖ ^ 2 ∂P) = w := by
    change _ = lpNorm D 2 P
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hD.aestronglyMeasurable,
      Real.sqrt_eq_rpow]
    norm_num [Real.rpow_two]
  have hmi : (∫ z : E × E, M z.2 ^ 2 ∂P) = ∫ z, M z ^ 2 ∂π := by
    have hi : AEStronglyMeasurable (fun z ↦ M z ^ 2) π := hM.integrable_sq.aestronglyMeasurable
    rw [← hy.map_eq] at hi ⊢
    exact (integral_map hy.measurable.aemeasurable hi).symm
  have hgi : (∫ z : E × E, G z.2 ^ 2 ∂P) = ∫ z, G z ^ 2 ∂π := by
    have hi : AEStronglyMeasurable (fun z ↦ G z ^ 2) π := hG.integrable_sq.aestronglyMeasurable
    rw [← hy.map_eq] at hi ⊢
    exact (integral_map hy.measurable.aemeasurable hi).symm
  have hmc := score_integral_cs hm hD.norm (fun z ↦ hu z.2) (fun _ ↦ norm_nonneg _)
  have hgc := score_integral_cs hg hD.norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  rw [hmi, hw] at hmc
  rw [hgi, hw] at hgc
  have hw' : w ^ 2 = ∫ z, ‖D z‖ ^ 2 ∂P := by
    rw [← hw, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  obtain ⟨ha, ha'⟩ := score_virial_map U L hLip c h μ hμ hx
  obtain ⟨hd, hd'⟩ := score_virial_map U L hLip c h π hπ hy
  have h₁ : Integrable (fun z ↦ M z.2 * ‖D z‖) P := hm.integrable_mul hD.norm
  have h₂ : Integrable (fun z ↦ h * (L : ℝ) * (G z.2 * ‖D z‖)) P :=
    (hg.integrable_mul hD.norm).const_mul (h * (L : ℝ))
  have h₃ := (hD.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul K
  have h₄ : Integrable (fun z ↦ M z.2 * ‖D z‖ + h * (L : ℝ) * (G z.2 * ‖D z‖)) P :=
    h₁.add h₂
  have hm' := integral_mono (ha.sub hd) (h₄.add h₃)
    (fun z ↦ score_pointwise U L hLip c hk hh z.1 z.2)
  simp only [Pi.sub_apply, Pi.add_apply, integral_sub ha hd, ha', hd',
    integral_add h₄ h₃, integral_add h₁ h₂, integral_const_mul, ← hw'] at hm'
  unfold scoreSecantRMS scoreEnergy
  linarith only [hm', hmc, mul_le_mul_of_nonneg_left hgc (show 0 ≤ h * (L : ℝ) by positivity)]

/-- A modified radial score changes at first order with the penalized
secant norm, plus a quadratic transport remainder. -/
theorem score_secant_transport (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (μ : Measure E) [IsProbabilityMeasure μ] (hμ : MemLp (fun x ↦ x - c) 2 μ)
    {K h ε : ℝ} (hk : (L : ℝ) ≤ K) (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (hacc : wasserstein2 μ (gibbsMeasure U) ≤ ENNReal.ofReal ε) :
    scoreVirial U c h μ ≤ (Module.finrank ℝ E : ℝ) - h / 2 * scoreEnergy U +
      ((scoreSecantRMS U c K + h * (L : ℝ) * Real.sqrt (scoreEnergy U)) * ε + K * ε ^ 2) := by
  let A := scoreSecantRMS U c K + h * (L : ℝ) * Real.sqrt (scoreEnergy U)
  have hA : 0 ≤ A := by unfold A scoreSecantRMS; positivity
  have hk' := L.coe_nonneg.trans hk
  let f (r : ℝ) := A * r + K * r ^ 2
  have hc : Continuous f := by unfold f; fun_prop
  have hu : scoreVirial U c h μ - scoreVirial U c h (gibbsMeasure U) ≤ f ε := by
    refine ge_of_tendsto (hc.continuousWithinAt (s := Ioi ε)) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have he : ε < r := hr
    have h' : wasserstein2 μ (gibbsMeasure U) < ENNReal.ofReal r :=
      hacc.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hε.trans_lt he)).mpr he)
    obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp h'
    have hw := ENNReal.toReal_mono ENNReal.ofReal_ne_top hγ.le
    rw [ENNReal.toReal_ofReal (hε.trans he.le)] at hw
    refine (score_secant_coupling U L hconv hU hLip hZ c μ hμ hk hh γ).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left hw hA)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hw 2) hk')
  rw [sub_le_iff_le_add', scoreVirial, scoreVirial,
    gibbs_score_virial U L hconv hU hLip hZ c] at hu
  exact hu

/-- Finite-step inequality for every persistent run. -/
theorem convex_ula_score_secant (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (μ : Measure E) [IsProbabilityMeasure μ] {K h ε : ℝ}
    (hk : (L : ℝ) ≤ K) (hh : 0 < h) (hε : 0 < ε) (N : ℕ)
    (hacc : ∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] μ)
      (gibbsMeasure U) ≤ ENNReal.ofReal ε) :
    h * scoreEnergy U / 2 ≤
      (scoreSecantRMS U c K + h * (L : ℝ) * Real.sqrt (scoreEnergy U)) * ε + K * ε ^ 2 := by
  let S := (Real.sqrt (scoreMoment U c) + ε) ^ 2
  let B := (scoreSecantRMS U c K + h * (L : ℝ) * Real.sqrt (scoreEnergy U)) * ε + K * ε ^ 2
  let ν (i : ℕ) := (ulaLawStep U h)^[N + i] μ
  let M (i : ℕ) := ∫ x, ‖x - c‖ ^ 2 ∂ν i
  have hπ : MemLp (fun x : E ↦ x - c) 2 (gibbsMeasure U) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (convex_gibbs_integrable_norm_pow U hU.continuous hconv hZ c 2)
  have hmc (i : ℕ) : MemLp (fun x : E ↦ x - c) 2 (ν i) ∧ M i ≤ S :=
    moment_of_accuracy c hπ hε (hacc _ (Nat.le_add_right N i))
  have hS : 0 < S := by unfold S; positivity
  have hg (i : ℕ) : S * M i + S * (2 * h * (h * scoreEnergy U / 2 - B)) ≤
      S * M (i + 1) := by
    have : IsProbabilityMeasure (ν i) := ulaLawStep_iterate_isProbability U L hLip h μ (N + i)
    have hc := score_secant_transport U L hconv hU hLip hZ c (ν i) (hmc i).1 hk
      hh.le hε.le (hacc _ (Nat.le_add_right N i))
    have htest : h * scoreEnergy U / 2 - B ≤
        (Module.finrank ℝ E : ℝ) - scoreVirial U c h (ν i) := by
      unfold B
      linarith only [hc]
    have hn : ν (i + 1) = ulaLawStep U h (ν i) := by
      unfold ν
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
    unfold M
    rw [hn, scoreVirial_increment U L hLip c hh _ (hmc i).1, mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htest (by positivity)) hS.le)
  have hu := bounded_increments hS (fun i ↦ (hmc i).2) hg
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right
    (nonpos_of_mul_nonpos_right hu hS) (by positivity : 0 < 2 * h))

end ULA.Convex
