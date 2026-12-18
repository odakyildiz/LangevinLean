import UnadjustedLangevin.Convex.ScoreBiasTransport

set_option linter.style.header false

/-! # A lower bound on stationary bias for each strongly convex potential

The Gibbs and stationary Euler identities differ by half the step times the
gradient energy. Estimate the difference in radial scores using the gradient
on the Euler side and the displacement on the Gibbs side. Keeping those two
moments separate gives the Gaussian first-order coefficient when m = L.
-/

noncomputable section
open MeasureTheory Set ULA.Convex
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ULA.StrongConvex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The squared gradient dominates m times its radial component under any
law with finite second moment. No invariance assumption is required. -/
theorem gradient_energy_lower (U : E → ℝ) (m : ℝ) (hm : 0 < m)
    (hs : StrongConvexOn univ m U) (hU : Differentiable ℝ U)
    (L : ℝ≥0) (hl : LipschitzWith L (gradient U)) (c : E) (hc : IsMinOn U univ c)
    (ν : Measure E) [IsProbabilityMeasure ν] (hMom : MemLp (fun x : E ↦ x - c) 2 ν) :
    m * (∫ x, ⟪gradient U x, x - c⟫ ∂ν) ≤ ∫ x, ‖gradient U x‖ ^ 2 ∂ν := by
  have hcrit : gradient U c = 0 := by
    rw [gradient, hc.isLocalMin Filter.univ_mem |>.fderiv_eq_zero, map_zero]
  rw [← integral_const_mul]
  refine integral_mono ((score_pairing_integrable U L hl c ν hMom).const_mul m)
    (score_gradient_mem U L hl c ν hMom).norm.integrable_sq fun x ↦ ?_
  have hmono := strong_gradient_monotone hU hs x c
  rw [hcrit, sub_zero] at hmono
  have hsq := sq_nonneg (‖gradient U x‖ - m * ‖x - c‖)
  nlinarith only [hsq, mul_le_mul_of_nonneg_left hmono hm.le,
    mul_le_mul_of_nonneg_left (real_inner_le_norm (gradient U x) (x - c)) hm.le]

/-- Integration of strong monotonicity against the Gibbs law bounds its
second moment about the minimizer by d/m. -/
theorem gibbs_mode_second_moment (U : E → ℝ) (m : ℝ) (hm : 0 < m)
    (hs : StrongConvexOn univ m U) (hU : Differentiable ℝ U)
    (L : ℝ≥0) (hl : LipschitzWith L (gradient U)) (c : E) (hc : IsMinOn U univ c) :
    (∫ x, ‖x - c‖ ^ 2 ∂gibbsMeasure U) ≤ (d : ℝ) / m := by
  have := isProbabilityMeasure_gibbsMeasure U m hm hU hs
  have hcrit : gradient U c = 0 := by
    rw [gradient, hc.isLocalMin Filter.univ_mem |>.fderiv_eq_zero, map_zero]
  have hπ := memLp_sub_const_gibbsMeasure U m hm hU hs c
  have hid := convex_gibbs_integral_radial_score U L (hs.strictConvexOn hm).convexOn
    hU hl (gibbsPartition_ne_top U m hm hU hs) c hcrit
  rw [finrank_euclideanSpace_fin] at hid
  rw [le_div_iff₀ hm, mul_comm, ← integral_const_mul, ← hid]
  refine integral_mono (hπ.norm.integrable_sq.const_mul m)
    (score_pairing_integrable U L hl c _ hπ) fun x ↦ ?_
  simpa only [hcrit, sub_zero] using strong_gradient_monotone hU hs x c

/-- Cauchy–Schwarz for a function of one marginal and the difference of
a coupled pair. The second factor is exactly its quadratic transport cost. -/
private lemma paired_norm_product {μ : Measure E} {P : Measure (E × E)}
    {p : E × E → E} (hp : MeasurePreserving p P μ) (F : E → E)
    (hf : MemLp F 2 μ) (hD : MemLp (fun z : E × E ↦ z.1 - z.2) 2 P) :
    (∫ z, ‖F (p z)‖ * ‖z.1 - z.2‖ ∂P) ≤
      Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂μ) * (couplingCost P).toReal := by
  let D (z : E × E) := z.1 - z.2
  have hcs : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hf' : MemLp (fun z ↦ ‖F (p z)‖) (ENNReal.ofReal 2) P := by
    simpa only [ENNReal.ofReal_ofNat, Function.comp_def] using (hf.comp_measurePreserving hp).norm
  have hd' : MemLp (fun z ↦ ‖D z‖) (ENNReal.ofReal 2) P := by
    simpa only [ENNReal.ofReal_ofNat] using hD.norm
  have hmap : (∫ z, ‖F (p z)‖ ^ 2 ∂P) = ∫ x, ‖F x‖ ^ 2 ∂μ := by
    have hi := hf.norm.integrable_sq.aestronglyMeasurable
    rw [← hp.map_eq] at hi ⊢
    exact (integral_map hp.measurable.aemeasurable hi).symm
  have hc : (couplingCost P).toReal = Real.sqrt (∫ z, ‖D z‖ ^ 2 ∂P) := by
    change lpNorm D 2 P = _
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
      hD.aestronglyMeasurable, Real.sqrt_eq_rpow]
    norm_num [Real.rpow_two, D]
  rw [hc, ← hmap]
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using
    integral_mul_le_Lp_mul_Lq_of_nonneg hcs
      (ae_of_all _ fun z ↦ norm_nonneg (F (p z))) (ae_of_all _ fun z ↦ norm_nonneg (D z)) hf' hd'

set_option maxHeartbeats 2200000 in
-- The transport computation carries both marginals and their product integrals.
/-- In the score difference, retain the gradient under the first law and
the centered position under the second law. This avoids using a common
second-moment bound for both marginals. -/
theorem radial_gap_coupling (U : E → ℝ) (L : ℝ≥0) (hl : LipschitzWith L (gradient U))
    (c : E) (ν π : Measure E) [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    (hν : MemLp (fun x : E ↦ x - c) 2 ν) (hπ : MemLp (fun x : E ↦ x - c) 2 π)
    (γ : Coupling ν π) :
    (∫ x, ⟪gradient U x, x - c⟫ ∂ν) - (∫ y, ⟪gradient U y, y - c⟫ ∂π) ≤
      (Real.sqrt (∫ x, ‖gradient U x‖ ^ 2 ∂ν) +
        (L : ℝ) * Real.sqrt (∫ y, ‖y - c‖ ^ 2 ∂π)) * (couplingCost γ.joint).toReal := by
  let P := γ.joint
  let S (x : E) := ⟪gradient U x, x - c⟫
  let D (z : E × E) := z.1 - z.2
  have hx : MeasurePreserving Prod.fst P ν := ⟨measurable_fst, γ.fst⟩
  have hy : MeasurePreserving Prod.snd P π := ⟨measurable_snd, γ.snd⟩
  have hD : MemLp D 2 P := by
    refine ((hν.comp_measurePreserving hx).sub (hπ.comp_measurePreserving hy)).ae_eq ?_
    exact ae_of_all _ fun z ↦ sub_sub_sub_cancel_right z.1 z.2 c
  have hG := score_gradient_mem U L hl c ν hν
  have h₁ : Integrable (fun z : E × E ↦ S z.1) P :=
    hx.integrable_comp_of_integrable (score_pairing_integrable U L hl c ν hν)
  have h₂ : Integrable (fun z : E × E ↦ S z.2) P :=
    hy.integrable_comp_of_integrable (score_pairing_integrable U L hl c π hπ)
  have hS : Continuous S := hl.continuous.inner (continuous_id.sub continuous_const)
  have h₃ : Integrable (fun z : E × E ↦ ‖gradient U z.1‖ * ‖D z‖) P :=
    (hG.comp_measurePreserving hx).norm.integrable_mul hD.norm
  have h₄ : Integrable (fun z : E × E ↦ (L : ℝ) * (‖z.2 - c‖ * ‖D z‖)) P :=
    ((hπ.comp_measurePreserving hy).norm.integrable_mul hD.norm).const_mul _
  have hp (x y : E) : S x - S y ≤
      ‖gradient U x‖ * ‖x - y‖ + (L : ℝ) * (‖y - c‖ * ‖x - y‖) := by
    have hsplit : S x - S y =
        ⟪gradient U x, x - y⟫ + ⟪gradient U x - gradient U y, y - c⟫ := by
      simp only [S, inner_sub_left, inner_sub_right]
      ring
    rw [hsplit]
    refine add_le_add (real_inner_le_norm ..) ((real_inner_le_norm ..).trans ?_)
    rw [mul_comm ‖y - c‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hl.norm_sub_le x y) (norm_nonneg _)
  have hmap₁ : (∫ z : E × E, S z.1 ∂P) = ∫ x, S x ∂ν := by
    rw [← hx.map_eq]
    exact (integral_map hx.measurable.aemeasurable hS.aestronglyMeasurable).symm
  have hmap₂ : (∫ z : E × E, S z.2 ∂P) = ∫ y, S y ∂π := by
    rw [← hy.map_eq]
    exact (integral_map hy.measurable.aemeasurable hS.aestronglyMeasurable).symm
  have hbound : (∫ z : E × E, S z.1 - S z.2 ∂P) ≤
      ∫ z : E × E, ‖gradient U z.1‖ * ‖D z‖ + (L : ℝ) * (‖z.2 - c‖ * ‖D z‖) ∂P :=
    integral_mono (h₁.sub h₂) (h₃.add h₄) fun z ↦ hp z.1 z.2
  rw [integral_sub h₁ h₂, hmap₁, hmap₂, integral_add h₃ h₄, integral_const_mul] at hbound
  rw [add_mul, mul_assoc (L : ℝ)]
  refine hbound.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg))
  · exact paired_norm_product hx (gradient U) hG hD
  · exact paired_norm_product hy (fun y ↦ y - c) hπ hD

/-- Wasserstein accuracy controls the difference between the radial score
of a law and the Gibbs value d. -/
theorem radial_gap_le (U : E → ℝ) (m : ℝ) (hm : 0 < m)
    (hs : StrongConvexOn univ m U) (hU : Differentiable ℝ U)
    (L : ℝ≥0) (hl : LipschitzWith L (gradient U)) (c : E) (hc : IsMinOn U univ c)
    (ν : Measure E) [IsProbabilityMeasure ν] (hMom : MemLp (fun x : E ↦ x - c) 2 ν)
    (ε : ℝ) (he : 0 ≤ ε) (hacc : wasserstein2 ν (gibbsMeasure U) ≤ ENNReal.ofReal ε) :
    (∫ x, ⟪gradient U x, x - c⟫ ∂ν) - d ≤
      (Real.sqrt (∫ x, ‖gradient U x‖ ^ 2 ∂ν) + (L : ℝ) * Real.sqrt ((d : ℝ) / m)) * ε := by
  have := isProbabilityMeasure_gibbsMeasure U m hm hU hs
  have hπ := memLp_sub_const_gibbsMeasure U m hm hU hs c
  have hid := gibbs_score_virial U L (hs.strictConvexOn hm).convexOn hU hl
    (gibbsPartition_ne_top U m hm hU hs) c
  rw [finrank_euclideanSpace_fin] at hid
  have hM := gibbs_mode_second_moment U m hm hs hU L hl c hc
  let K := Real.sqrt (∫ x, ‖gradient U x‖ ^ 2 ∂ν) + (L : ℝ) * Real.sqrt ((d : ℝ) / m)
  have hk : Continuous (fun r : ℝ ↦ K * r) := continuous_const.mul continuous_id
  refine ge_of_tendsto (hk.continuousWithinAt (s := Ioi ε)) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have her : ε < r := hr
  have hw := hacc.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (he.trans_lt her)).mpr her)
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp hw
  have hcost := ENNReal.toReal_mono ENNReal.ofReal_ne_top hγ.le
  rw [ENNReal.toReal_ofReal (he.trans her.le)] at hcost
  have hb := radial_gap_coupling U L hl c ν _ hMom hπ γ
  rw [hid] at hb
  exact hb.trans (mul_le_mul (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM) L.coe_nonneg)) hcost
    ENNReal.toReal_nonneg (by unfold K; positivity))

/-- A radial discrepancy controlled by transport forces a positive error
once the gradient energy exceeds md. -/
theorem bias_of_energy {m L d h q w : ℝ} (hm : 0 < m) (hL : 0 ≤ L)
    (hd : 0 < d) (hh : 0 < h) (hq : 0 ≤ q) (hw : 0 ≤ w) (hbound : m * d ≤ q ^ 2)
    (hgap : h / 2 * q ^ 2 ≤ (q + L * Real.sqrt (d / m)) * w) :
    m * Real.sqrt m / (2 * (m + L)) * Real.sqrt d * h ≤ w := by
  have hq₁ : Real.sqrt m * Real.sqrt d ≤ q := by
    rw [← Real.sqrt_mul hm.le, Real.sqrt_le_iff]
    exact ⟨hq, hbound⟩
  have hq₀ : 0 < q := lt_of_lt_of_le (by positivity) hq₁
  have hs : m * Real.sqrt (d / m) ≤ q := by
    rw [Real.sqrt_div hd.le]
    calc
      _ = Real.sqrt m * Real.sqrt d := by
        field_simp
        rw [Real.sq_sqrt hm.le]
      _ ≤ _ := hq₁
  have hk : m * (q + L * Real.sqrt (d / m)) ≤ (m + L) * q := by
    linarith only [mul_le_mul_of_nonneg_left hs hL]
  have hqw := mul_le_mul_of_nonneg_left hgap hm.le
  rw [← mul_assoc m _ w] at hqw
  have hw' := hqw.trans (mul_le_mul_of_nonneg_right hk hw)
  have hlast : m * h / 2 * q ≤ (m + L) * w := by
    apply (mul_le_mul_iff_right₀ hq₀).mp
    linarith only [hw']
  have hgoal := (mul_le_mul_of_nonneg_left hq₁
    (show 0 ≤ m * h / 2 by positivity)).trans hlast
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hgoal]

variable [NeZero d]

/-- Every invariant ULA law of finite second moment has a positive stationary
bias at any positive step. The coefficient depends only on curvature bounds. -/
theorem stationary_bias_lower_real (U : E → ℝ) (m : ℝ) (hm : 0 < m)
    (hs : StrongConvexOn univ m U) (hU : Differentiable ℝ U)
    (L : ℝ≥0) (hl : LipschitzWith L (gradient U)) (c : E) (hc : IsMinOn U univ c)
    (h : ℝ) (hh : 0 < h) (ν : Measure E) [IsProbabilityMeasure ν]
    (hinv : ulaLawStep U h ν = ν) (hMom : MemLp (id : E → E) 2 ν) :
    m * Real.sqrt m / (2 * (m + (L : ℝ))) * Real.sqrt d * h ≤
      wasserstein2Real ν (gibbsMeasure U) := by
  have := isProbabilityMeasure_gibbsMeasure U m hm hU hs
  have hf := wasserstein2_ne_top_of_memLp ν _ hMom (memLp_id_gibbsMeasure U m hm hU hs)
  have hν : MemLp (fun x : E ↦ x - c) 2 ν := hMom.sub (memLp_const c)
  have hcrit : gradient U c = 0 := by
    rw [gradient, hc.isLocalMin Filter.univ_mem |>.fderiv_eq_zero, map_zero]
  let G := ∫ x, ‖gradient U x‖ ^ 2 ∂ν
  have hG : 0 ≤ G := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hid := convex_ula_invariant_radial_score U L hl c hcrit h hh ν hinv hν
  rw [finrank_euclideanSpace_fin] at hid
  have hq := gradient_energy_lower U m hm hs hU L hl c hc ν hν
  have hgap := radial_gap_le U m hm hs hU L hl c hc ν hν
    (wasserstein2Real ν (gibbsMeasure U)) ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hf).symm.le
  rw [hid] at hq hgap
  refine bias_of_energy hm L.coe_nonneg (Nat.cast_pos.mpr (NeZero.pos d)) hh
    (Real.sqrt_nonneg G) ENNReal.toReal_nonneg ?_ ?_
  · rw [Real.sq_sqrt hG]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (show 0 ≤ h / 2 * G by positivity)) hm.le).trans hq
  · rw [Real.sq_sqrt hG]
    rwa [add_sub_cancel_left] at hgap

/-- The bound applies to every invariant probability law. Finite transport
distance to the Gibbs law already supplies the required second moment. -/
theorem stationary_bias_lower (U : E → ℝ) (m : ℝ) (hm : 0 < m)
    (hs : StrongConvexOn univ m U) (hU : Differentiable ℝ U)
    (L : ℝ≥0) (hl : LipschitzWith L (gradient U)) (c : E) (hc : IsMinOn U univ c)
    (h : ℝ) (hh : 0 < h) (ν : Measure E) [IsProbabilityMeasure ν]
    (hinv : ulaLawStep U h ν = ν) :
    ENNReal.ofReal (m * Real.sqrt m / (2 * (m + (L : ℝ))) * Real.sqrt d * h) ≤
      wasserstein2 ν (gibbsMeasure U) := by
  by_cases hf : wasserstein2 ν (gibbsMeasure U) = ⊤
  · rw [hf]
    exact le_top
  have hν := memLp_id_of_wasserstein2_ne_top ν _ hf (memLp_id_gibbsMeasure U m hm hU hs)
  exact (ENNReal.ofReal_le_ofReal
    (stationary_bias_lower_real U m hm hs hU L hl c hc h hh ν hinv hν)).trans
    (ENNReal.ofReal_toReal hf).le

end ULA.StrongConvex
