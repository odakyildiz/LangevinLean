import UnadjustedLangevin.Convex.ColdBump
import UnadjustedLangevin.Convex.UniformBound
import UnadjustedLangevin.LSI.GaussianDrift

set_option linter.style.header false

/-! # Localization of cold iterates at short physical times

A bounded Lipschitz cutoff has small expectation under the Gibbs law but large
expectation at every short time, uniformly over starts close to a prescribed
point. The second moment about the noiseless gradient path costs at most
twice the physical time times the dimension.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal NNReal

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Radius of the quadratic cutoff whose mass, even under the maximum
Gibbs density, is at most one quarter. -/
def coldCutoffRadius (U : E → ℝ) (c : E) : ℝ :=
  let d := (Fintype.card ι : ℝ)
  let p := (gibbsPartition U).toReal⁻¹ * Real.exp (-U c)
  ((d + 2) / (8 * p * volume.real (ball (0 : E) 1))) ^ d⁻¹

def coldCutoffLip (U : E → ℝ) (c : E) : ℝ≥0 := (2 / coldCutoffRadius U c).toNNReal

/-- The positive time at which the deterministic motion plus the noise
radius reaches half the support radius. -/
def coldStayTime (U : E → ℝ) (c x : E) : ℝ :=
  let d := (Fintype.card ι : ℝ)
  let R := coldCutoffRadius U c
  let a := ‖gradient U x‖
  R ^ 2 / (4 * (d + R * a / 2 + Real.sqrt (d ^ 2 + d * R * a + R ^ 2 / 4)))

private def coldCap (x : E) (R : ℝ) (z : E) : ℝ :=
  (R ^ 2)⁻¹ * max (R ^ 2 - ‖z - x‖ ^ 2) 0

private lemma cold_cap_lip_one (x : E) {R : ℝ} (hR : 0 < R) (z w : E) :
    coldCap x R z - coldCap x R w ≤ 2 / R * ‖z - w‖ := by
  have hd : ‖w - x‖ - ‖z - x‖ ≤ ‖z - w‖ := by
    rw [norm_sub_rev z w]
    linarith only [norm_sub_le_norm_sub_add_norm_sub w z x]
  have h : max (R ^ 2 - ‖z - x‖ ^ 2) 0 - max (R ^ 2 - ‖w - x‖ ^ 2) 0 ≤
      2 * R * ‖z - w‖ := by
    have hb : 0 ≤ 2 * R * ‖z - w‖ := by positivity
    have hm := mul_le_mul_of_nonneg_left hd hR.le
    rcases le_total R ‖z - x‖ with hz | hz
    · rw [max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ hR.le hz 2))]
      linarith only [hb, le_max_right (R ^ 2 - ‖w - x‖ ^ 2) 0]
    rw [max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hz 2))]
    rcases le_total R ‖w - x‖ with hw | hw
    · linarith only [le_max_right (R ^ 2 - ‖w - x‖ ^ 2) 0, hm, sq_nonneg (R - ‖z - x‖),
        mul_le_mul_of_nonneg_left hw hR.le]
    rw [max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hw 2))]
    have hsum : ‖w - x‖ + ‖z - x‖ ≤ 2 * R := by linarith only [hz, hw]
    linarith only [mul_le_mul_of_nonneg_right hd
      (add_nonneg (norm_nonneg (w-x)) (norm_nonneg (z-x))),
      mul_le_mul_of_nonneg_right hsum (norm_nonneg (z-w))]
  unfold coldCap
  rw [← mul_sub]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (R ^ 2)⁻¹)).trans_eq
    (by field_simp)

private lemma cold_cap_lip (x : E) {R : ℝ} (hR : 0 < R) :
    LipschitzWith (2 / R).toNNReal (coldCap x R) ∧ ∀ z, ‖coldCap x R z‖ ≤ 1 := by
  constructor
  · rw [lipschitzWith_iff_norm_sub_le]
    intro z w
    rw [Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)]
    apply abs_sub_le_iff.mpr
    exact ⟨cold_cap_lip_one x hR z w,
      (cold_cap_lip_one x hR w z).trans_eq (by rw [norm_sub_rev w z])⟩
  · intro z
    unfold coldCap
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (le_max_right _ _))]
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact max_le (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)

private lemma cold_cap_mass [Nonempty ι] (U : E → ℝ) (hU : Differentiable ℝ U)
    (hZ : gibbsPartition U ≠ ⊤) (x c : E) (hm : IsMinOn U univ c) :
    let R := coldCutoffRadius U c
    0 < R ∧ (∫ z, coldCap x R z ∂gibbsMeasure U) ≤ 1 / 4 := by
  intro R
  have hvol : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  have hZp : 0 < (gibbsPartition U).toReal :=
    ENNReal.toReal_pos (gibbsPartition_pos U hU).ne' hZ
  have hR : 0 < R := by dsimp [R, coldCutoffRadius]; positivity
  refine ⟨hR, ?_⟩
  have hi := cold_cap_integrable x R hR 2 (fun z ↦ Real.exp (-U z))
    (Real.continuous_exp.comp hU.continuous.neg)
  have hj := cold_cap_integrable x R hR 2 (fun _ ↦ Real.exp (-U c)) continuous_const
  have hle : (∫ z, Real.exp (-U z) * max (R ^ 2 - ‖z - x‖ ^ 2) 0) ≤
      ∫ z, Real.exp (-U c) * max (R ^ 2 - ‖z - x‖ ^ 2) 0 :=
    integral_mono hi hj fun z ↦ mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (hm (mem_univ z)))) (le_max_right _ _)
  rw [integral_const_mul, cold_cap_integral x R hR 2, pow_add] at hle
  have he : R ^ Fintype.card ι = ((Fintype.card ι : ℝ) + 2) /
      (8 * ((gibbsPartition U).toReal⁻¹ * Real.exp (-U c)) * volume.real (ball (0 : E) 1)) :=
    Real.rpow_inv_natCast_pow (by positivity) Fintype.card_pos.ne'
  rw [he] at hle
  unfold coldCap
  rw [integral_const_mul, integral_gibbs_eq_weighted U hU, ENNReal.toReal_inv]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle
    (inv_nonneg.mpr hZp.le)) (by positivity : 0 ≤ (R ^ 2)⁻¹)).trans_eq ?_
  push_cast
  field_simp
  ring

private lemma cold_stay_time_exact {R d a : ℝ} (hR : 0 < R) (hd : 0 < d) (ha : 0 ≤ a) :
    let s := R ^ 2 / (4 * (d + R * a / 2 + Real.sqrt (d ^ 2 + d * R * a + R ^ 2 / 4)))
    0 < s ∧ 0 < R / 2 - s * a ∧ s ^ 2 + 2 * s * d = (R / 2 - s * a) ^ 2 := by
  intro s
  let D := d + R * a / 2
  let J := Real.sqrt (d ^ 2 + d * R * a + R ^ 2 / 4)
  have hD : 0 < D + J := by unfold D J; positivity
  have hs : 0 < s := by unfold s; positivity
  have he : s * (D + J) = R ^ 2 / 4 := by
    change R ^ 2 / (4 * (D + J)) * (D + J) = _
    field_simp
  have hj : J ^ 2 = d ^ 2 + d * R * a + R ^ 2 / 4 := Real.sq_sqrt (by positivity)
  have hsub : D - J = (a ^ 2 - 1) * s := by
    apply mul_right_cancel₀ hD.ne'
    rw [mul_assoc, he]
    unfold D
    linarith only [hj]
  refine ⟨hs, ?_, ?_⟩
  · have hJ : 0 ≤ J := Real.sqrt_nonneg _
    have hlt : s * (R * a / 2) < s * (D + J) := by
      gcongr
      unfold D
      linarith only [hJ,hd]
    apply pos_of_mul_pos_right _ hR.le
    linarith only [he, hlt]
  · have hex := congrArg (fun y ↦ s * y) hsub
    unfold D at he hex
    linarith only [he, hex]

private lemma cold_cap_stay (μ : Measure E) [IsProbabilityMeasure μ]
    (x y : E) {b R : ℝ} (hR : 0 < R) (hb : 0 < b) (hb' : b ≤ R / 2)
    (hy : ‖y - x‖ ≤ R / 2 - b) (hm : MemLp (fun a ↦ a - y) 2 μ)
    (hQ : (∫ a, ‖a - y‖ ^ 2 ∂μ) ≤ b ^ 2) :
    3 / 4 ≤ ∫ z, coldCap x R z ∂μ := by
  have hi : Integrable (coldCap x R) μ := (integrable_const (1 : ℝ)).mono'
    (cold_cap_lip x hR).1.continuous.aestronglyMeasurable (ae_of_all _ (cold_cap_lip x hR).2)
  let C := b * R ^ 2 - R / 2 * (b * (R / 2 - b))
  have hsq := hm.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hineq (z : E) : C - R / 2 * ‖z - y‖ ^ 2 ≤ b * R ^ 2 * coldCap x R z := by
    have hnorm : ‖z - x‖ ≤ ‖z - y‖ + (R / 2 - b) :=
      (norm_sub_le_norm_sub_add_norm_sub z y x).trans (add_le_add le_rfl hy)
    have hl : b * ‖z - x‖ ^ 2 ≤ R / 2 * (‖z - y‖ ^ 2 + b * (R / 2 - b)) := by
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hb.le,
        mul_nonneg (sub_nonneg.mpr hb') (sq_nonneg (‖z - y‖ - b))]
    unfold coldCap C
    rw [← mul_assoc (b * R ^ 2), mul_inv_cancel_right₀ (by positivity : R ^ 2 ≠ 0)]
    linarith only [hl,
      mul_le_mul_of_nonneg_left (le_max_left (R ^ 2 - ‖z - x‖ ^ 2) 0) hb.le]
  have h := integral_mono ((integrable_const C).sub (hsq.const_mul (R / 2)))
    (hi.const_mul (b * R ^ 2)) hineq
  simp only [Pi.sub_apply, integral_sub (integrable_const C) (hsq.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul] at h
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < b * R ^ 2)).mp
  unfold C at h
  linarith only [h, mul_le_mul_of_nonneg_left hQ hR.le]

private theorem cold_tracking_step (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (μ : Measure E) [IsProbabilityMeasure μ] (y : E)
    (hm : MemLp (fun z ↦ z - y) 2 μ) :
    (∫ z, ‖z - (y - h • gradient U y)‖ ^ 2 ∂ulaLawStep U h μ) ≤
      (∫ z, ‖z - y‖ ^ 2 ∂μ) + 2 * h * (Module.finrank ℝ E : ℝ) := by
  let D (z : E) := z - h • gradient U z - (y - h • gradient U y)
  have hD (z : E) : ‖D z‖ ≤ ‖z - y‖ := by
    simpa only [malaProposal, add_sub_add_right_eq_sub, D] using
      convex_proposal_nonexpansive U L hconv hU hLip hh.le (by linarith) z y 0
  have hmD : MemLp D 2 μ := by
    have hc := hLip.continuous
    exact hm.mono (by unfold D; fun_prop) (ae_of_all _ hD)
  rw [ulaLawStep, integral_map (malaProposal_measurable U h L hLip).aemeasurable (by fun_prop)]
  calc
    _ = ∫ p : E × E, ‖(1 : ℝ) • D p.1 + Real.sqrt (2 * h) • p.2‖ ^ 2
        ∂μ.prod (stdGaussian E) := by
      apply integral_congr_ae
      refine ae_of_all _ fun p ↦ ?_
      simp only [malaProposal, D, one_smul]
      rw [add_sub_right_comm]
    _ = (∫ z, ‖D z‖ ^ 2 ∂μ) + 2 * h * (Module.finrank ℝ E : ℝ) := by
      rw [ULA.LSI.integral_norm_sq_affine_stdGaussian μ D hmD, one_pow, one_mul,
        Real.sq_sqrt (by positivity)]
    _ ≤ _ := by
      apply add_le_add_left
      exact integral_mono (hmD.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
        (hm.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
        (fun z ↦ pow_le_pow_left₀ (norm_nonneg _) (hD z) 2)

/-- A deterministic trajectory controls the second moment about its endpoint. -/
theorem cold_tracking (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (x z : E) (n : ℕ) :
    let μ := (ulaLawStep U h)^[n] (Measure.dirac z)
    ∃ y : E, MemLp (fun a ↦ a - y) 2 μ ∧ ‖y - x‖ ≤ n * h * ‖gradient U x‖ ∧
      (∫ a, ‖a - y‖ ^ 2 ∂μ) ≤ ‖z - x‖ ^ 2 + 2 * (n * h) * (Module.finrank ℝ E : ℝ) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply]
    refine ⟨x, MemLp.of_bound (by fun_prop) ‖z - x‖ (by simp [ae_dirac_eq]), ?_, ?_⟩ <;> simp
  | succ n ih =>
    let μ := (ulaLawStep U h)^[n] (Measure.dirac z)
    have : IsProbabilityMeasure μ := ulaLawStep_iterate_isProbability U L hLip h _ n
    obtain ⟨y, hm, hy, hM⟩ := ih
    let F (a : E) := a - h • gradient U a
    rw [Function.iterate_succ_apply']
    refine ⟨F y, ?_, ?_, ?_⟩
    · have hμ : MemLp (fun a : E ↦ a) 2 μ := by
        simpa only [Pi.add_def, sub_add_cancel] using hm.add (memLp_const y)
      have : IsProbabilityMeasure (ulaLawStep U h μ) := by
        simpa only [Function.iterate_one] using ulaLawStep_iterate_isProbability U L hLip h μ 1
      exact (ulaLawStep_memLp_two U L hLip h μ hμ).sub (memLp_const (F y))
    · have hc : ‖F y - F x‖ ≤ ‖y - x‖ := by
        simpa only [malaProposal, add_sub_add_right_eq_sub, F] using
          convex_proposal_nonexpansive U L hconv hU hLip hh.le (by linarith) y x 0
      have hfx : ‖F x - x‖ = h * ‖gradient U x‖ := by
        rw [show F x - x = -(h • gradient U x) by unfold F; abel,
          norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
      push_cast
      exact (norm_sub_le_norm_sub_add_norm_sub (F y) (F x) x).trans
        ((add_le_add (hc.trans hy) hfx.le).trans_eq (by ring))
    · refine (cold_tracking_step U L hconv hU hLip hh hstep μ y hm).trans ?_
      push_cast
      exact (add_le_add_left hM _).trans_eq (by ring)

/-- Explicit localization at short times. The quadratic cutoff has Gibbs
expectation at most one quarter by radial integration. -/
theorem convex_gibbs_ula_cold_stay_explicit [Nonempty ι] (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (x c : E)
    (hm : IsMinOn U univ c) :
    let B := coldCutoffLip U c
    let s := coldStayTime U c x
    ∃ g : E → ℝ, 0 < s ∧ LipschitzWith B g ∧
      (∀ z, ‖g z‖ ≤ 1) ∧ (∫ z, g z ∂gibbsMeasure U) ≤ 1 / 4 ∧
      ∀ h : ℝ, 0 < h → h * (L : ℝ) ≤ 1 → ∀ n : ℕ, n * h ≤ s → ∀ z : E, ‖z - x‖ ≤ s →
        (3 : ℝ) / 4 ≤ ∫ a, g a ∂((ulaLawStep U h)^[n] (Measure.dirac z)) := by
  intro B s
  let R := coldCutoffRadius U c
  let d := (Fintype.card ι : ℝ)
  let b := R / 2 - s * ‖gradient U x‖
  obtain ⟨hR,hπ⟩ := cold_cap_mass U hU hZ x c hm
  change 0 < R at hR
  obtain ⟨hB,hg⟩ := cold_cap_lip x hR
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hs,hb,ht⟩ := cold_stay_time_exact hR hd (norm_nonneg (gradient U x))
  change 0 < s at hs
  change 0 < b at hb
  change s ^ 2 + 2 * s * d = b ^ 2 at ht
  refine ⟨coldCap x R, hs, hB, hg, hπ, ?_⟩
  intro h hh hstep n hn z hz
  let μ := (ulaLawStep U h)^[n] (Measure.dirac z)
  have : IsProbabilityMeasure μ :=
    ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac z) n
  obtain ⟨y, hy, hyx, hM⟩ := cold_tracking U L hconv hU hLip hh hstep x z n
  have hb' : b ≤ R / 2 := sub_le_self _ (by positivity)
  refine cold_cap_stay μ x y hR hb hb' ?_ hy (hM.trans ?_)
  · unfold b
    rw [sub_sub_cancel]
    exact hyx.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  · rw [← ht, finrank_euclideanSpace]
    unfold d
    gcongr

/-- Around any fixed cold start there is a common test function and positive
time horizon separating the chain from its target, uniformly over the allowed
step sizes and nearby initial points. -/
theorem convex_gibbs_ula_cold_stay [Nonempty ι] (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (x : E) :
    ∃ (g : E → ℝ) (B : ℝ≥0) (s : ℝ), 0 < s ∧ LipschitzWith B g ∧
      (∀ z, ‖g z‖ ≤ 1) ∧ (∫ z, g z ∂gibbsMeasure U) ≤ 1 / 4 ∧
      ∀ h : ℝ, 0 < h → h * (L : ℝ) ≤ 1 → ∀ n : ℕ, n * h ≤ s → ∀ z : E, ‖z - x‖ ≤ s →
        (3 : ℝ) / 4 ≤ ∫ a, g a ∂((ulaLawStep U h)^[n] (Measure.dirac z)) := by
  obtain ⟨c,hc⟩ := convex_gibbs_exists_minimizer U hU.continuous hconv hZ
  obtain ⟨g, hs, hg⟩ := convex_gibbs_ula_cold_stay_explicit U L hconv hU hLip hZ x c
    (fun z _ ↦ hc z)
  exact ⟨g, _, _, hs, hg⟩

end ULA.Convex
