import UnadjustedLangevin.Convex.LowerBias
import UnadjustedLangevin.Convex.Comparison

set_option linter.style.header false

/-! # Second moments and the stationary bias floor at a fixed separation scale

The Gibbs and Euler virial identities differ by a squared gradient term.
Cocoercivity absorbs it into the radial score for every step with hL ≤ 1.
-/

noncomputable section

open MeasureTheory Set ULA.Convex
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.StrictConvex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem moment_of_virial (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (c : E) (hcrit : gradient U c = 0)
    (m R : ℝ) (hm : 0 < m)
    (hfar : ∀ x y, R ≤ ‖x - y‖ →
      m * ‖x - y‖ ^ 2 ≤ ⟪gradient U x - gradient U y, x - y⟫)
    (h : ℝ) (hh : 0 ≤ h) (hstep : h * (L : ℝ) ≤ 1)
    (μ : Measure E) [IsProbabilityMeasure μ] (hMom : MemLp (fun x : E ↦ x - c) 2 μ)
    (hid : (∫ x, ⟪gradient U x, x - c⟫ ∂μ) =
      d + h / 2 * (∫ x, ‖gradient U x‖ ^ 2 ∂μ)) :
    (∫ x, ‖x - c‖ ^ 2 ∂μ) ≤ (R ^ 2 + 2 / m) * d := by
  have hG : MemLp (gradient U) 2 μ := by
    refine (hMom.const_smul (L : ℝ)).of_le hLip.continuous.aestronglyMeasurable ?_
    refine ae_of_all _ fun x ↦ ?_
    simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hL.le, hcrit, sub_zero] using
      hLip.norm_sub_le x c
  have hI : Integrable (fun x ↦ ⟪gradient U x, x - c⟫) μ := by
    have hc : Continuous (fun x ↦ ⟪gradient U x, x - c⟫) :=
      hLip.continuous.inner (continuous_id.sub continuous_const)
    refine (hG.norm.integrable_mul hMom.norm).mono' hc.aestronglyMeasurable ?_
    exact ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm ..
  have hpt (x : E) : m * ‖x - c‖ ^ 2 ≤
      m * R ^ 2 + (2 * ⟪gradient U x, x - c⟫ - h * ‖gradient U x‖ ^ 2) := by
    have hco := convex_gradient_cocoercive U L hconv hU hLip x c
    rw [hcrit, sub_zero] at hco
    have hi := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hco) hL
    have hforce : m * ‖x - c‖ ^ 2 ≤ m * R ^ 2 + ⟪gradient U x, x - c⟫ := by
      rcases le_total R ‖x - c‖ with hlarge | hsmall
      · have hclaim := hfar x c hlarge
        rw [hcrit, sub_zero] at hclaim
        exact hclaim.trans (le_add_of_nonneg_left (by positivity))
      · exact (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hsmall 2) hm.le).trans (le_add_of_nonneg_right hi)
    linarith only [hforce, mul_le_mul_of_nonneg_left hco hh, mul_le_mul_of_nonneg_right hstep hi]
  have hr := (hMom.norm.integrable_sq).const_mul m
  have hg := (hG.norm.integrable_sq).const_mul h
  have hs := hI.const_mul 2
  have hbound := integral_mono hr ((integrable_const _).add (hs.sub hg)) hpt
  rw [integral_const_mul, integral_add' (integrable_const _) (hs.sub hg), integral_sub' hs hg,
    integral_const_mul 2, integral_const_mul h, integral_const, probReal_univ,
    one_smul, hid] at hbound
  have hd : 1 ≤ (d : ℝ) := by exact_mod_cast NeZero.one_le
  apply (mul_le_mul_iff_right₀ hm).mp
  rw [← mul_assoc, mul_add m, mul_div_cancel₀ _ hm.ne']
  linarith only [hbound, mul_le_mul_of_nonneg_left hd (mul_nonneg hm.le (sq_nonneg R))]

/-- A dimension-free bound on the second moment per coordinate gives a
stationary bias at least proportional to h√d, with an explicit coefficient. -/
theorem moment_bias_lower (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (hcrit : gradient U c = 0) (m R : ℝ) (hm : 0 < m) (hR : 0 ≤ R)
    (hfar : ∀ x y, R ≤ ‖x - y‖ →
      m * ‖x - y‖ ^ 2 ≤ ⟪gradient U x - gradient U y, x - y⟫)
    (h : ℝ) (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (ν : Measure E) [IsProbabilityMeasure ν] (hinv : ulaLawStep U h ν = ν)
    (hMom : MemLp (fun x : E ↦ x - c) 2 ν) :
    (∫ x, ‖x - c‖ ^ 2 ∂ν) ≤ (R ^ 2 + 2 / m) * d ∧
    (∫ x, ‖x - c‖ ^ 2 ∂gibbsMeasure U) ≤ (R ^ 2 + 2 / m) * d ∧
    ENNReal.ofReal (1 / (4 * (L : ℝ) * (R ^ 2 + 2 / m) * Real.sqrt (R ^ 2 + 2 / m)) *
      Real.sqrt (d : ℝ) * h) ≤ wasserstein2 ν (gibbsMeasure U) := by
  have := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hπ : MemLp (fun x ↦ x - c) 2 (gibbsMeasure U) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (convex_gibbs_integrable_norm_pow U hU.continuous hconv hZ c 2)
  have hνid := convex_ula_invariant_radial_score U L hLip c hcrit h hh ν hinv hMom
  have hπid := convex_gibbs_integral_radial_score U L hconv hU hLip hZ c hcrit
  rw [finrank_euclideanSpace_fin] at hνid hπid
  have hνb := moment_of_virial U L hL hconv hU hLip c hcrit m R hm hfar
    h hh.le hstep ν hMom hνid
  have hπb := moment_of_virial U L hL hconv hU hLip c hcrit m R hm hfar
    0 le_rfl (by simp) _ hπ (by simpa using hπid)
  refine ⟨hνb, hπb, ?_⟩
  let K := R ^ 2 + 2 / m
  have hK : 0 < K := add_pos_of_nonneg_of_pos (pow_nonneg hR 2) (by positivity)
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hb := convex_ula_invariant_wasserstein2_lower U L hL hconv hU hLip hZ c hcrit h hh
    ν hinv hMom (K * d) (by positivity) hνb hπb
  rw [finrank_euclideanSpace_fin, Real.sqrt_mul hK.le] at hb
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) hb
  change 1 / (4 * (L : ℝ) * K * Real.sqrt K) * Real.sqrt (d : ℝ) * h = _
  field_simp
  rw [Real.sq_sqrt hd.le]

end ULA.StrictConvex
