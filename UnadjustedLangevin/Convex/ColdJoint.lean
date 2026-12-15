import UnadjustedLangevin.Convex.ColdMean
import UnadjustedLangevin.Convex.ColdUnbounded

set_option linter.style.header false

/-! # A joint mean and second-moment lower test

An offset of the center in the radial transport inequality allows the
same error budget to control both the initial mean and the finite-step
accumulation of noise. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private lemma cold_joint_step (U : E → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (c : E) (hcrit : gradient U c = 0)
    {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (μ : Measure E) [IsProbabilityMeasure μ] (hm : MemLp (fun z ↦ z - c) 2 μ) :
    (1 - h * (L : ℝ)) ^ 2 * (∫ z, ‖z - c‖ ^ 2 ∂μ) + 2 * h * (Module.finrank ℝ E : ℝ) ≤
      ∫ z, ‖z - c‖ ^ 2 ∂ulaLawStep U h μ := by
  let G (z : E) := z - c - h • gradient U z
  have hgrad (z : E) : ‖gradient U z‖ ≤ (L : ℝ) * ‖z - c‖ := by
    simpa only [hcrit, dist_eq_norm, sub_zero] using hLip.dist_le_mul z c
  have hg : MemLp (gradient U) 2 μ := by
    refine (hm.const_smul (L : ℝ)).mono hLip.continuous.aestronglyMeasurable ?_
    exact ae_of_all _ fun z ↦ by
      rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg L.coe_nonneg]
      exact hgrad z
  have hG : MemLp G 2 μ := hm.sub (hg.const_smul h)
  have hpoint (z : E) : (1 - h * (L : ℝ)) ^ 2 * ‖z - c‖ ^ 2 ≤ ‖G z‖ ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hstep) (norm_nonneg _))
    have hb := norm_le_norm_sub_add (z - c) (h • gradient U z)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh] at hb
    unfold G
    linarith only [hb, mul_le_mul_of_nonneg_left (hgrad z) hh.le]
  rw [← integral_const_mul, ulaLawStep,
    integral_map (malaProposal_measurable U h L hLip).aemeasurable (by fun_prop)]
  calc
    _ ≤ (∫ z, ‖G z‖ ^ 2 ∂μ) + 2 * h * (Module.finrank ℝ E : ℝ) :=
      add_le_add (integral_mono (hm.norm.integrable_sq.const_mul _) hG.norm.integrable_sq hpoint)
        le_rfl
    _ = ∫ p : E × E, ‖(1 : ℝ) • G p.1 + Real.sqrt (2 * h) • p.2‖ ^ 2
        ∂μ.prod (stdGaussian E) := by
      rw [ULA.LSI.integral_norm_sq_affine_stdGaussian μ G hG, one_pow, one_mul,
        Real.sq_sqrt (by positivity)]
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun p ↦ ?_
      simp only [malaProposal, G, one_smul]
      rw [add_sub_right_comm, sub_right_comm p.1 c]

private lemma cold_joint_recursion {L h d s : ℝ} (hL : 0 < L) (hstep : h * L ≤ 1)
    (F : ℕ → ℝ) (h₀ : s = F 0) (hf : ∀ n, (1 - h * L) ^ 2 * F n + 2 * h * d ≤ F (n + 1)) (n : ℕ) :
    let q := (1 - h * L) ^ n
    (1 - h * L / 2) * q ^ 2 * s + d / L * (1 - q ^ 2) ≤ (1 - h * L / 2) * F n := by
  intro q
  unfold q
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    rw [pow_succ _ n, mul_pow]
    have hdiv : d / L * L = d := div_mul_cancel₀ _ hL.ne'
    linarith only [mul_le_mul_of_nonneg_left ih (sq_nonneg (1 - h * L)),
      mul_le_mul_of_nonneg_left (hf n) (show 0 ≤ 1 - h * L / 2 by linarith only [hstep]),
      congrArg (fun z ↦ z * (2 * h - h ^ 2 * L)) hdiv]

/-- Finite-time lower bound on the second moment about a critical point.
This bound uses only smoothness and the actual variance of the noise. -/
theorem convex_ula_cold_moment_lower (U : E → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hLip : LipschitzWith L (gradient U))
    (c : E) (hcrit : gradient U c = 0) (x : E)
    {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1) (N : ℕ) :
    let q := (1 - h * (L : ℝ)) ^ N
    let μ := (ulaLawStep U h)^[N] (Measure.dirac x)
    let d := (Module.finrank ℝ E : ℝ)
    (1 - h * (L : ℝ) / 2) * q ^ 2 * ‖x - c‖ ^ 2 + d / (L : ℝ) * (1 - q ^ 2) ≤
      (1 - h * (L : ℝ) / 2) * ∫ z, ‖z - c‖ ^ 2 ∂μ := by
  let ν (n : ℕ) := (ulaLawStep U h)^[n] (Measure.dirac x)
  have hp (n : ℕ) : IsProbabilityMeasure (ν n) :=
    ulaLawStep_iterate_isProbability U L hLip h _ _
  have hm (n : ℕ) : MemLp (fun z ↦ z) 2 (ν n) := by
    induction n with
    | zero =>
      exact MemLp.of_bound (by fun_prop) ‖x‖ (by simp [ν, ae_dirac_eq])
    | succ n ih =>
      rw [show ν (n + 1) = ulaLawStep U h (ν n) from Function.iterate_succ_apply' ..]
      exact ulaLawStep_memLp_two U L hLip h (ν n) ih
  apply cold_joint_recursion hL hstep (fun n ↦ ∫ z, ‖z - c‖ ^ 2 ∂ν n) (by simp [ν])
  intro n
  rw [show ν (n + 1) = ulaLawStep U h (ν n) from Function.iterate_succ_apply' ..]
  exact cold_joint_step U L hLip c hcrit hh hstep (ν n) ((hm n).sub (memLp_const c))

private lemma cold_shift_second (μ : Measure E) [IsProbabilityMeasure μ]
    (hm : MemLp id 2 μ) (c u : E) :
    (∫ z, ‖z - (c - u)‖ ^ 2 ∂μ) = ‖u‖ ^ 2 + 2 * ⟪u, ∫ z, z - c ∂μ⟫ +
      (∫ z, ‖z - c‖ ^ 2 ∂μ) := by
  let X (z : E) := z - c
  have hx : MemLp X 2 μ := hm.sub (memLp_const c)
  have hi := hx.integrable (by norm_num)
  have hj : Integrable (fun z ↦ 2 * ⟪u, X z⟫) μ := (hi.const_inner u).const_mul 2
  have hk : Integrable (fun z ↦ ‖u‖ ^ 2 + 2 * ⟪u, X z⟫) μ := (integrable_const _).add hj
  have he (z : E) : z - (c - u) = u + X z := by unfold X; abel
  simp_rw [he, norm_add_sq_real]
  rw [integral_add hk hx.norm.integrable_sq, integral_add (integrable_const _) hj,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_inner hi]

/-- Testing the radial moment at a shifted center couples its error with
the norm of the mean displacement, using a single Wasserstein budget. -/
theorem cold_joint_transport (μ π : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure π] (hμ : MemLp id 2 μ) (hπ : MemLp id 2 π)
    (c : E) {ε : ℝ} (hε : 0 < ε) (hacc : wasserstein2 μ π ≤ ENNReal.ofReal ε)
    (b : ℝ) (hb : 0 ≤ b) :
    let M := ∫ z, ‖z - c‖ ^ 2 ∂μ
    let R := ∫ z, ‖z - c‖ ^ 2 ∂π
    let m := ‖∫ z, z - c ∂π‖
    M - R + 2 * b * ‖∫ z, z - c ∂μ‖ ≤
      ε ^ 2 + 2 * b * m + 2 * ε * Real.sqrt (R + b ^ 2 + 2 * b * m) := by
  intro M R m
  let v := ∫ z, z - c ∂μ
  let w := ∫ z, z - c ∂π
  let u := (b / ‖v‖) • v
  have hu : ‖u‖ ≤ b := by
    by_cases h : v = 0
    · simpa [u, h] using hb
    have hv : 0 < ‖v‖ := norm_pos_iff.mpr h
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hv.ne']
  have huv : ⟪u, v⟫ = b * ‖v‖ := by
    by_cases h : v = 0
    · simp [h]
    have hv : 0 < ‖v‖ := norm_pos_iff.mpr h
    unfold u
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have huw : ⟪u, w⟫ ≤ b * m :=
    (real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  let S := ∫ z, ‖z - (c - u)‖ ^ 2 ∂π
  have hS : 0 ≤ S := integral_nonneg fun _ ↦ sq_nonneg _
  have he : S = ‖u‖ ^ 2 + 2 * ⟪u, w⟫ + R := cold_shift_second π hπ c u
  have hs : S ≤ R + b ^ 2 + 2 * b * m := by
    linarith only [he, huw, pow_le_pow_left₀ (norm_nonneg _) hu 2]
  have hh := center_rms_transfer (c - u) hμ hπ hε hacc
  have hg := (Real.sqrt_le_iff.mp hh).2
  rw [cold_shift_second μ hμ, add_sq] at hg
  change ‖u‖ ^ 2 + 2 * ⟪u, v⟫ + M ≤ ε ^ 2 + 2 * ε * Real.sqrt S + Real.sqrt S ^ 2 at hg
  rw [huv, Real.sq_sqrt hS] at hg
  change M - R + 2 * b * ‖v‖ ≤ _
  linarith only [hg, he, huw,
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) (show 0 ≤ 2 * ε by positivity)]

/-- Joint necessary condition at any single accurate iterate. The shift
length b is free and the residual coefficient β may always be taken as L. -/
theorem convex_ula_cold_joint (U : E → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (hcrit : gradient U c = 0) (x : E) (β : ℝ) (hβ : 0 ≤ β)
    (hres : ∀ z, ‖gradient U z - (L : ℝ) • (z - c)‖ ≤ β * ‖z - c‖)
    {h ε : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1) (hε : 0 < ε) (N : ℕ)
    (hacc : wasserstein2 ((ulaLawStep U h)^[N] (Measure.dirac x)) (gibbsMeasure U) ≤
      ENNReal.ofReal ε) (b : ℝ) (hb : 0 ≤ b) :
    let d := (Module.finrank ℝ E : ℝ)
    let R := Real.sqrt (∫ z, ‖z - c‖ ^ 2 ∂gibbsMeasure U)
    let m := ‖∫ z, z - c ∂gibbsMeasure U‖
    let r := ‖x - c‖
    let q := (1 - h * (L : ℝ)) ^ N
    let s := 1 - h * (L : ℝ) / 2
    let v := β / (L : ℝ) * Real.sqrt (r ^ 2 + 2 * d * ((N : ℝ) * h))
    s * q ^ 2 * r ^ 2 + d / (L : ℝ) * (1 - q ^ 2) ≤
      s * (R ^ 2 + ε ^ 2 + 2 * b * (m + v - r * q) +
        2 * ε * Real.sqrt (R ^ 2 + b ^ 2 + 2 * b * m)) := by
  intro d R m r q s v
  let μ := (ulaLawStep U h)^[N] (Measure.dirac x)
  let π := gibbsMeasure U
  let M := ∫ z, ‖z - c‖ ^ 2 ∂μ
  let w := ‖∫ z, z - c ∂μ‖
  have hp : IsProbabilityMeasure π :=
    isProbabilityMeasure_gibbs_of_finite_partition _ hU.continuous hZ
  have hm : IsProbabilityMeasure μ := ulaLawStep_iterate_isProbability U L hLip h _ _
  have hπ : MemLp id 2 π := convex_gibbs_memLp_id U hU.continuous hconv hZ 2 (by norm_num)
  obtain ⟨hμ, hg⟩ :=
    convex_ula_cold_mean_displacement U L hL hconv hU hLip c hcrit x β hβ hres hh hstep N
  rw [mul_right_comm (2 : ℝ) ((N : ℝ) * h)] at hg
  change r * q ≤ w + v at hg
  have ht := cold_joint_transport μ π hμ hπ c hε hacc b hb
  have hr : (∫ z, ‖z - c‖ ^ 2 ∂π) = R ^ 2 :=
    (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
  dsimp only at ht
  rw [hr] at ht
  change M - R ^ 2 + 2 * b * w ≤ ε ^ 2 + 2 * b * m +
    2 * ε * Real.sqrt (R ^ 2 + b ^ 2 + 2 * b * m) at ht
  apply (convex_ula_cold_moment_lower U L hL hLip c hcrit x hh hstep N).trans
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ s by unfold s; linarith only [hstep])
  change M ≤ _
  linarith only [ht, mul_le_mul_of_nonneg_left hg hb]

end ULA.Convex
