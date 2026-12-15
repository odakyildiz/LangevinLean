import UnadjustedLangevin.Convex.ColdStartObstruction

set_option linter.style.header false

/-! # No uniform count at fixed dimension, fixed smoothness ceiling and unit displacement

The point start is prescribed at the origin. The target is a translated spherical
Gaussian with a finite partition function and a minimizer at distance exactly one.
Its precision can be chosen before the algorithm selects the step. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace ULA.Convex

private theorem shifted_affine_budget {D α h ε b : ℝ} (hD : 0 < D) (ha : 0 < α)
    (hh : 0 < h) (hε : 0 < ε) (hscale : D = α * b ^ 2)
    (N : ℕ) (hb : 4 + 2 * ε + 32 * ε * N ≤ b)
    (m : ℕ → ℝ) (h0 : m 0 = 1) (hm : ∀ n, 0 ≤ m n)
    (hstep : ∀ n, m (n + 1) = (1 - α * h) ^ 2 * m n + 2 * h * D)
    (hacc : ∀ n ≥ N, |Real.sqrt (m n) - b| ≤ ε) : False := by
  have hb₁ : 4 + 2 * ε ≤ b := le_trans (le_add_of_nonneg_right (by positivity)) hb
  have hb₀ : 0 < b := by linarith
  have hbd (i : ℕ) : m (N + i) ≤ (b + ε) ^ 2 := by
    have hle := (abs_le.mp (hacc (N + i) (Nat.le_add_right ..))).2
    exact (Real.sqrt_le_iff.mp (by linarith : Real.sqrt (m (N + i)) ≤ b + ε)).2
  have hfix := affine_variance_ceiling (fun i ↦ m (N + i)) (by positivity : 0 < 2 * h * D)
    (fun i ↦ hm (N + i)) hbd (fun i ↦ hstep (N + i))
  have h1 : b ^ 2 ≤ (1 - α * h / 2) * (b + ε) ^ 2 := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * h * α)).mp
    rw [hscale] at hfix
    nlinarith only [hfix]
  have hst : α * h < 2 := by
    by_contra! hge
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - α * h / 2 ≤ 0)
      (sq_nonneg (b + ε)), h1, sq_pos_of_pos hb₀]
  have hroot : b ≤ (1 - α * h / 4) * (b + ε) := by
    apply (sq_le_sq₀ hb₀.le (mul_nonneg (by linarith) (by positivity))).mp
    rw [mul_pow]
    apply h1.trans (mul_le_mul_of_nonneg_right _ (sq_nonneg _))
    nlinarith [sq_nonneg (α * h)]
  have hcap : α * b * h ≤ 4 * ε := by
    nlinarith only [hroot, mul_nonneg (mul_nonneg ha.le hh.le) hε.le]
  have hslow (n : ℕ) : m n ≤ 1 + 2 * h * D * n := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [hstep]
      have hcoef : (1 - α * h) ^ 2 ≤ 1 := by
        nlinarith only [mul_nonneg (mul_nonneg ha.le hh.le) (sub_nonneg.mpr hst.le)]
      have hle := mul_le_mul_of_nonneg_right hcoef (hm n)
      push_cast
      linarith only [hle, ih]
  have hrad : b / 2 ≤ Real.sqrt (m N) := by
    linarith only [(abs_le.mp (hacc N le_rfl)).1, hb₁]
  have hlower := (pow_le_pow_left₀ (by positivity) hrad 2).trans
    ((Real.sq_sqrt (hm N)).le.trans (hslow N))
  rw [hscale] at hlower
  have hupper := mul_le_mul_of_nonneg_left hcap (show 0 ≤ 2 * b * N by positivity)
  have hgap := mul_le_mul_of_nonneg_left hb hb₀.le
  nlinarith only [hupper, hlower, hgap, hb₁, hε, mul_pos hε hb₀]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

omit [CompleteSpace H] in
theorem center_rms_transfer (c : H) {μ π : Measure H} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure π] (hm : MemLp id 2 μ) (hp : MemLp id 2 π)
    {ε : ℝ} (hε : 0 < ε) (hacc : wasserstein2 μ π ≤ ENNReal.ofReal ε) :
    Real.sqrt (∫ x, ‖x - c‖ ^ 2 ∂μ) ≤ ε + Real.sqrt (∫ x, ‖x - c‖ ^ 2 ∂π) := by
  let T := ContinuousLinearMap.id ℝ H
  have hμ : MemLp (fun x ↦ T x - c) 2 μ := hm.sub (memLp_const c)
  have hπ : MemLp (fun x ↦ T x - c) 2 π := hp.sub (memLp_const c)
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hacc
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hacc
  rw [ENNReal.toReal_ofReal hε.le] at hr
  have hc := Hilbert.projectedRMS_le_of_secondMoment π T c
    (Real.sqrt (∫ x, ‖T x - c‖ ^ 2 ∂π)) (Real.sqrt_nonneg _) hπ
    (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).ge
  have he := Hilbert.projectedRMSReal_le_wasserstein2Real_add T
    ContinuousLinearMap.norm_id_le c _ (Real.sqrt_nonneg _) hf hc
  rw [Hilbert.projectedRMSReal_eq_sqrt_integral _ _ _ hμ.eLpNorm_ne_top] at he
  exact he.trans (add_le_add_left hr _)

/-- The potential of a spherical Gaussian with given center and precision. -/
def displacedFlatPotential (α : ℝ) (c x : H) : ℝ := α / 2 * ‖x - c‖ ^ 2

/-- The same spherical target works with any gradient Lipschitz bound at least its precision. -/
theorem displaced_flat_data_of_le {α : ℝ} {L : ℝ≥0} (ha : 0 < α) (hle : α ≤ (L : ℝ)) (c : H) :
    let U := displacedFlatPotential α c
    ConvexOn ℝ univ U ∧ Differentiable ℝ U ∧ LipschitzWith L (gradient U) ∧
      gibbsPartition U ≠ ⊤ ∧ IsMinOn U univ c ∧ ∀ x, gradient U x = α • (x - c) := by
  intro U
  have hg (x : H) : HasGradientAt U (α • (x - c)) x := by
    apply hasGradientAt_iff_hasFDerivAt.mpr
    convert! ((((hasStrictFDerivAt_norm_sq (x - c)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const c))).const_mul (α / 2)) using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, two_smul]
    ring
  have hd : Differentiable ℝ U := fun x ↦ (hg x).differentiableAt
  refine ⟨?_, hd, ?_, ?_, ?_, fun x ↦ (hg x).gradient⟩
  · have hcv : ConvexOn ℝ univ (flatGaussianPotential α : H → ℝ) := by
      apply ConvexOn.smul (by positivity : 0 ≤ α / 2)
      exact convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hsub : a • x + b • y - c = a • (x - c) + b • (y - c) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    change flatGaussianPotential α (a • x + b • y - c) ≤ _
    rw [hsub]
    exact hcv.2 (mem_univ _) (mem_univ _) ha hb hab
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [(hg x).gradient, (hg y).gradient, dist_smul₀, dist_sub_right,
      Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_right hle dist_nonneg
  · have hi := ((integrable_exp_neg_mul_norm_sq (H := H) (α / 2)
        (half_pos ha)).comp_sub_right c).hasFiniteIntegral
    simpa only [gibbsPartition, gibbsWeight, U, displacedFlatPotential, neg_mul,
      ← lt_top_iff_ne_top] using (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
        (fun x : H ↦ Real.exp_nonneg (-(α / 2) * ‖x - c‖ ^ 2)))).mp hi
  · intro y _
    change α / 2 * ‖c - c‖ ^ 2 ≤ α / 2 * ‖y - c‖ ^ 2
    simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity

theorem displaced_flat_data {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (c : H) :
    let U := displacedFlatPotential α c
    ConvexOn ℝ univ U ∧ Differentiable ℝ U ∧ LipschitzWith 1 (gradient U) ∧
      gibbsPartition U ≠ ⊤ ∧ IsMinOn U univ c ∧ ∀ x, gradient U x = α • (x - c) :=
  displaced_flat_data_of_le (L := 1) hα.1 (by simpa using hα.2) c

lemma displaced_moment_step (U : H → ℝ) {L : ℝ≥0} (hLip : LipschitzWith L (gradient U))
    (c : H) (α : ℝ) (hg : ∀ x, gradient U x = α • (x - c)) {h : ℝ} (hh : 0 < h)
    (μ : Measure H) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    (∫ z, ‖z - c‖ ^ 2 ∂ulaLawStep U h μ) =
      (1 - α * h) ^ 2 * (∫ z, ‖z - c‖ ^ 2 ∂μ) + 2 * h * (Module.finrank ℝ H : ℝ) := by
  let g : H → H := fun x ↦ x - c
  have hmg : MemLp g 2 μ := hμ.sub (memLp_const c)
  have he (p : H × H) : malaProposal U h p.1 p.2 - c =
      (1 - α * h) • g p.1 + Real.sqrt (2 * h) • p.2 := by
    unfold malaProposal g
    rw [hg, smul_smul, sub_smul, one_smul, mul_comm h α]
    abel
  rw [ulaLawStep, integral_map (malaProposal_measurable U h L hLip).aemeasurable (by fun_prop)]
  simp_rw [he]
  rw [ULA.LSI.integral_norm_sq_affine_stdGaussian μ g hmg, Real.sq_sqrt (by positivity)]

/-- Every fixed positive step fails at or after N for this translated Gaussian,
independently of how the step depends on the target and the tolerance. -/
theorem displaced_flat_exceeds_budget (hd : 0 < Module.finrank ℝ H)
    (c : H) (hc : ‖c‖ = 1) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    let R := 4 + 2 * ε + 32 * ε * N
    let U := displacedFlatPotential (1 / R ^ 2) c
    ConvexOn ℝ univ U ∧ Differentiable ℝ U ∧ LipschitzWith 1 (gradient U) ∧
      gibbsPartition U ≠ ⊤ ∧ IsMinOn U univ c ∧
      ∀ h : ℝ, 0 < h → ∃ n ≥ N, ENNReal.ofReal ε <
        wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac 0)) (gibbsMeasure U) := by
  intro R U
  have hR : 1 ≤ R := by
    unfold R
    linarith only [hε, show 0 ≤ 32 * ε * N by positivity]
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let α := 1 / R ^ 2
  have hα : α ∈ Ioc 0 1 := ⟨by unfold α; positivity,
    (div_le_one (by positivity)).2 (one_le_pow₀ hR)⟩
  have ha := hα.1
  obtain ⟨hconv, hU, hLip, hZ, hmin, hg⟩ := displaced_flat_data hα c
  refine ⟨hconv, hU, hLip, hZ, hmin, ?_⟩
  intro h hh
  by_contra! hacc
  let D : ℝ := Module.finrank ℝ H
  have hD₁ : 1 ≤ D := Nat.one_le_cast.mpr hd
  have hD : 0 < D := zero_lt_one.trans_le hD₁
  let b := Real.sqrt (D / α)
  have hb : R ≤ b := by
    apply Real.le_sqrt_of_sq_le
    unfold α
    rw [div_div_eq_mul_div, div_one]
    exact le_mul_of_one_le_left (sq_nonneg R) hD₁
  have hscale : D = α * b ^ 2 := by
    unfold b
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  let π := gibbsMeasure U
  let ν (n : ℕ) := (ulaLawStep U h)^[n] (Measure.dirac (0 : H))
  let m (n : ℕ) := ∫ x, ‖x - c‖ ^ 2 ∂ν n
  have hprobπ : IsProbabilityMeasure π :=
    isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hπ : MemLp id 2 π := convex_gibbs_memLp_id U hU.continuous hconv hZ 2 (by norm_num)
  change ∀ x, gradient U x = α • (x - c) at hg
  have hvir := convex_gibbs_integral_radial_score U 1 hconv hU hLip hZ c (by simp [hg])
  simp_rw [hg, real_inner_smul_left, real_inner_self_eq_norm_sq] at hvir
  rw [integral_const_mul] at hvir
  have hmoment : (∫ x, ‖x - c‖ ^ 2 ∂π) = b ^ 2 := by
    apply (mul_left_cancel₀ ha.ne')
    exact hvir.trans hscale
  have hprob (n : ℕ) : IsProbabilityMeasure (ν n) :=
    ulaLawStep_iterate_isProbability U 1 hLip h (Measure.dirac 0) n
  have hmem (n : ℕ) : MemLp id 2 (ν n) := by
    induction n with
    | zero =>
      apply (integrable_norm_rpow_iff (p := 2) measurable_id.aestronglyMeasurable
        (by norm_num) (by norm_num)).mp
      exact integrable_dirac (by simp)
    | succ n ih =>
      have := hprob n
      change MemLp _ 2 ((ulaLawStep U h)^[n + 1] _)
      rw [Function.iterate_succ_apply']
      exact ulaLawStep_memLp_two U 1 hLip h (ν n) ih
  have hrec (n : ℕ) : m (n + 1) = (1 - α * h) ^ 2 * m n + 2 * h * D := by
    have := hprob n
    unfold m
    rw [show ν (n + 1) = ulaLawStep U h (ν n) from Function.iterate_succ_apply' ..]
    exact displaced_moment_step U hLip c α hg hh (ν n) (hmem n)
  apply shifted_affine_budget hD ha hh hε hscale N hb m (by simp [m, ν, hc])
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hrec
  intro n hn
  have := hprob n
  have he : wasserstein2 (ν n) π ≤ ENNReal.ofReal ε := hacc n hn
  have h₁ := center_rms_transfer c (hmem n) hπ hε he
  have h₂ := center_rms_transfer c hπ (hmem n) hε
    (by rw [WassersteinMixing.wasserstein2_symm]; exact he)
  rw [hmoment, Real.sqrt_sq (hR₀.trans_le hb).le] at h₁ h₂
  unfold m
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- No count uniform over A1 at any fixed positive dimension and fixed positive
tolerance, even with a unit smoothness ceiling and unit initial displacement. -/
theorem cold_start_unbounded (d : ℕ) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ (U : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (c : EuclideanSpace ℝ (Fin (d + 1))),
      ConvexOn ℝ univ U ∧ Differentiable ℝ U ∧ LipschitzWith 1 (gradient U) ∧
      gibbsPartition U ≠ ⊤ ∧ IsMinOn U univ c ∧ ‖c‖ = 1 ∧
      ∀ h : ℝ, 0 < h → ∃ n ≥ N, ENNReal.ofReal ε <
        wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac 0)) (gibbsMeasure U) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let c : E := EuclideanSpace.single 0 1
  have hc : ‖c‖ = 1 := by
    simpa only [norm_one] using PiLp.norm_single 2 (fun _ : Fin (d + 1) ↦ ℝ)
      (0 : Fin (d + 1)) (1 : ℝ)
  obtain ⟨hconv, hU, hLip, hZ, hmin, hbad⟩ :=
    displaced_flat_exceeds_budget (by simp [E]) c hc ε hε N
  exact ⟨_, c, hconv, hU, hLip, hZ, hmin, hc, hbad⟩

end ULA.Convex
