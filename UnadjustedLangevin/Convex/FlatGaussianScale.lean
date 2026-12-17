import UnadjustedLangevin.Convex.GaussianBlockLower
import UnadjustedLangevin.Convex.LowerBias
import Mathlib.Analysis.Convex.Mul

set_option linter.style.header false

/-! # Absolute accuracy for a flat spherical Gaussian

The total second moment of ordinary ULA from the origin obeys an exact
scalar affine recursion. The absolute difference of the chain and target
RMS radii bounds Euclidean Wasserstein distance from below. This gives
a necessary step count for persistent accuracy with the actual Gibbs law.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

/-- Suppose `m n` is the total second moment after `n` steps and `b` is
the target RMS radius. For the flat Gaussian, `b² = d/α`. The first
conclusion restricts `h` and the second bounds the required step count.
This version assumes only the scalar Gaussian recursion. -/
theorem flatGaussian_iteration_lower_of_recurrence
    {d α h ε b : ℝ} (hd : 0 < d) (ha : 0 < α) (hh : 0 < h)
    (hε : 0 < ε) (hb : 0 < b) (hscale : d = α * b ^ 2)
    (m : ℕ → ℝ) (h0 : m 0 = 0) (hn : ∀ n, 0 ≤ m n)
    (hstep : ∀ n, m (n + 1) = (1 - α * h) ^ 2 * m n + 2 * h * d)
    (N : ℕ) (hacc : ∀ n ≥ N, |Real.sqrt (m n) - b| ≤ ε) :
    α * b * h ≤ 4 * ε ∧
    max (1 - ε / b) 0 ^ 2 * b / (8 * ε) ≤ (N : ℝ) := by
  have hbd (i : ℕ) : m (N + i) ≤ (b + ε) ^ 2 := by
    have hle := (abs_le.mp (hacc (N + i) (Nat.le_add_right ..))).2
    exact (Real.sqrt_le_iff.mp (by linarith : Real.sqrt (m (N + i)) ≤ b + ε)).2
  have hfix := affine_variance_ceiling (fun i => m (N + i)) (by positivity : 0 < 2 * h * d)
    (fun i => hn (N + i)) hbd (fun i => hstep (N + i))
  have h1 : b ^ 2 ≤ (1 - α * h / 2) * (b + ε) ^ 2 := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * h * α)).mp
    rw [hscale] at hfix
    nlinarith only [hfix]
  have hst : α * h < 2 := by
    by_contra! hge
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - α * h / 2 ≤ 0)
      (sq_nonneg (b + ε)), h1, sq_pos_of_pos hb]
  have hroot : b ≤ (1 - α * h / 4) * (b + ε) := by
    apply (sq_le_sq₀ hb.le (mul_nonneg (by linarith) (by positivity))).mp
    rw [mul_pow]
    apply h1.trans (mul_le_mul_of_nonneg_right _ (sq_nonneg _))
    nlinarith [sq_nonneg (α * h)]
  have hcap : α * b * h ≤ 4 * ε := by nlinarith [mul_nonneg (mul_nonneg ha.le hh.le) hε.le]
  have hslow (n : ℕ) : m n ≤ 2 * h * d * n := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [hstep]
      have hcoef : (1 - α * h) ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg (mul_nonneg ha.le hh.le) (sub_nonneg.mpr hst.le)]
      have h := mul_le_mul_of_nonneg_right hcoef (hn n)
      push_cast
      linarith
  have hrad : max (b - ε) 0 ≤ Real.sqrt (m N) := by
    apply max_le _ (Real.sqrt_nonneg _)
    linarith [(abs_le.mp (hacc N le_rfl)).1]
  have hlower : max (b - ε) 0 ^ 2 ≤ 2 * h * d * N :=
    (pow_le_pow_left₀ (le_max_right ..) hrad 2).trans
      ((Real.sq_sqrt (hn N)).le.trans (hslow N))
  have hm : max (1 - ε / b) 0 * b = max (b - ε) 0 := by
    rw [max_mul_of_nonneg _ _ hb.le, zero_mul, sub_mul, one_mul, div_mul_cancel₀ _ hb.ne']
  refine ⟨hcap, (div_le_iff₀ (by positivity)).mpr ?_⟩
  apply (mul_le_mul_iff_left₀ hb).mp
  rw [← hm, mul_pow, hscale] at hlower
  let s := max (1 - ε / b) 0
  change s ^ 2 * b * b ≤ N * (8 * ε) * b
  calc
    s ^ 2 * b * b = s ^ 2 * b ^ 2 := by ring
    _ ≤ 2 * h * (α * b ^ 2) * N := hlower
    _ = (2 * b * N) * (α * b * h) := by ring
    _ ≤ (2 * b * N) * (4 * ε) := mul_le_mul_of_nonneg_left hcap (by positivity)
    _ = N * (8 * ε) * b := by ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

omit [CompleteSpace H] in
private lemma abs_rms_sub_le_wasserstein {μ π : Measure H}
    (hμ : MemLp id 2 μ) (hπ : MemLp id 2 π) (hf : wasserstein2 μ π ≠ ⊤) :
    |Real.sqrt (∫ x, ‖x‖ ^ 2 ∂μ) - Real.sqrt (∫ x, ‖x‖ ^ 2 ∂π)| ≤ wasserstein2Real μ π := by
  let P := ContinuousLinearMap.id ℝ H
  have hle {ν η : Measure H} (hν : MemLp id 2 ν) (hη : MemLp id 2 η)
      (he : wasserstein2 ν η ≠ ⊤) :
      Real.sqrt (∫ x, ‖x‖ ^ 2 ∂ν) ≤ wasserstein2Real ν η + Real.sqrt (∫ x, ‖x‖ ^ 2 ∂η) := by
    change MemLp (fun x : H ↦ x) 2 ν at hν
    change MemLp (fun x : H ↦ x) 2 η at hη
    have hpm : MemLp (fun x ↦ P x - 0) 2 η := by
      simpa only [P, ContinuousLinearMap.id_apply, sub_zero] using hη
    have hfin : Hilbert.projectedRMS ν P 0 ≠ ⊤ := by
      simpa only [Hilbert.projectedRMS, P, ContinuousLinearMap.id_apply, sub_zero]
        using hν.eLpNorm_ne_top
    have hcon := Hilbert.projectedRMS_le_of_secondMoment η P 0 _ (Real.sqrt_nonneg
      (∫ x, ‖x‖ ^ 2 ∂η)) hpm (by
        simp [P, Real.sq_sqrt (integral_nonneg (fun x : H ↦ sq_nonneg ‖x‖))])
    have hW := Hilbert.projectedRMSReal_le_wasserstein2Real_add P
      ContinuousLinearMap.norm_id_le (0 : H) _ (Real.sqrt_nonneg _) he hcon
    rw [Hilbert.projectedRMSReal_eq_sqrt_integral _ _ _ hfin] at hW
    simpa [P] using hW
  have h1 := hle hμ hπ hf
  have h2 := hle hπ hμ (by rwa [WassersteinMixing.wasserstein2_symm])
  rw [WassersteinMixing.wasserstein2Real_symm] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Spherical quadratic potential of curvature α. -/
def flatGaussianPotential (α : ℝ) (x : H) := (α / 2) * ‖x‖ ^ 2

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private lemma flatGaussian_hasGradientAt (α : ℝ) (x : H) :
    HasGradientAt (flatGaussianPotential α) (α • x) x := by
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (α / 2)) using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, two_smul]
  ring

/-- Persistent absolute Euclidean Wasserstein accuracy from the origin forces a
step and iteration restriction for the actual Gibbs target of the spherical
quadratic. There is no stability or step ceiling assumption. -/
theorem flatGaussian_persistent_iteration_lower
    {α h ε : ℝ} (ha : 0 < α) (hh : 0 < h) (hε : 0 < ε)
    (hd : 0 < Module.finrank ℝ H) (N : ℕ)
    (hacc : ∀ n ≥ N, wasserstein2
      ((ulaLawStep (flatGaussianPotential α) h)^[n] (Measure.dirac (0 : H)))
      (gibbsMeasure (flatGaussianPotential α)) ≠ ⊤ ∧ wasserstein2Real
      ((ulaLawStep (flatGaussianPotential α) h)^[n] (Measure.dirac (0 : H)))
      (gibbsMeasure (flatGaussianPotential α)) ≤ ε) :
    let b := Real.sqrt ((Module.finrank ℝ H : ℝ) / α)
    α * b * h ≤ 4 * ε ∧ max (1 - ε / b) 0 ^ 2 * b / (8 * ε) ≤ (N : ℝ) := by
  let U : H → ℝ := flatGaussianPotential α
  let d : ℝ := Module.finrank ℝ H
  let b := Real.sqrt (d / α)
  have hd' : 0 < d := by dsimp [d]; exact_mod_cast hd
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hb2 : b ^ 2 = d / α := Real.sq_sqrt (by positivity)
  have hscale : d = α * b ^ 2 := by rw [hb2]; field_simp
  have hU : Differentiable ℝ U :=
    fun x ↦ (flatGaussian_hasGradientAt α x).hasFDerivAt.differentiableAt
  have hg : ∀ x, gradient U x = α • x := fun x ↦ (flatGaussian_hasGradientAt α x).gradient
  let L : ℝ≥0 := ⟨α, ha.le⟩
  have hLip : LipschitzWith L (gradient U) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (gradient U x) (gradient U y) ≤ α * dist x y
    simp [hg, dist_smul₀, abs_of_pos ha]
  have hconv : ConvexOn ℝ Set.univ U := by
    apply ConvexOn.smul (show 0 ≤ α/2 by positivity)
    exact convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
  have hZ : gibbsPartition U ≠ ⊤ := by
    have hi := (integrable_exp_neg_mul_norm_sq (H := H) (α / 2) (by positivity)).hasFiniteIntegral
    simpa only [gibbsPartition, gibbsWeight, U, flatGaussianPotential, neg_mul, ← lt_top_iff_ne_top]
      using (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
        (fun x : H ↦ Real.exp_nonneg (-(α / 2) * ‖x‖ ^ 2)))).mp hi
  let π := gibbsMeasure U
  let ν (n : ℕ) := (ulaLawStep U h)^[n] (Measure.dirac (0 : H))
  let m (n : ℕ) := ∫ x, ‖x‖ ^ 2 ∂ν n
  have hπ : MemLp id 2 π := convex_gibbs_memLp_id U hU.continuous hconv hZ 2 (by norm_num)
  have hvir := convex_gibbs_integral_radial_score U L hconv hU hLip hZ 0 (by simp [hg])
  simp_rw [hg, sub_zero, real_inner_smul_left, real_inner_self_eq_norm_sq] at hvir
  rw [integral_const_mul] at hvir
  have hmoment : (∫ x, ‖x‖ ^ 2 ∂π) = b ^ 2 := by
    apply (mul_left_cancel₀ ha.ne')
    exact hvir.trans hscale
  have hprob (n : ℕ) : IsProbabilityMeasure (ν n) :=
    ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac 0) n
  have hmem (n : ℕ) : MemLp id 2 (ν n) := by
    induction n with
    | zero =>
      apply (integrable_norm_rpow_iff (p := 2) measurable_id.aestronglyMeasurable
        (by norm_num) (by norm_num)).mp
      exact integrable_dirac (by simp)
    | succ n ih =>
      have := hprob n
      change MemLp _ 2 ((ulaLawStep U h)^[n+1] _)
      rw [Function.iterate_succ_apply']
      exact ulaLawStep_memLp_two U L hLip h (ν n) ih
  have hrec (n : ℕ) : m (n+1) = (1-α*h)^2*m n+2*h*d := by
    have := hprob n
    let P := ContinuousLinearMap.id ℝ H
    have hnoise : (stdGaussian H).map P = stdGaussian H := Measure.map_id
    simpa only [m, ν, Function.iterate_succ_apply', P, ContinuousLinearMap.id_apply]
      using ula_projected_quadratic_moment_step U L hLip P hnoise α hg (ν n) (hmem n) hh.le
  apply flatGaussian_iteration_lower_of_recurrence hd' ha hh hε hb hscale m (by simp [m, ν])
    (fun n ↦ integral_nonneg (fun x ↦ sq_nonneg _)) hrec N
  intro n hn
  obtain ⟨hf, he⟩ := hacc n hn
  have hw := (abs_rms_sub_le_wasserstein (hmem n) hπ hf).trans he
  rwa [hmoment, Real.sqrt_sq hb.le] at hw

end ULA.Convex
