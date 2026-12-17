import UnadjustedLangevin.Convex.FlatGaussianScale

set_option linter.style.header false

/-! # No uniform iteration count under finite Gibbs normalization

With positive dimension, the same deterministic point and a common gradient
Lipschitz bound, flattening a spherical Gaussian makes the time to persistent
absolute Wasserstein accuracy arbitrarily large.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- The spherical quadratics with curvature in `(0,1]` satisfy the same
unit smoothness ceiling and each has finite Gibbs partition. -/
theorem flatGaussian_unit_smooth_finite {α : ℝ} (hα : α ∈ Ioc 0 1) :
    let U : H → ℝ := flatGaussianPotential α
    ConvexOn ℝ univ U ∧ Differentiable ℝ U ∧ LipschitzWith 1 (gradient U) ∧
      gibbsPartition U ≠ ⊤ := by
  intro U
  have hg (x : H) : HasGradientAt U (α • x) x := by
    apply hasGradientAt_iff_hasFDerivAt.mpr
    convert! ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (α / 2)) using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, two_smul]
    ring
  refine ⟨?_, fun x ↦ (hg x).differentiableAt, ?_, ?_⟩
  · apply ConvexOn.smul (show 0 ≤ α / 2 by linarith [hα.1])
    exact convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [(hg x).gradient, (hg y).gradient, dist_smul₀, Real.norm_of_nonneg hα.1.le,
      NNReal.coe_one, one_mul] using
      (mul_le_of_le_one_left dist_nonneg hα.2 : α * dist x y ≤ dist x y)
  · have hi := (integrable_exp_neg_mul_norm_sq (H := H) (α / 2)
        (half_pos hα.1)).hasFiniteIntegral
    simpa only [gibbsPartition, gibbsWeight, U, flatGaussianPotential, neg_mul,
      ← lt_top_iff_ne_top] using (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
        (fun x : H ↦ Real.exp_nonneg (-(α / 2) * ‖x‖ ^ 2)))).mp hi

/-- Given any iteration budget, a finite-partition Gaussian of unit-bounded
smoothness exceeds that budget for every fixed positive step reaching
persistent absolute Euclidean `W₂` accuracy. The start is always `Dirac 0`. -/
theorem flatGaussian_cold_start_exceeds_budget (hd : 0 < Module.finrank ℝ H)
    (ε : ℝ) (hε : 0 < ε) (M : ℕ) :
    ∃ α ∈ Ioc (0 : ℝ) 1, let U : H → ℝ := flatGaussianPotential α
      ConvexOn ℝ univ U ∧ Differentiable ℝ U ∧ LipschitzWith 1 (gradient U) ∧
      gibbsPartition U ≠ ⊤ ∧ ∀ h : ℝ, 0 < h → ∀ N : ℕ,
        (∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac (0 : H)))
          (gibbsMeasure U) ≤ ENNReal.ofReal ε) → M < N := by
  let R := 1 + 2 * ε + 32 * ε * ((M : ℝ) + 1)
  have hR : 1 ≤ R := by
    dsimp [R]
    linarith only [hε, mul_nonneg hε.le (show 0 ≤ (M : ℝ) + 1 by positivity)]
  have hR₀ := zero_lt_one.trans_le hR
  let α := 1 / R ^ 2
  have hα : α ∈ Ioc 0 1 := ⟨by dsimp [α]; positivity,
    (div_le_one (by positivity)).2 (one_le_pow₀ hR)⟩
  obtain ⟨hconv, hdiff, hLip, hZ⟩ := flatGaussian_unit_smooth_finite (H := H) hα
  refine ⟨α, hα, hconv, hdiff, hLip, hZ, ?_⟩
  intro h hh N hacc
  let b := Real.sqrt ((Module.finrank ℝ H : ℝ) / α)
  have hd₁ : (1 : ℝ) ≤ Module.finrank ℝ H := by exact_mod_cast hd
  have hRb : R ≤ b := by
    apply Real.le_sqrt_of_sq_le
    change R ^ 2 ≤ (Module.finrank ℝ H : ℝ) / (1 / R ^ 2)
    rw [div_div_eq_mul_div, div_one]
    exact le_mul_of_one_le_left (sq_nonneg R) hd₁
  have hb := hR₀.trans_le hRb
  have hratio : ε / b ≤ 1 / 2 := (div_le_iff₀ hb).mpr (by
    dsimp only [R] at hRb
    linarith only [hRb, mul_nonneg hε.le (show 0 ≤ (M : ℝ) + 1 by positivity)])
  have hfrac : (1 : ℝ) / 2 ≤ max (1 - ε / b) 0 :=
    le_trans (by linarith) (le_max_left _ _)
  have hbound := (flatGaussian_persistent_iteration_lower (H := H) hα.1 hh hε hd N
    (fun n hn ↦ ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hacc n hn), by
      simpa only [wasserstein2Real, ENNReal.toReal_ofReal hε.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hacc n hn)⟩)).2
  change max (1 - ε / b) 0 ^ 2 * b / (8 * ε) ≤ (N : ℝ) at hbound
  have hnb := (div_le_iff₀ (by positivity : 0 < 8 * ε)).mp hbound
  have hrad := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hfrac 2) hb.le
  have hlower : 32 * ε * (M : ℝ) < b := by dsimp only [R] at hRb; linarith only [hRb,hε]
  exact_mod_cast (show (M : ℝ) < N by
    apply (lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 32 * ε))
    linarith only [hnb,hrad,hlower])

/-- Even if the step is chosen separately for every potential, no finite
iteration count works uniformly over all convex, unit-smooth, normalizable
potentials for the fixed initialization at the origin. -/
theorem no_uniform_cold_start_count_of_finite_partition (hd : 0 < Module.finrank ℝ H)
    (ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ M : ℕ, ∀ U : H → ℝ, ConvexOn ℝ univ U → Differentiable ℝ U →
      LipschitzWith 1 (gradient U) → gibbsPartition U ≠ ⊤ →
      ∃ h : ℝ, 0 < h ∧ ∀ n ≥ M, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac (0 : H)))
        (gibbsMeasure U) ≤ ENNReal.ofReal ε := by
  rintro ⟨M, hM⟩
  obtain ⟨α, _, hconv, hdiff, hLip, hZ, hslow⟩ := flatGaussian_cold_start_exceeds_budget hd ε hε M
  obtain ⟨h, hh, hacc⟩ := hM (flatGaussianPotential α) hconv hdiff hLip hZ
  exact (lt_irrefl M) (hslow h hh M hacc)

/-- Dimension one already prevents a target-uniform complexity guarantee. -/
theorem no_uniform_cold_start_count_real (ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ M : ℕ, ∀ U : ℝ → ℝ, ConvexOn ℝ univ U → Differentiable ℝ U →
      LipschitzWith 1 (gradient U) → gibbsPartition U ≠ ⊤ →
      ∃ h : ℝ, 0 < h ∧ ∀ n ≥ M, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac (0 : ℝ)))
        (gibbsMeasure U) ≤ ENNReal.ofReal ε :=
  no_uniform_cold_start_count_of_finite_partition (by simp) ε hε

end ULA.Convex
