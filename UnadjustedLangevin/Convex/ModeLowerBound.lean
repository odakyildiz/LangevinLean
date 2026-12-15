import UnadjustedLangevin.Convex.GaussianBlockLower
import UnadjustedLangevin.Convex.ModeCovariance

set_option linter.style.header false

/-! # The Gaussian coordinates of the tapered target -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

private abbrev Block (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Projection onto the last block of coordinates. -/
def modeGaussianProjection (k : ℕ) : ModeSpace k →L[ℝ] Block k :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : Fin k ↦ EuclideanSpace.proj (some (Sum.inr i))))

theorem modeGaussianProjection_norm_le (k : ℕ) : ‖modeGaussianProjection k‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_option,
    Fintype.sum_sum_type]
  change ∑ i : Fin k, x (some (.inr i)) ^ 2 ≤ _
  dsimp
  linarith only [sq_nonneg (x none), Finset.sum_nonneg (s := Finset.univ)
    (fun (i : Fin k) _ ↦ sq_nonneg (x (some (.inl i))))]

theorem modeGaussianProjection_noise (k : ℕ) :
    (stdGaussian (ModeSpace k)).map (modeGaussianProjection k) = stdGaussian (Block k) := by
  let Q := Measure.pi (fun _ : Option (Fin k ⊕ Fin k) ↦ gaussianReal 0 1)
  let j (i : Fin k) : Option (Fin k ⊕ Fin k) := some (.inr i)
  let f (x : Option (Fin k ⊕ Fin k) → ℝ) (i : Fin k) := x (j i)
  have hi : Function.Injective j := fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)
  have hind : iIndepFun (fun i (x : Option (Fin k ⊕ Fin k) → ℝ) ↦ x i) Q :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hmap := (hind.precomp hi).map_fun_eq_pi_map
    (fun i ↦ (measurable_pi_apply (j i)).aemeasurable)
  have hcoord (i : Fin k) : Q.map (fun x ↦ x (j i)) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ ↦ gaussianReal 0 1) (j i)).map_eq
  change Q.map f = Measure.pi (fun i : Fin k ↦ Q.map (fun x ↦ x (j i))) at hmap
  simp_rw [hcoord] at hmap
  rw [← map_pi_eq_stdGaussian, Measure.map_map (modeGaussianProjection k).continuous.measurable
    (by fun_prop), ← map_pi_eq_stdGaussian, ← hmap, Measure.map_map (by fun_prop) (by
      dsimp [f]; fun_prop)]
  rfl

/-- Combine the two marginal constraints for the tapered potential. -/
private theorem modePotential_iteration_lower_of_moments (k : ℕ) (hk : 2 ≤ k) {h ε : ℝ}
    (hh : 0 < h) (hε : 0 ≤ ε) (N : ℕ)
    (hmean : (k : ℝ) - 128 * Real.exp 4 ≤ ∫ x : ModeSpace k, x none ∂gibbsMeasure (modePotential k))
    (hsecond : (∫ x : ModeSpace k, ∑ i : Fin k, x (some (.inr i)) ^ 2
      ∂gibbsMeasure (modePotential k)) = (k : ℝ))
    (hacc : ∀ n ≥ N, wasserstein2 ((ulaLawStep (modePotential k) h)^[n] (Measure.dirac 0))
      (gibbsMeasure (modePotential k)) ≠ ⊤ ∧
      wasserstein2Real ((ulaLawStep (modePotential k) h)^[n] (Measure.dirac 0))
        (gibbsMeasure (modePotential k)) ≤ ε) :
    ((k : ℝ) - 128 * Real.exp 4 - ε) * Real.sqrt k ≤ 12 * N * ε := by
  let U := modePotential k
  let π := gibbsMeasure U
  let P := modeGaussianProjection k
  have hU := modePotential_differentiable k
  have hZ := modePotential_partition_finite k
  have : IsProbabilityMeasure π := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hπ₂ : MemLp (fun x : ModeSpace k ↦ x) 2 π :=
    convex_gibbs_memLp_id U hU.continuous (modePotential_convex k) hZ 2 (by norm_num)
  have hp : MemLp (fun x ↦ P x - 0) 2 π := by
    simp only [sub_zero]
    exact P.lipschitzWith.comp_memLp (map_zero P) hπ₂
  have hs : (∫ x, ‖P x - 0‖ ^ 2 ∂π) = (k : ℝ) := by
    simp only [sub_zero, EuclideanSpace.real_norm_sq_eq]
    exact hsecond
  have hR : Hilbert.projectedRMS π P 0 ≤
      ENNReal.ofReal (Real.sqrt (Module.finrank ℝ (Block k))) := by
    apply Hilbert.projectedRMS_le_of_secondMoment _ _ _ _ (Real.sqrt_nonneg _) hp
    rw [hs, Real.sq_sqrt (Nat.cast_nonneg _), finrank_euclideanSpace, Fintype.card_fin]
  let v : ModeSpace k := EuclideanSpace.single none 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hgrad (x : ModeSpace k) : P (gradient U x) = P x := by
    ext i
    exact modePotential_gradient_gaussian k x i
  have he := ula_persistent_iteration_lower U 8 (modePotential_lipschitz k hk) P
    (modeGaussianProjection_norm_le k) (modeGaussianProjection_noise k) hgrad v hv
    (by norm_num : (0:ℝ) ≤ 3) (modePotential_gradient_axis k (by omega)) π hπ₂ (by
      rw [finrank_euclideanSpace, Fintype.card_fin]; omega) hR hh hε N hacc
  simp only [v, EuclideanSpace.inner_single_left, one_mul, RCLike.conj_to_real,
    finrank_euclideanSpace, Fintype.card_fin] at he
  apply (mul_le_mul_of_nonneg_right (sub_le_sub_right hmean ε) (Real.sqrt_nonneg _)).trans
  convert he using 1
  norm_num

/-- For this explicit convex, uniformly smooth family the ordinary ULA run from
the unique mode must use order k^(3/2)/ε steps to attain persistent accuracy.
The ambient Euclidean dimension is 2k+1. -/
theorem modePotential_persistent_iteration_lower (k : ℕ) (hk : 2 ≤ k) {h ε : ℝ}
    (hh : 0 < h) (hε : 0 < ε) (N : ℕ)
    (hacc : ∀ n ≥ N, wasserstein2 ((ulaLawStep (modePotential k) h)^[n] (Measure.dirac 0))
      (gibbsMeasure (modePotential k)) ≠ ⊤ ∧
      wasserstein2Real ((ulaLawStep (modePotential k) h)^[n] (Measure.dirac 0))
        (gibbsMeasure (modePotential k)) ≤ ε) :
    (((k : ℝ) - 128 * Real.exp 4 - ε) * Real.sqrt k) / (12 * ε) ≤ (N : ℝ) := by
  apply (div_le_iff₀ (by positivity)).mpr
  have h1 : 1 ≤ k := by omega
  have he := modePotential_iteration_lower_of_moments k hk hh hε.le N
    (modePotential_axial_moments h1).1 (modePotential_gaussian_second_moment h1) hacc
  linarith

/-- A uniform numerical lower bound on every sufficiently large dimension in the family. -/
theorem modePotential_iteration_lower_large_dimension (k : ℕ) (hk : 2 ≤ k)
    (hkLarge : 2 * (128 * Real.exp 4 + 1) ≤ (k : ℝ)) {h ε : ℝ}
    (hh : 0 < h) (hε : 0 < ε) (hε₁ : ε ≤ 1) (N : ℕ)
    (hacc : ∀ n ≥ N, wasserstein2 ((ulaLawStep (modePotential k) h)^[n] (Measure.dirac 0))
      (gibbsMeasure (modePotential k)) ≠ ⊤ ∧
      wasserstein2Real ((ulaLawStep (modePotential k) h)^[n] (Measure.dirac 0))
        (gibbsMeasure (modePotential k)) ≤ ε) :
    (k : ℝ) * Real.sqrt k / (24 * ε) ≤ (N : ℝ) := by
  have he := (div_le_iff₀ (by positivity)).mp
    (modePotential_persistent_iteration_lower k hk hh hε N hacc)
  apply (div_le_iff₀ (by positivity)).mpr
  have hhalf : (k : ℝ) ≤ 2 * ((k : ℝ) - 128 * Real.exp 4 - ε) := by linarith
  linarith only [he, mul_le_mul_of_nonneg_right hhalf (Real.sqrt_nonneg (k : ℝ))]

/-- A globally lower-bounded axial derivative precludes positive strong convexity. -/
theorem modePotential_not_stronglyConvex (k : ℕ) (hk : 0 < k) {m : ℝ} (hm : 0 < m) :
    ¬ StrongConvexOn Set.univ m (modePotential k) := by
  intro hsc
  let v : ModeSpace k := EuclideanSpace.single none 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hmin := (modePotential_isMinOn_iff k 0).mpr rfl
  have hlocal := hmin.isLocalMin Filter.univ_mem
  have hzero : gradient (modePotential k) 0 = 0 := by
    rw [gradient, hlocal.fderiv_eq_zero, map_zero]
  let r := 4 / m
  have hr : 0 < r := div_pos (by norm_num) hm
  have he : m * r = 4 := by dsimp [r]; field_simp
  have hs := ULA.strong_gradient_monotone (modePotential_differentiable k) hsc ((-r) • v) 0
  rw [sub_zero, hzero, sub_zero, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hr,
    hv, mul_one, real_inner_smul_right, real_inner_comm] at hs
  have hb := modePotential_gradient_axis k hk ((-r) • v)
  change -3 ≤ inner ℝ v (gradient (modePotential k) ((-r) • v)) at hb
  nlinarith only [hs, mul_le_mul_of_nonneg_left hb hr.le, congrArg (· * r) he, hr]

/-- A uniformly covariance-bounded convex family and its mode-start iteration
obstruction, with all regularity, scale and initialization hypotheses discharged. -/
theorem mode_start_dimension_obstruction (k : ℕ) (hk : 2 ≤ k) :
    Module.finrank ℝ (ModeSpace k) = 2 * k + 1 ∧
    ConvexOn ℝ Set.univ (modePotential k) ∧ Differentiable ℝ (modePotential k) ∧
    LipschitzWith 9 (gradient (modePotential k)) ∧ gibbsPartition (modePotential k) ≠ ⊤ ∧
    (∀ x, IsMinOn (modePotential k) Set.univ x ↔ x = 0) ∧
    (∀ m : ℝ, 0 < m → ¬ StrongConvexOn Set.univ m (modePotential k)) ∧
    (∀ v : ModeSpace k, variance (fun x ↦ inner ℝ v x) (gibbsMeasure (modePotential k)) ≤
      (13 + 4 * (2048 * Real.exp 4)) * ‖v‖ ^ 2) ∧
    ∀ (h ε : ℝ), 0 < h → 0 < ε → ∀ N : ℕ,
      (∀ n ≥ N, wasserstein2 ((ulaLawStep (modePotential k) h)^[n] (Measure.dirac 0))
        (gibbsMeasure (modePotential k)) ≠ ⊤ ∧
        wasserstein2Real ((ulaLawStep (modePotential k) h)^[n] (Measure.dirac 0))
          (gibbsMeasure (modePotential k)) ≤ ε) →
      (((k : ℝ) - 128 * Real.exp 4 - ε) * Real.sqrt k) / (12 * ε) ≤ (N : ℝ) := by
  refine ⟨?_, modePotential_convex k, modePotential_differentiable k,
    (modePotential_lipschitz k hk).weaken (by norm_num), modePotential_partition_finite k,
    modePotential_isMinOn_iff k, (fun _ hm ↦ modePotential_not_stronglyConvex k (by omega) hm),
    modePotential_variance_inner_le (by omega), ?_⟩
  · simp [ModeSpace, finrank_euclideanSpace, two_mul]
  · exact fun _ _ hh hε N ↦ modePotential_persistent_iteration_lower k hk hh hε N

end ULA.Convex
