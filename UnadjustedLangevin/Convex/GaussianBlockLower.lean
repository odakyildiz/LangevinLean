import UnadjustedLangevin.Convex.ModeStartLower
import UnadjustedLangevin.LSI.GaussianDrift
import UnadjustedLangevin.Projection

set_option linter.style.header false

/-! # Step restriction forced by a Gaussian factor at every subsequent iterate -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ULA.Convex

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [FiniteDimensional ℝ K] [MeasurableSpace K] [BorelSpace K]

/-- The projected second moment evolves exactly if the potential has a quadratic
factor with curvature α in the projected coordinates. -/
theorem ula_projected_quadratic_moment_step (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (P : H →L[ℝ] K)
    (hNoise : (stdGaussian H).map P = stdGaussian K) (α : ℝ)
    (hgrad : ∀ x, P (gradient U x) = α • P x)
    (μ : Measure H) [IsProbabilityMeasure μ] (hp : MemLp P 2 μ) {h : ℝ} (hh : 0 ≤ h) :
    (∫ x, ‖P x‖ ^ 2 ∂ulaLawStep U h μ) =
      (1 - α * h) ^ 2 * (∫ x, ‖P x‖ ^ 2 ∂μ) + 2 * h * (Module.finrank ℝ K : ℝ) := by
  let F (p : K × K) := ‖(1 - α * h) • p.1 + Real.sqrt (2 * h) • p.2‖ ^ 2
  have hF : Continuous F := by dsimp [F]; fun_prop
  have himg : MemLp (fun x : K ↦ x) 2 (μ.map P) :=
    (memLp_map_measure_iff (by fun_prop) P.continuous.measurable.aemeasurable).mpr hp
  have : IsProbabilityMeasure (μ.map P) :=
    (Measure.isProbabilityMeasure_map_iff P.continuous.measurable.aemeasurable).mpr inferInstance
  have he := ULA.LSI.integral_norm_sq_affine_stdGaussian (μ.map P) id himg
    (1 - α * h) (Real.sqrt (2 * h))
  change (∫ p, F p ∂(μ.map P).prod (stdGaussian K)) = _ at he
  rw [← hNoise, Measure.map_prod_map _ _ P.continuous.measurable P.continuous.measurable,
    integral_map (P.continuous.measurable.prodMap P.continuous.measurable).aemeasurable
      hF.aestronglyMeasurable, integral_map P.continuous.measurable.aemeasurable (by fun_prop),
    Real.sq_sqrt (by positivity)] at he
  rw [ulaLawStep, integral_map (malaProposal_measurable U h L hLip).aemeasurable (by fun_prop)]
  apply Eq.trans _ he
  apply integral_congr_ae
  apply ae_of_all
  intro p
  simp only [F, malaProposal, map_add, map_sub, map_smul, hgrad, Prod.map, one_smul, sub_smul,
    smul_smul, mul_comm α h]

/-- A uniformly bounded nonnegative sequence obeying an affine variance recurrence
has a ceiling at least as large as the fixed point. This also rules out unstable steps. -/
theorem affine_variance_ceiling (m : ℕ → ℝ) {r c S : ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 ≤ m i) (hb : ∀ i, m i ≤ S)
    (hstep : ∀ i, m (i + 1) = r * m i + c) : c ≤ (1 - r) * S := by
  by_contra! h
  let δ := min c (c - (1 - r) * S)
  have hδ : 0 < δ := lt_min hc (sub_pos.mpr h)
  have hinc (i : ℕ) : m i + δ ≤ m (i + 1) := by
    rw [hstep]
    by_cases hr : r ≤ 1
    · have he := mul_le_mul_of_nonneg_left (hb i) (sub_nonneg.mpr hr)
      have hd : δ ≤ c - (1 - r) * S := min_le_right _ _
      linarith
    · have he := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hr)) (hm i)
      have hd : δ ≤ c := min_le_left _ _
      linarith
  have hlin (i : ℕ) : (i : ℝ) * δ ≤ m i := by
    induction i with
    | zero => simpa using hm 0
    | succ i ih => push_cast; linarith [hinc i]
  obtain ⟨i, hi⟩ := exists_nat_gt (S / δ)
  exact (not_lt_of_ge ((hlin i).trans (hb i))) ((div_lt_iff₀ hδ).mp hi)

/-- A unit-curvature Gaussian factor forces step size at most 4ε/√k.
The Wasserstein hypothesis is on all later iterates of ordinary ULA.
The target input is just the projected second moment, and the initialization
can be any probability with finite second moment. -/
theorem ula_step_le_of_persistent_gaussian_block (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (P : H →L[ℝ] K) (hP : ‖P‖ ≤ 1)
    (hNoise : (stdGaussian H).map P = stdGaussian K)
    (hgrad : ∀ x, P (gradient U x) = P x)
    (μ π : Measure H) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hk : 0 < Module.finrank ℝ K)
    (hπ : Hilbert.projectedRMS π P 0 ≤ ENNReal.ofReal (Real.sqrt (Module.finrank ℝ K)))
    {h ε : ℝ} (hh : 0 < h) (hε : 0 ≤ ε) (N : ℕ)
    (hacc : ∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] μ) π ≠ ⊤ ∧
      wasserstein2Real ((ulaLawStep U h)^[n] μ) π ≤ ε) :
    Real.sqrt (Module.finrank ℝ K) * h ≤ 4 * ε := by
  let ν (n : ℕ) := (ulaLawStep U h)^[n] μ
  let k : ℝ := Module.finrank ℝ K
  have hk' : 0 < k := by dsimp [k]; exact_mod_cast hk
  have hprob (n : ℕ) : IsProbabilityMeasure (ν n) :=
    ulaLawStep_iterate_isProbability U L hLip h μ n
  have hmem (n : ℕ) : MemLp (fun x : H ↦ x) 2 (ν n) := by
    induction n with
    | zero => exact hμ
    | succ n ih =>
      have := hprob n
      change MemLp _ 2 ((ulaLawStep U h)^[n+1] μ)
      rw [Function.iterate_succ_apply']
      exact ulaLawStep_memLp_two U L hLip h (ν n) ih
  have hpm (n : ℕ) : MemLp P 2 (ν n) := P.lipschitzWith.comp_memLp (map_zero P) (hmem n)
  let m (i : ℕ) := ∫ x, ‖P x‖ ^ 2 ∂ν (N + i)
  have hrec (i : ℕ) : m (i + 1) = (1 - h) ^ 2 * m i + 2 * h * k := by
    have := hprob (N+i)
    simpa only [m, ν, ← Nat.add_assoc, Function.iterate_succ_apply', one_mul] using
      ula_projected_quadratic_moment_step U L hLip P hNoise 1 (by simpa using hgrad)
        (ν (N+i)) (hpm _) hh.le
  have hnonneg (i : ℕ) : 0 ≤ m i := integral_nonneg fun _ ↦ sq_nonneg _
  have hbd (i : ℕ) : m i ≤ (ε + Real.sqrt k) ^ 2 := by
    obtain ⟨hf, he⟩ := hacc (N+i) (Nat.le_add_right ..)
    have hr := Hilbert.projectedRMSReal_le_wasserstein2Real_add P hP (0 : K) _ (Real.sqrt_nonneg _)
      hf hπ
    have hfin : Hilbert.projectedRMS (ν (N+i)) P 0 ≠ ⊤ := by
      simpa [Hilbert.projectedRMS] using (hpm (N+i)).eLpNorm_ne_top
    rw [Hilbert.projectedRMSReal_eq_sqrt_integral _ _ _ hfin] at hr
    simp only [sub_zero] at hr
    exact (Real.sqrt_le_iff.mp (hr.trans (add_le_add_left he _))).2
  have hbound := affine_variance_ceiling m (by positivity : 0 < 2*h*k) hnonneg hbd hrec
  let b := Real.sqrt k
  have hb : 0 < b := Real.sqrt_pos.mpr hk'
  have hb2 : b^2 = k := Real.sq_sqrt hk'.le
  change 2*h*k ≤ (1-(1-h)^2)*(ε+b)^2 at hbound
  have h1 : k ≤ (1 - h / 2) * (ε+b)^2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2*h by positivity)).mp
    nlinarith only [hbound]
  have hsmall : h / 2 < 1 := by
    by_contra! hn
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) (sq_nonneg (ε+b)), h1, hk']
  have hsq : (1-h/4)^2 ≥ 1-h/2 := by nlinarith [sq_nonneg h]
  have hroot : b ≤ (1-h/4)*(ε+b) := by
    apply (sq_le_sq₀ hb.le (mul_nonneg (by linarith) (by positivity))).mp
    rw [mul_pow, hb2]
    exact h1.trans (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
  change b*h ≤ 4*ε
  nlinarith [mul_nonneg hh.le hε]

/-- The time required to reach a displaced target mean and the step restriction from
an independent quadratic factor both apply to the same run. -/
theorem ula_persistent_iteration_lower (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (P : H →L[ℝ] K) (hP : ‖P‖ ≤ 1)
    (hNoise : (stdGaussian H).map P = stdGaussian K)
    (hgrad : ∀ x, P (gradient U x) = P x)
    (v : H) (hv : ‖v‖ = 1) {b : ℝ} (hb₀ : 0 ≤ b) (hb : ∀ x, -b ≤ inner ℝ v (gradient U x))
    (π : Measure H) [IsProbabilityMeasure π] (hπ₂ : MemLp id 2 π)
    (hk : 0 < Module.finrank ℝ K)
    (hπ : Hilbert.projectedRMS π P 0 ≤ ENNReal.ofReal (Real.sqrt (Module.finrank ℝ K)))
    {h ε : ℝ} (hh : 0 < h) (hε : 0 ≤ ε) (N : ℕ)
    (hacc : ∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac 0)) π ≠ ⊤ ∧
      wasserstein2Real ((ulaLawStep U h)^[n] (Measure.dirac 0)) π ≤ ε) :
    ((∫ x, inner ℝ v x ∂π) - ε) * Real.sqrt (Module.finrank ℝ K) ≤ 4 * b * N * ε := by
  have hinit : MemLp (id : H → H) 2 (Measure.dirac 0) :=
    (ula_dirac_directional_mean_le U L hLip hh.le v hb 0).1
  have hs := ula_step_le_of_persistent_gaussian_block U L hLip P hP hNoise hgrad
    (Measure.dirac 0) π hinit hk hπ hh hε N hacc
  have ht := ula_time_lower_of_directional_mean U L hLip hh.le v hv hb π hπ₂ N (hacc N le_rfl).2
  calc
    _ ≤ (b * N * h) * Real.sqrt (Module.finrank ℝ K) :=
      mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _)
    _ = (b * N) * (Real.sqrt (Module.finrank ℝ K) * h) := by ring
    _ ≤ (b * N) * (4 * ε) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

end ULA.Convex
