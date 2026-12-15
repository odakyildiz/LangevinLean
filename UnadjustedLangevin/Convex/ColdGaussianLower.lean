import UnadjustedLangevin.Convex.FlatGaussianScale

set_option linter.style.header false

/-! # An exponential cold-start obstruction for ordinary ULA -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- Exact recursion for a centered scalar coordinate of the frozen-gradient kernel. -/
theorem ula_centered_coordinate_second_moment (U : H → ℝ) (L : ℝ≥0)
    (hL : LipschitzWith L (gradient U)) (P : H →L[ℝ] ℝ)
    (hNoise : (stdGaussian H).map P = stdGaussian ℝ) (b α : ℝ)
    (hgrad : ∀ x, P (gradient U x) = α * (P x - b))
    (μ : Measure H) [IsProbabilityMeasure μ] (hμ : MemLp (fun x ↦ P x - b) 2 μ)
    {h : ℝ} (hh : 0 ≤ h) :
    (∫ x, (P x-b)^2 ∂ulaLawStep U h μ) =
      (1-α*h)^2 * (∫ x, (P x-b)^2 ∂μ) + 2*h := by
  let A := fun x ↦ P x - b
  have hm : Measurable A := P.continuous.measurable.sub_const b
  have hp := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr (inferInstance : IsProbabilityMeasure μ)
  let : IsProbabilityMeasure (μ.map A) := hp
  have hAm : MemLp (fun x : ℝ ↦ x) 2 (μ.map A) :=
    (memLp_map_measure_iff (by fun_prop) hm.aemeasurable).mpr hμ
  let F := fun z : ℝ × ℝ ↦ ‖(1-α*h) • z.1 + Real.sqrt (2*h) • z.2‖^2
  have hF : Continuous F := by unfold F; fun_prop
  have he := ULA.LSI.integral_norm_sq_affine_stdGaussian (μ.map A) id hAm
    (1-α*h) (Real.sqrt (2*h))
  change (∫ z, F z ∂(μ.map A).prod (stdGaussian ℝ)) = _ at he
  rw [← hNoise, Measure.map_prod_map _ _ hm P.continuous.measurable,
    integral_map (hm.prodMap P.continuous.measurable).aemeasurable hF.aestronglyMeasurable,
    integral_map hm.aemeasurable (by fun_prop), Real.sq_sqrt (by positivity)] at he
  simp only [Module.finrank_self, Nat.cast_one, mul_one, id_eq, Real.norm_eq_abs, sq_abs] at he
  rw [ulaLawStep, integral_map (malaProposal_measurable U h L hL).aemeasurable (by fun_prop)]
  apply Eq.trans _ he
  apply integral_congr_ae
  exact ae_of_all _ fun z ↦ by
    simp only [F,A,malaProposal,map_add,map_sub,map_smul,hgrad,Prod.map,smul_eq_mul,Real.norm_eq_abs,sq_abs]
    ring

private theorem projected_rms_transfer {μ π : Measure H} (P : H →L[ℝ] ℝ) (hP : ‖P‖ ≤ 1)
    (b : ℝ) (hμ : MemLp (fun x ↦ P x - b) 2 μ) (hπ : MemLp (fun x ↦ P x - b) 2 π)
    {ε : ℝ} (hacc : wasserstein2 μ π ≤ ENNReal.ofReal ε) (hε : 0 ≤ ε) :
    Real.sqrt (∫ x, (P x-b)^2 ∂μ) ≤ ε + Real.sqrt (∫ x, (P x-b)^2 ∂π) := by
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hacc
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hacc
  rw [ENNReal.toReal_ofReal hε] at hr
  have hpos : 0 ≤ ∫ x, (P x-b)^2 ∂π := integral_nonneg fun x ↦ sq_nonneg (P x-b)
  have hc := Hilbert.projectedRMS_le_of_secondMoment π P b (Real.sqrt (∫ x, (P x-b)^2 ∂π)) (Real.sqrt_nonneg _) hπ
    (by simpa only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hpos] using (le_refl (∫ x, (P x-b)^2 ∂π)))
  have he := Hilbert.projectedRMSReal_le_wasserstein2Real_add P hP b _ (Real.sqrt_nonneg _) hf hc
  rw [Hilbert.projectedRMSReal_eq_sqrt_integral _ _ _ hμ.eLpNorm_ne_top] at he
  simpa only [Real.norm_eq_abs,sq_abs] using he.trans (add_le_add_left hr _)

/-- The stiff coordinate bounds the step. The initially flat coordinate then
needs diffusive time to acquire its target variance. Both tests use the
original chain and the same fixed step. -/
theorem cold_ula_two_coordinate_lower (U : H → ℝ) (L : ℝ≥0)
    (hL : LipschitzWith L (gradient U)) (P Q : H →L[ℝ] ℝ) (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1)
    (hNoiseP : (stdGaussian H).map P = stdGaussian ℝ) (hNoiseQ : (stdGaussian H).map Q = stdGaussian ℝ)
    (α σ : ℝ) (ha : 0 < α) (ha₁ : α ≤ 1) (hσ : 0 ≤ σ)
    (hp : ∀ x, P (gradient U x) = α * P x) (hq : ∀ x, Q (gradient U x) = Q x - 1)
    (π : Measure H) [IsProbabilityMeasure π] (hπ : MemLp id 2 π)
    (hv : (∫ x, (P x)^2 ∂π) = σ^2)
    (hvQ : (∫ x, (Q x-1)^2 ∂π) = 1)
    {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (N : ℕ)
    (hacc : ∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac 0)) π ≤ ENNReal.ofReal ε) :
    h < 2 ∧ h ≤ 4*ε ∧ max (σ-ε) 0 ^ 2 / 4 ≤ (N:ℝ) ∧
      max (σ-ε) 0 ^ 2 / (8*ε) ≤ (N:ℝ) := by
  let ν := fun n : ℕ ↦ (ulaLawStep U h)^[n] (Measure.dirac (0:H))
  have hprob (n : ℕ) : IsProbabilityMeasure (ν n) := ulaLawStep_iterate_isProbability U L hL h _ n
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
      exact ulaLawStep_memLp_two U L hL h (ν n) ih
  have projMem (T : H →L[ℝ] ℝ) (b : ℝ) (μ : Measure H) [IsProbabilityMeasure μ]
      (hm : MemLp id 2 μ) : MemLp (fun x ↦ T x-b) 2 μ :=
    (T.lipschitzWith.comp_memLp (map_zero T) hm).sub (memLp_const b)
  let m := fun n ↦ ∫ x, (Q x-1)^2 ∂ν n
  let B := ε + Real.sqrt (∫ x, (Q x-1)^2 ∂π)
  have hbd (i : ℕ) : m (N+i) ≤ B^2 := by
    have := hprob (N+i)
    have he := projected_rms_transfer Q hQ 1 (projMem Q 1 _ (hmem (N+i))) (projMem Q 1 π hπ)
      (hacc (N+i) (Nat.le_add_right ..)) hε.le
    exact (Real.sqrt_le_iff.mp he).2
  have hrec (n) : m (n+1) = (1-h)^2 * m n + 2*h := by
    have := hprob n
    simpa only [m,ν,Function.iterate_succ_apply',one_mul] using ula_centered_coordinate_second_moment
      U L hL Q hNoiseQ 1 1 (by simpa using hq) (ν n) (projMem Q 1 _ (hmem n)) hh.le
  have hst := affine_variance_ceiling (fun i ↦ m (N+i)) (by positivity : 0 < 2*h)
    (fun i ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbd (fun i ↦ hrec (N+i))
  have hlim : h < 2 := by
    by_contra! hge
    have hs : 1 ≤ (1-h)^2 := by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hge)]
    nlinarith only [hst,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sq_nonneg B),hh]
  have hcap : h ≤ 4*ε := by
    have hB : B = ε+1 := by simp [B,hvQ]
    rw [hB] at hst
    have h1 : 1 ≤ (1-h/2)*(ε+1)^2 := by
      apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*h)).mp
      nlinarith only [hst]
    have hsq : 1 ≤ ((1-h/4)*(ε+1))^2 := by
      rw [mul_pow]
      exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg h]) (sq_nonneg _))
    have hroot : 1 ≤ (1-h/4)*(ε+1) := (sq_le_sq₀ zero_le_one
      (mul_nonneg (by linarith) (by linarith))).mp (by simpa using hsq)
    nlinarith only [hroot,mul_nonneg hh.le hε.le]
  let v := fun n ↦ ∫ x, (P x)^2 ∂ν n
  have hran : 0 ≤ α*h := mul_nonneg ha.le hh.le
  have hcoef : (1-α*h)^2 ≤ 1 := by
    have hx := (mul_le_mul_of_nonneg_right ha₁ hh.le).trans (by linarith : 1*h ≤ 2)
    nlinarith only [mul_nonneg hran (sub_nonneg.mpr hx)]
  have hvar (n : ℕ) : v n ≤ 2*h*n := by
    induction n with
    | zero => simp [v,ν]
    | succ n ih =>
      have := hprob n
      have he := ula_centered_coordinate_second_moment U L hL P hNoiseP 0 α (by simpa using hp)
        (ν n) (projMem P 0 _ (hmem n)) hh.le
      simp only [sub_zero] at he
      change (∫ x, (P x)^2 ∂(ulaLawStep U h)^[n+1] (Measure.dirac 0)) ≤ _
      rw [Function.iterate_succ_apply', he]
      push_cast
      have hx := mul_le_mul_of_nonneg_right hcoef (integral_nonneg (μ := ν n) (fun x ↦ sq_nonneg (P x)))
      change _ * v n ≤ 1 * v n at hx
      change _ * v n + _ ≤ _
      linarith
  have := hprob N
  have hdist := projected_rms_transfer P hP 0 (projMem P 0 π hπ) (projMem P 0 _ (hmem N))
    (by rw [WassersteinMixing.wasserstein2_symm]; exact hacc N le_rfl) hε.le
  simp only [sub_zero, hv, Real.sqrt_sq hσ] at hdist
  have hr : max (σ-ε) 0 ≤ Real.sqrt (v N) := max_le (by linarith only [hdist]) (Real.sqrt_nonneg _)
  have hsq := pow_le_pow_left₀ (le_max_right (σ-ε) 0) hr 2
  rw [Real.sq_sqrt (integral_nonneg (fun x ↦ sq_nonneg (P x)))] at hsq
  refine ⟨hlim, hcap, ?_, ?_⟩
  · nlinarith only [hsq, hvar N, mul_le_mul_of_nonneg_right hlim.le (Nat.cast_nonneg (α := ℝ) N)]
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hsq, hvar N, mul_le_mul_of_nonneg_right hcap (Nat.cast_nonneg (α := ℝ) N)]

end ULA.Convex
