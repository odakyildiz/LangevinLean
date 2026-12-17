import UnadjustedLangevin.Convex.ColdWindow
import ProximalLangevin.MeanFieldDrift

set_option linter.style.header false

/-! # A lower bound from persistence of the initial mean

A linear comparison of the mean is effective when the difference between
the gradient and L times the displacement is small. There is always a
valid comparison coefficient, even when the tails are linear.
-/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The residual can always be bounded with coefficient L by nonexpansivity
of the deterministic map at step 1/L. -/
theorem cold_mean_residual_le (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (c : E) (hcrit : gradient U c = 0) (z : E) :
    ‖gradient U z - (L : ℝ) • (z - c)‖ ≤ (L : ℝ) * ‖z - c‖ := by
  have hp := convex_proposal_nonexpansive U L hconv hU hLip
    (one_div_pos.mpr hL).le (by rw [mul_one_div_cancel hL.ne']; norm_num) z c 0
  simp only [malaProposal, hcrit, smul_zero, add_zero, sub_zero] at hp
  have he : (L : ℝ) • (z - (1 / (L : ℝ)) • gradient U z - c) =
      (L : ℝ) • (z - c) - gradient U z := by
    rw [smul_sub, smul_sub, smul_smul, mul_one_div_cancel hL.ne', one_smul, smul_sub]
    abel
  rw [norm_sub_rev, ← he, norm_smul, Real.norm_eq_abs, abs_of_pos hL]
  exact mul_le_mul_of_nonneg_left hp hL.le

private theorem cold_mean_update (U : E → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (c : E) (h : ℝ)
    (μ : Measure E) [IsProbabilityMeasure μ] (hm : MemLp (fun z ↦ z - c) 2 μ)
    (f : E → E) (hf : Integrable f μ) (hf' : ∀ z, f z = gradient U z - (L : ℝ) • (z - c)) :
    (∫ z, z - c ∂ulaLawStep U h μ) = (1 - h * (L : ℝ)) • (∫ z, z - c ∂μ) -
      h • (∫ z, f z ∂μ) := by
  let F (p : E × E) := malaProposal U h p.1 p.2
  let X (z : E) := z - c
  let G (z : E) := (1 - h * (L : ℝ)) • X z - h • f z
  let Q := stdGaussian E
  have hF : Measurable F := malaProposal_measurable U h L hLip
  have hform (p : E × E) : F p - c = G p.1 + Real.sqrt (2 * h) • p.2 := by
    simp only [F, G, X, malaProposal, hf', sub_smul, one_smul, smul_sub, mul_smul]
    abel
  change (∫ z, z - c ∂(μ.prod Q).map F) = _
  rw [integral_map hF.aemeasurable (by fun_prop)]
  simp_rw [hform]
  have hi : Integrable X μ := hm.integrable (by norm_num)
  have hg : Integrable G μ := (hi.smul (1 - h * (L : ℝ))).sub (hf.smul h)
  have hz : Integrable (fun z : E ↦ z) Q := IsGaussian.integrable_id
  have hin : Integrable (fun p : E × E ↦ Real.sqrt (2 * h) • p.2) (μ.prod Q) :=
    (hz.comp_snd μ).smul (Real.sqrt (2 * h))
  rw [integral_add (hg.comp_fst Q) hin, integral_smul,
    integral_fun_fst (μ := μ) (ν := Q) G, integral_fun_snd (μ := μ) (ν := Q) (fun z : E ↦ z),
    integral_id_stdGaussian, smul_zero, smul_zero, add_zero, probReal_univ, one_smul]
  unfold G
  have hi₁ : Integrable (fun z ↦ (1 - h * (L : ℝ)) • X z) μ :=
    hi.smul (1 - h * (L : ℝ))
  have hi₂ : Integrable (fun z ↦ h • f z) μ := hf.smul h
  rw [integral_sub hi₁ hi₂, integral_smul, integral_smul]

private theorem cold_mean_norm (μ : Measure E) [IsProbabilityMeasure μ]
    (f : E → E) (β : ℝ) (hβ : 0 ≤ β) (c : E) (R : ℝ) (hR : 0 ≤ R)
    (hres : ∀ z, ‖f z‖ ≤ β * ‖z - c‖) (hm : MemLp (fun z ↦ z - c) 2 μ)
    (hf : Integrable f μ) (hsq : (∫ z, ‖z - c‖ ^ 2 ∂μ) ≤ R ^ 2) :
    ‖∫ z, f z ∂μ‖ ≤ β * R := by
  have hi := hm.norm.integrable (by norm_num)
  have hj := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le
    (by fun_prop) isClosed_Ici (ae_of_all μ fun z ↦ norm_nonneg (z - c))
    hi hm.norm.integrable_sq
  have hh : (∫ z, ‖z - c‖ ∂μ) ≤ R := le_of_sq_le_sq (hj.trans hsq) hR
  exact (norm_integral_le_integral_norm _).trans <|
    (integral_mono hf.norm (hi.const_mul β) hres).trans <| by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hh hβ

private theorem cold_mean_geometric {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (f : ℕ → ℝ) (N : ℕ) (h₀ : c ≤ f 0)
    (hf : ∀ n < N, a * f n ≤ f (n + 1) + (1 - a) * b) :
    c * a ^ N ≤ f N + b := by
  have h (n : ℕ) (hn : n ≤ N) : c * a ^ n ≤ f n + b := by
    induction n with
    | zero => simpa using h₀.trans (le_add_of_nonneg_right hb)
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      linarith only [mul_le_mul_of_nonneg_right (ih (by omega)) ha, hf n hn]
  exact h N le_rfl

/-- A lower estimate on the remaining mean displacement at one iterate. -/
theorem convex_ula_cold_mean_displacement (U : E → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U))
    (c : E) (hcrit : gradient U c = 0) (x : E) (β : ℝ) (hβ : 0 ≤ β)
    (hres : ∀ z, ‖gradient U z - (L : ℝ) • (z - c)‖ ≤ β * ‖z - c‖)
    {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1) (N : ℕ) :
    let ν := (ulaLawStep U h)^[N] (Measure.dirac x)
    let d := (Module.finrank ℝ E : ℝ)
    MemLp (fun z ↦ z) 2 ν ∧
    ‖x - c‖ * (1 - h * (L : ℝ)) ^ N ≤ ‖∫ z, z - c ∂ν‖ +
      β / (L : ℝ) * Real.sqrt (‖x - c‖ ^ 2 + 2 * ((N : ℝ) * h) * d) := by
  intro ν d
  let μ (n : ℕ) := (ulaLawStep U h)^[n] (Measure.dirac x)
  let r (z : E) := gradient U z - (L : ℝ) • (z - c)
  let a := 1 - h * (L : ℝ)
  let R := Real.sqrt (‖x - c‖ ^ 2 + 2 * ((N : ℝ) * h) * d)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  let m (n : ℕ) := ∫ z, z - c ∂μ n
  have ha : 0 ≤ a := sub_nonneg.mpr hstep
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hprob (n : ℕ) : IsProbabilityMeasure (μ n) :=
    ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac x) n
  have hm (n : ℕ) : MemLp (fun z ↦ z - c) 2 (μ n) ∧
      (∫ z, ‖z - c‖ ^ 2 ∂μ n) ≤ ‖x - c‖ ^ 2 + 2 * ((n : ℝ) * h) * d := by
    obtain ⟨y, hy, he, ht⟩ := cold_tracking U L hconv hU hLip hh hstep c x n
    rw [hcrit, norm_zero, mul_zero] at he
    rw [sub_eq_zero.mp (norm_eq_zero.mp (he.antisymm (norm_nonneg _)))] at hy ht
    exact ⟨hy, ht⟩
  have hc : Continuous r := by have := hLip.continuous; unfold r; fun_prop
  have hg := cold_mean_geometric ha (show 0 ≤ β / (L : ℝ) * R by positivity)
    (fun n ↦ ‖m n‖) N (show ‖x - c‖ ≤ ‖m 0‖ by simp [m, μ]) (by
      intro n hn
      have hi : Integrable r (μ n) :=
        (((hm n).1.norm.integrable (by norm_num)).const_mul β).mono'
          hc.aestronglyMeasurable (ae_of_all _ hres)
      have hR' : (∫ z, ‖z - c‖ ^ 2 ∂μ n) ≤ R ^ 2 := by
        unfold R
        rw [Real.sq_sqrt (by positivity)]
        refine (hm n).2.trans ?_
        gcongr
      have hb := cold_mean_norm (μ n) r β hβ c R hR hres (hm n).1 hi hR'
      have he : m (n + 1) = a • m n - h • (∫ z, r z ∂μ n) := by
        unfold m
        rw [show μ (n + 1) = ulaLawStep U h (μ n) from Function.iterate_succ_apply' ..]
        exact cold_mean_update U L hLip c h (μ n) (hm n).1 r hi (fun _ ↦ rfl)
      have he' := sub_eq_iff_eq_add'.mp he.symm
      calc
        a * ‖m n‖ = ‖a • m n‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
        _ ≤ ‖m (n + 1)‖ + h * (β * R) := by
          rw [he', add_comm]
          refine (norm_add_le ..).trans ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hh.le)
        _ = _ := by unfold a; field_simp; ring)
  refine ⟨?_, hg⟩
  simpa only [Pi.add_def, sub_add_cancel] using (hm N).1.add (memLp_const c)

/-- Mean obstruction for any fixed step with hL ≤ 1. The coefficient β
controls the residual uniformly, so a smaller coefficient gives a stronger
bound. The chain is the original fixed-step ULA. -/
theorem convex_ula_cold_mean (U : E → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (hcrit : gradient U c = 0) (x : E) (β : ℝ) (hβ : 0 ≤ β)
    (hres : ∀ z, ‖gradient U z - (L : ℝ) • (z - c)‖ ≤ β * ‖z - c‖)
    {h ε : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1) (hε : 0 < ε) (N : ℕ)
    (hacc : wasserstein2 ((ulaLawStep U h)^[N] (Measure.dirac x)) (gibbsMeasure U) ≤
      ENNReal.ofReal ε) :
    let d := (Module.finrank ℝ E : ℝ)
    ‖x - c‖ * (1 - h * (L : ℝ)) ^ N ≤ ε + ‖∫ z, z - c ∂gibbsMeasure U‖ +
      β / (L : ℝ) * Real.sqrt (‖x - c‖ ^ 2 + 2 * ((N : ℝ) * h) * d) := by
  intro d
  let μ (n : ℕ) := (ulaLawStep U h)^[n] (Measure.dirac x)
  let π := gibbsMeasure U
  let m (n : ℕ) := ∫ z, z - c ∂μ n
  have : IsProbabilityMeasure (μ N) := ulaLawStep_iterate_isProbability U L hLip h _ _
  have : IsProbabilityMeasure π := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  obtain ⟨hid, hg⟩ :=
    convex_ula_cold_mean_displacement U L hL hconv hU hLip c hcrit x β hβ hres hh hstep N
  have hp : MemLp (fun z ↦ z) 2 π :=
    convex_gibbs_memLp_id U hU.continuous hconv hZ 2 (by norm_num)
  have ht : LipschitzWith 1 (fun z : E ↦ z - c) := by
    exact LipschitzWith.of_dist_le_mul fun z w ↦ by simp
  have hw := ProximalLangevin.integral_lipschitz_wasserstein2 (μ N) π hid hp ht
  rw [NNReal.coe_one, one_mul] at hw
  have hw' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hacc
  rw [ENNReal.toReal_ofReal hε.le] at hw'
  have hb : ‖m N‖ ≤ ε + ‖∫ z, z - c ∂π‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add (hw.trans hw') le_rfl)
  exact hg.trans (add_le_add hb le_rfl)

end ULA.Convex
