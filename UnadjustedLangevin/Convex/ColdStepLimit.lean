import UnadjustedLangevin.Convex.LowerBias
import UnadjustedLangevin.Convex.UniformBound
import UnadjustedLangevin.Projection

set_option linter.style.header false

/-! # Necessary step size for persistent cold-start accuracy

A step that keeps the chain near its Gibbs target must have order at most ε.
The proof uses the centered second moment at all sufficiently late iterates.
It does not require a prior stability restriction or existence of an invariant
law for the chosen step.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

theorem radial_growth_at {p d S h M M' Q G η : ℝ} (hh : 0 < h)
    (hS : 0 < S) (hG : 0 ≤ G) (hp : 0 ≤ p) (hp2 : p ≤ 2 * d) (hpe : p ≤ d + η)
    (hM : M ≤ S) (hM' : M' ≤ S)
    (hnoise : 2 * h * d ≤ M') (he : M' = M - 2 * h * Q + h ^ 2 * G + 2 * h * d)
    (hcs : Q ≤ Real.sqrt G * Real.sqrt M) (hQ : Q ≤ d + η) :
    S * M + h * (h * p ^ 2 - 2 * S * η) ≤ S * M' := by
  have hδ : 0 ≤ S - h * p := by
    linarith only [hnoise, hM', mul_le_mul_of_nonneg_left hp2 hh.le]
  have hs : Q ≤ Real.sqrt G * Real.sqrt S :=
    hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM) (Real.sqrt_nonneg _))
  have hsq : (Real.sqrt G * Real.sqrt S) ^ 2 = G * S := by
    rw [mul_pow, Real.sq_sqrt hG, Real.sq_sqrt hS.le]
  have hcs' : 0 ≤ G * S + p ^ 2 - 2 * p * Q := by
    nlinarith only [mul_le_mul_of_nonneg_left hs hp,
      sq_nonneg (p - Real.sqrt G * Real.sqrt S), hsq]
  have t₁ := mul_nonneg (sq_nonneg h) hcs'
  have t₂ := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * h) hδ) (sub_nonneg.mpr hQ)
  have t₃ : 0 ≤ 2 * h ^ 2 * p * (d + η - p) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hpe)
  rw [he]
  linarith only [t₁, t₂, t₃]

/-- A radial score within η of d forces second moment growth whenever the
step exceeds 2ηS/d². The upper bound on the next moment itself gives hd ≤ S. -/
private theorem radial_growth {d S h M M' Q G η : ℝ} (hd : 0 ≤ d) (hh : 0 < h)
    (hS : 0 < S) (hG : 0 ≤ G) (hη : 0 ≤ η) (hM : M ≤ S) (hM' : M' ≤ S)
    (hnoise : 2 * h * d ≤ M') (he : M' = M - 2 * h * Q + h ^ 2 * G + 2 * h * d)
    (hcs : Q ≤ Real.sqrt G * Real.sqrt M) (hQ : Q ≤ d + η) :
    S * M + h * (h * d ^ 2 - 2 * S * η) ≤ S * M' := by
  exact radial_growth_at hh hS hG hd (by linarith) (by linarith) hM hM' hnoise he hcs hQ

theorem bounded_increments {M : ℕ → ℝ} {δ S : ℝ} (hS : 0 < S)
    (hM : ∀ n, M n ≤ S) (hg : ∀ n, S * M n + δ ≤ S * M (n + 1)) : δ ≤ 0 := by
  by_contra! hp
  obtain ⟨n, hn⟩ := exists_nat_gt ((S * S - S * M 0) / δ)
  have h (i : ℕ) : S * M 0 + i * δ ≤ S * M i := by
    induction i with
    | zero => simp
    | succ i ih =>
      push_cast
      linarith only [ih, hg i]
  have ht := (div_lt_iff₀ hp).mp hn
  linarith only [ht, h n, mul_le_mul_of_nonneg_left (hM n) hS.le]

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem moment_of_accuracy {μ π : Measure E} (c : E)
    (hπ : MemLp (fun x ↦ x - c) 2 π) {ε : ℝ} (hε : 0 < ε)
    (hacc : wasserstein2 μ π ≤ ENNReal.ofReal ε) :
    MemLp (fun x ↦ x - c) 2 μ ∧
    (∫ x, ‖x - c‖ ^ 2 ∂μ) ≤ (Real.sqrt (∫ x, ‖x - c‖ ^ 2 ∂π) + ε) ^ 2 := by
  let T := ContinuousLinearMap.id ℝ E
  let r := Real.sqrt (∫ x, ‖x - c‖ ^ 2 ∂π)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hcon := Hilbert.projectedRMS_le_of_secondMoment π T c r hr hπ
    (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).ge
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hacc
  have hm := Hilbert.projectedRMS_ne_top T ContinuousLinearMap.norm_id_le c r hf hcon
  have hw := Hilbert.projectedRMSReal_le_wasserstein2Real_add T
    ContinuousLinearMap.norm_id_le c r hr hf hcon
  rw [Hilbert.projectedRMSReal_eq_sqrt_integral _ _ _ hm] at hw
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hacc
  rw [ENNReal.toReal_ofReal hε.le] at he
  change wasserstein2Real μ π ≤ ε at he
  have hupper := hw.trans ((add_le_add_left he r).trans_eq (add_comm _ _))
  exact ⟨lt_top_iff_ne_top.mpr hm, (Real.sqrt_le_iff.mp hupper).2⟩

private theorem score_of_accuracy (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hLip : LipschitzWith L (gradient U)) (c : E) (hcrit : gradient U c = 0)
    (μ π : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (hμ : MemLp (fun x ↦ x - c) 2 μ) (hπ : MemLp (fun x ↦ x - c) 2 π)
    (S : ℝ) (hS : 0 < S) (hμS : (∫ x, ‖x - c‖ ^ 2 ∂μ) ≤ S)
    (hπS : (∫ x, ‖x - c‖ ^ 2 ∂π) ≤ S)
    {ε : ℝ} (hε : 0 < ε) (hacc : wasserstein2 μ π ≤ ENNReal.ofReal ε) :
    (∫ x, ⟪gradient U x, x - c⟫ ∂μ) ≤ (∫ x, ⟪gradient U x, x - c⟫ ∂π) +
      2 * (L : ℝ) * Real.sqrt S * ε := by
  let K := 2 * (L : ℝ) * Real.sqrt S
  let Q (ρ : Measure E) := ∫ x, ⟪gradient U x, x - c⟫ ∂ρ
  have hK : 0 < K := by unfold K; positivity
  have hW : ENNReal.ofReal ((Q μ - Q π) / K) ≤ wasserstein2 μ π := by
    apply le_iInf
    intro γ
    have hgap := radial_score_integral_gap_transport U L hLip c hcrit μ π hμ hπ S hμS hπS γ
    refine (ENNReal.ofReal_le_ofReal ((div_le_iff₀ hK).2 ?_)).trans ENNReal.ofReal_toReal_le
    rw [mul_comm]
    exact hgap
  have hgap := (div_le_iff₀ hK).1 ((ENNReal.ofReal_le_ofReal_iff hε.le).1 (hW.trans hacc))
  change Q μ ≤ Q π + K * ε
  linarith only [hgap]

/-- A necessary bound on the step for any initial distribution, obtained
without assuming stability of the step or ergodicity of the iteration. -/
theorem convex_ula_persistent_step_le [Nonempty ι] (U : E → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (hcrit : gradient U c = 0) (μ : Measure E) [IsProbabilityMeasure μ]
    {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (N : ℕ)
    (hacc : ∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] μ) (gibbsMeasure U) ≤ ENNReal.ofReal ε) :
    let d := (Module.finrank ℝ E : ℝ)
    let r := Real.sqrt (∫ x, ‖x - c‖ ^ 2 ∂gibbsMeasure U) + ε
    h ≤ 4 * (L : ℝ) * r ^ 3 / d ^ 2 * ε := by
  intro d r
  let π := gibbsMeasure U
  let S := r ^ 2
  let η := 2 * (L : ℝ) * Real.sqrt S * ε
  let ν (i : ℕ) := (ulaLawStep U h)^[N + i] μ
  let M (i : ℕ) := ∫ x, ‖x - c‖ ^ 2 ∂ν i
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hr : 0 < r := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε
  have hS : 0 < S := sq_pos_of_pos hr
  have hη : 0 ≤ η := by unfold η; positivity
  have : IsProbabilityMeasure π :=
    isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hπ : MemLp (fun x : E ↦ x - c) 2 π :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (convex_gibbs_integrable_norm_pow U hU.continuous hconv hZ c 2)
  have hπS : (∫ x, ‖x - c‖ ^ 2 ∂π) ≤ S :=
    (Real.sqrt_le_iff.mp (show Real.sqrt (∫ x, ‖x - c‖ ^ 2 ∂π) ≤ r from
      le_add_of_nonneg_right hε.le)).2
  have hmc (i : ℕ) : MemLp (fun x : E ↦ x - c) 2 (ν i) ∧ M i ≤ S :=
    moment_of_accuracy c hπ hε (hacc _ (Nat.le_add_right N i))
  have hg (i : ℕ) : S * M i + h * (h * d ^ 2 - 2 * S * η) ≤ S * M (i + 1) := by
    have : IsProbabilityMeasure (ν i) := ulaLawStep_iterate_isProbability U L hLip h μ (N + i)
    have hQ := score_of_accuracy U L hL hLip c hcrit (ν i) π (hmc i).1 hπ S hS
      (hmc i).2 hπS hε (hacc _ (Nat.le_add_right N i))
    have hvir : (∫ x, ⟪gradient U x, x - c⟫ ∂π) = d :=
      convex_gibbs_integral_radial_score U L hconv hU hLip hZ c hcrit
    rw [hvir] at hQ
    have hcs := integral_radial_score_le_sqrt_moments U L hLip c hcrit (ν i) (hmc i).1
    have hstep := convex_ula_radial_moment_step U L hLip c hcrit h hh (ν i) (hmc i).1
    have he : ν (i + 1) = ulaLawStep U h (ν i) := by
      unfold ν
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
    rw [← he] at hstep
    exact radial_growth hd.le hh hS (integral_nonneg fun _ ↦ sq_nonneg _) hη
      (hmc i).2 (hmc (i + 1)).2 hstep.1 hstep.2 hcs hQ
  have hle := bounded_increments (M := M) hS (fun i ↦ (hmc i).2) hg
  have hu : h * d ^ 2 - 2 * S * η ≤ 0 :=
    nonpos_of_mul_nonpos_right hle hh
  unfold η S at hu
  rw [Real.sqrt_sq hr.le] at hu
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (by positivity)).2 (by linarith only [hu])

/-- Keep the full endpoint score in the tangent inequality for the gradient energy. -/
theorem convex_ula_persistent_step_score [Nonempty ι] (U : E → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (hcrit : gradient U c = 0) (μ : Measure E) [IsProbabilityMeasure μ]
    {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (N : ℕ)
    (hacc : ∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] μ) (gibbsMeasure U) ≤ ENNReal.ofReal ε) :
    let d := (Module.finrank ℝ E : ℝ)
    let r := Real.sqrt (∫ x, ‖x - c‖ ^ 2 ∂gibbsMeasure U) + ε
    2 * (L : ℝ) * r * ε ≤ d →
    h * (d + 2 * (L : ℝ) * r * ε) ^ 2 ≤ 4 * (L : ℝ) * r ^ 3 * ε := by
  intro d r hηd
  let π := gibbsMeasure U
  let S := r ^ 2
  let η := 2 * (L : ℝ) * Real.sqrt S * ε
  let ν (i : ℕ) := (ulaLawStep U h)^[N + i] μ
  let M (i : ℕ) := ∫ x, ‖x - c‖ ^ 2 ∂ν i
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hr : 0 < r := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε
  have hS : 0 < S := sq_pos_of_pos hr
  have hη : 0 ≤ η := by unfold η; positivity
  have : IsProbabilityMeasure π :=
    isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hπ : MemLp (fun x : E ↦ x - c) 2 π :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (convex_gibbs_integrable_norm_pow U hU.continuous hconv hZ c 2)
  have hπS : (∫ x, ‖x - c‖ ^ 2 ∂π) ≤ S :=
    (Real.sqrt_le_iff.mp (show Real.sqrt (∫ x, ‖x - c‖ ^ 2 ∂π) ≤ r from
      le_add_of_nonneg_right hε.le)).2
  have hmc (i : ℕ) : MemLp (fun x : E ↦ x - c) 2 (ν i) ∧ M i ≤ S :=
    moment_of_accuracy c hπ hε (hacc _ (Nat.le_add_right N i))
  have hg (i : ℕ) : S * M i + h * (h * (d + η) ^ 2 - 2 * S * η) ≤ S * M (i + 1) := by
    have : IsProbabilityMeasure (ν i) := ulaLawStep_iterate_isProbability U L hLip h μ (N + i)
    have hQ := score_of_accuracy U L hL hLip c hcrit (ν i) π (hmc i).1 hπ S hS
      (hmc i).2 hπS hε (hacc _ (Nat.le_add_right N i))
    have hvir : (∫ x, ⟪gradient U x, x - c⟫ ∂π) = d :=
      convex_gibbs_integral_radial_score U L hconv hU hLip hZ c hcrit
    rw [hvir] at hQ
    have hcs := integral_radial_score_le_sqrt_moments U L hLip c hcrit (ν i) (hmc i).1
    have hstep := convex_ula_radial_moment_step U L hLip c hcrit h hh (ν i) (hmc i).1
    have he : ν (i + 1) = ulaLawStep U h (ν i) := by
      unfold ν
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
    rw [← he] at hstep
    have hη' : η ≤ d := by unfold η S; rw [Real.sqrt_sq hr.le]; exact hηd
    exact radial_growth_at hh hS (integral_nonneg fun _ ↦ sq_nonneg _) (add_nonneg hd.le hη)
      (by linarith only [hη']) le_rfl
      (hmc i).2 (hmc (i + 1)).2 hstep.1 hstep.2 hcs hQ
  have hle := bounded_increments (M := M) hS (fun i ↦ (hmc i).2) hg
  have hu : h * (d + η) ^ 2 - 2 * S * η ≤ 0 :=
    nonpos_of_mul_nonpos_right hle hh
  unfold η S at hu
  rw [Real.sqrt_sq hr.le] at hu
  linarith only [hu]

/-- For every fixed target satisfying A1 and every cold start, persistent
absolute W₂ error at most ε forces h ≤ C ε uniformly for 0 < ε ≤ 1. -/
theorem convex_gibbs_ula_cold_step_limit [Nonempty ι] (U : E → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (x : E) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ h : ℝ, 0 < h → ∀ N : ℕ,
      (∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        ENNReal.ofReal ε) → h ≤ C * ε := by
  obtain ⟨c, hmin⟩ := convex_gibbs_exists_minimizer U hU.continuous hconv hZ
  have hm : IsMinOn U univ c := fun z _ ↦ hmin z
  have hcrit : gradient U c = 0 := by
    rw [gradient, hm.isLocalMin Filter.univ_mem |>.fderiv_eq_zero, map_zero]
  have hd : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨4 * (L : ℝ) * (Real.sqrt (∫ z, ‖z - c‖ ^ 2 ∂gibbsMeasure U) + 1) ^ 3 /
    (Module.finrank ℝ E : ℝ) ^ 2, by positivity, ?_⟩
  intro ε hε hε₁ h hh N hacc
  refine (convex_ula_persistent_step_le U L hL hconv hU hLip hZ c hcrit
    (Measure.dirac x) hh hε N hacc).trans ?_
  gcongr

end ULA.Convex
