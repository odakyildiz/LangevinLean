import UnadjustedLangevin.Convex.ScoreBiasTransport
import UnadjustedLangevin.Convex.ColdA1

set_option linter.style.header false

/-! # Nonasymptotic bias and step constraints from Gibbs second moments

The modified virial is monotone in the test step. For a persistent run with
any step h, the test is valid at all t ≤ min(h,1/L). This avoids assuming an
invariant law or any prior stability restriction for the chosen step.
-/

noncomputable section
open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Increment of the second moment around an arbitrary center. -/
lemma scoreVirial_increment (U : E → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
    (c : E) {h : ℝ} (hh : 0 < h) (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp (fun x ↦ x - c) 2 μ) :
    (∫ x, ‖x - c‖ ^ 2 ∂ulaLawStep U h μ) = (∫ x, ‖x - c‖ ^ 2 ∂μ) +
      2 * h * ((Module.finrank ℝ E : ℝ) - scoreVirial U c h μ) := by
  let Y (x : E) := (x - c) - h • gradient U x
  have hg := score_gradient_mem U L hLip c μ hμ
  have hY : MemLp Y 2 μ := hμ.sub (hg.const_smul h)
  have hQ := hμ.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hG := hg.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hR := (score_pairing_integrable U L hLip c μ hμ).const_mul (2 * h)
  have hs (x : E) : ‖Y x‖ ^ 2 =
      ‖x - c‖ ^ 2 - 2 * h * ⟪gradient U x, x - c⟫ + h ^ 2 * ‖gradient U x‖ ^ 2 := by
    unfold Y
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (gradient U x) (x - c),
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hm : Measurable (fun p : E × E ↦ malaProposal U h p.1 p.2) :=
    malaProposal_measurable U h L hLip
  calc
    _ = ∫ p : E × E, ‖malaProposal U h p.1 p.2 - c‖ ^ 2 ∂μ.prod (stdGaussian E) :=
      integral_map hm.aemeasurable (by fun_prop : AEStronglyMeasurable
        (fun x : E ↦ ‖x - c‖ ^ 2) _)
    _ = ∫ p : E × E, ‖(1 : ℝ) • Y p.1 + Real.sqrt (2 * h) • p.2‖ ^ 2
        ∂μ.prod (stdGaussian E) := by
      apply integral_congr_ae
      filter_upwards with p
      rw [one_smul]
      unfold Y malaProposal
      abel_nf
    _ = _ := by
      rw [ULA.LSI.integral_norm_sq_affine_stdGaussian μ Y hY, one_pow, one_mul,
        Real.sq_sqrt (by positivity)]
      simp_rw [hs]
      have hQR : Integrable (fun x ↦ ‖x - c‖ ^ 2 - 2 * h * ⟪gradient U x, x - c⟫) μ :=
        hQ.sub hR
      rw [integral_add hQR (hG.const_mul _), integral_sub hQ hR,
        integral_const_mul, integral_const_mul, scoreVirial]
      ring

/-- Every persistent accuracy claim must pass the modified virial test at
each t up to both the algorithmic step h and the reciprocal smoothness. -/
theorem convex_ula_score_test (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (μ : Measure E) [IsProbabilityMeasure μ] {h ε : ℝ}
    (hh : 0 < h) (hε : 0 < ε) (N : ℕ)
    (hacc : ∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] μ)
      (gibbsMeasure U) ≤ ENNReal.ofReal ε)
    {t : ℝ} (ht : 0 ≤ t) (hth : t ≤ h) (htL : t * (L : ℝ) ≤ 1) :
    t * scoreEnergy U / 2 ≤
      scoreTest (Module.finrank ℝ E) (scoreMoment U c) (scoreEnergy U) L t ε := by
  let π := gibbsMeasure U
  let S := (Real.sqrt (scoreMoment U c) + ε) ^ 2
  let P := scoreTest (Module.finrank ℝ E) (scoreMoment U c) (scoreEnergy U) L t ε
  let ν (i : ℕ) := (ulaLawStep U h)^[N + i] μ
  let M (i : ℕ) := ∫ x, ‖x - c‖ ^ 2 ∂ν i
  have hπ : MemLp (fun x : E ↦ x - c) 2 π :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (convex_gibbs_integrable_norm_pow U hU.continuous hconv hZ c 2)
  have hmc (i : ℕ) : MemLp (fun x : E ↦ x - c) 2 (ν i) ∧ M i ≤ S :=
    moment_of_accuracy c hπ hε (hacc _ (Nat.le_add_right N i))
  have hS : 0 < S := by unfold S; positivity
  have hg (i : ℕ) : S * M i + S * (2 * h * (t * scoreEnergy U / 2 - P)) ≤
      S * M (i + 1) := by
    have : IsProbabilityMeasure (ν i) := ulaLawStep_iterate_isProbability U L hLip h μ (N + i)
    have hc := scoreVirial_transport U L hL hconv hU hLip hZ c (ν i) (hmc i).1 ht htL
      hε.le (hacc _ (Nat.le_add_right N i))
    have hmono : scoreVirial U c h (ν i) ≤ scoreVirial U c t (ν i) := by
      unfold scoreVirial
      exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hth (by norm_num)) (integral_nonneg fun _ ↦ sq_nonneg _))
    have htest : t * scoreEnergy U / 2 - P ≤
        (Module.finrank ℝ E : ℝ) - scoreVirial U c h (ν i) := by
      unfold P
      linarith only [hc, hmono]
    have hn : ν (i + 1) = ulaLawStep U h (ν i) := by
      unfold ν
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
    unfold M
    rw [hn, scoreVirial_increment U L hLip c hh _ (hmc i).1, mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htest (by positivity)) hS.le)
  have hu := bounded_increments hS (fun i ↦ (hmc i).2) hg
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right
    (nonpos_of_mul_nonpos_right hu hS) (by positivity : 0 < 2 * h))

/-- A linear bias coefficient using only the Gibbs energy, the second
moment around c and the global gradient Lipschitz bound. -/
def scoreBiasSlope (U : E → ℝ) (L : ℝ≥0) (c : E) : ℝ :=
  scoreEnergy U /
    (2 * scoreLinearPart (Module.finrank ℝ E) (scoreMoment U c) (scoreEnergy U) L 0)

variable [Nonempty ι]

lemma scoreBiasSlope_pos (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (c : E) :
    0 < scoreBiasSlope U L c := by
  have hi := scoreEnergy_pos U L hconv hU hLip hZ
  have hs : 0 ≤ scoreMoment U c := integral_nonneg fun _ ↦ sq_nonneg _
  unfold scoreBiasSlope scoreLinearPart
  simp only [zero_mul, zero_div, sub_zero, one_pow, one_mul]
  positivity

/-- A necessary step bound for a persistent run. No initialization or
stability restriction is imposed on h. -/
theorem convex_ula_score_step (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (μ : Measure E) [IsProbabilityMeasure μ] {h ε : ℝ}
    (hh : 0 < h) (hε : 0 < ε) (N : ℕ)
    (hacc : ∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] μ)
      (gibbsMeasure U) ≤ ENNReal.ofReal ε) :
    let t := min h (1 / (L : ℝ))
    t * scoreBiasSlope U L c ≤ ε ∧
      scoreBiasRoot (Module.finrank ℝ E) (scoreMoment U c) (scoreEnergy U) L t ≤ ε := by
  intro t
  have ht : 0 ≤ t := le_min hh.le (by positivity)
  have htL : t * (L : ℝ) ≤ 1 := (le_div_iff₀ hL).mp (min_le_right _ _)
  have hi := scoreEnergy_pos U L hconv hU hLip hZ
  have hs : 0 ≤ scoreMoment U c := integral_nonneg fun _ ↦ sq_nonneg _
  have hu := convex_ula_score_test U L hL hconv hU hLip hZ c μ hh hε N hacc ht
    (min_le_left _ _) htL
  refine ⟨?_, scoreTest_root hL htL hε.le hu⟩
  have hIL := integral_norm_sq_gradient_gibbs_le U L hU hLip hZ
  have hl := scoreTest_linear (by positivity) hs hi hL hIL ht htL hε.le hu
  have hA : 0 < scoreLinearPart (Module.finrank ℝ E) (scoreMoment U c)
      (scoreEnergy U) L 0 := by
    unfold scoreLinearPart
    simp only [zero_mul, zero_div, sub_zero, one_pow, one_mul]
    positivity
  unfold scoreBiasSlope
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm ε]
  exact hl

/-- A lower bound on stationary bias for every positive step admitting
an invariant probability, even when no moment hypothesis is given. -/
theorem convex_ula_score_bias (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) {h : ℝ} (hh : 0 < h) (ν : Measure E) [IsProbabilityMeasure ν]
    (hinv : ulaLawStep U h ν = ν) :
    let t := min h (1 / (L : ℝ))
    ENNReal.ofReal (max (t * scoreBiasSlope U L c)
      (scoreBiasRoot (Module.finrank ℝ E) (scoreMoment U c) (scoreEnergy U) L t)) ≤
        wasserstein2 ν (gibbsMeasure U) := by
  intro t
  let a := max (t * scoreBiasSlope U L c)
    (scoreBiasRoot (Module.finrank ℝ E) (scoreMoment U c) (scoreEnergy U) L t)
  by_contra! he
  have hf : wasserstein2 ν (gibbsMeasure U) ≠ ⊤ := ne_top_of_lt he
  have ha : (wasserstein2 ν (gibbsMeasure U)).toReal < a := by
    by_contra! hle
    exact he.not_ge ((ENNReal.ofReal_le_ofReal hle).trans (ENNReal.ofReal_toReal hf).le)
  obtain ⟨ε, hε₁, hε₂⟩ := exists_between ha
  have hε := ENNReal.toReal_nonneg.trans_lt hε₁
  have hacc (n : ℕ) (_ : n ≥ 0) : wasserstein2 ((ulaLawStep U h)^[n] ν)
      (gibbsMeasure U) ≤ ENNReal.ofReal ε := by
    rw [Function.iterate_fixed hinv]
    exact (ENNReal.ofReal_toReal hf).ge.trans (ENNReal.ofReal_le_ofReal hε₁.le)
  have hb := convex_ula_score_step U L hL hconv hU hLip hZ c ν hh hε 0 hacc
  exact hε₂.not_ge (max_le hb.1 hb.2)

variable {d : ℕ} [NeZero d]

/-- Stationary and persistent lower bounds with the same explicit positive
coefficient. A1 supplies L, and the center can be chosen afterwards. -/
theorem A1.ula_score_bounds {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : A1 U) :
    ∃ L : ℝ≥0, 0 < (L : ℝ) ∧ LipschitzWith L (gradient U) ∧
      ∀ c : EuclideanSpace ℝ (Fin d),
        let b := scoreBiasSlope U L c
        0 < b ∧ (∀ h : ℝ, 0 < h → ∀ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
          ulaLawStep U h ν = ν →
          ENNReal.ofReal (min h (1 / (L : ℝ)) * b) ≤ wasserstein2 ν (gibbsMeasure U)) ∧
        ∀ (x : EuclideanSpace ℝ (Fin d)) (h ε : ℝ), 0 < h → 0 < ε → ε < b / (L : ℝ) →
          ∀ N : ℕ, (∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x))
            (gibbsMeasure U) ≤ ENNReal.ofReal ε) → h ≤ ε / b := by
  obtain ⟨hc, hu, ⟨L, hL, hl⟩, hz⟩ := hU
  refine ⟨L, hL, hl, ?_⟩
  intro c b
  have hb : 0 < b := scoreBiasSlope_pos U L hc hu hl hz c
  refine ⟨hb, ?_, ?_⟩
  · intro h hh ν hinv
    exact (ENNReal.ofReal_le_ofReal (le_max_left _ _)).trans
      (convex_ula_score_bias U L hL hc hu hl hz c hh ν hinv)
  · intro x h ε hh he he' n hacc
    have hw : min h (1 / (L : ℝ)) * b ≤ ε :=
      (convex_ula_score_step U L hL hc hu hl hz c (Measure.dirac x) hh he n hacc).1
    apply (le_div_iff₀ hb).mpr
    rw [min_mul_of_nonneg _ _ hb.le, min_le_iff, one_div, inv_mul_eq_div] at hw
    exact hw.resolve_right he'.not_ge

end ULA.Convex
