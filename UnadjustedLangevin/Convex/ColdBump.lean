import UnadjustedLangevin.Convex.Coercivity
import UnadjustedLangevin.Generator
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option linter.style.header false
/-! # Radial caps and normalized tests for the cold-start lower bound -/

noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ULA.Convex
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι


/-- The exact integral of a radial cap. Powers one and two supply the normalized
test and the short-time cutoff, respectively. -/
theorem cold_cap_integral [Nonempty ι] (x : E) (r : ℝ) (hr : 0 < r) (k : ℕ) :
    (∫ z : E, max (r ^ k - ‖z - x‖ ^ k) 0) =
      volume.real (ball (0 : E) 1) * k / (Fintype.card ι + (k : ℝ)) *
        r ^ (Fintype.card ι + k) := by
  let f (s : ℝ) := max (r ^ k - s ^ k) 0
  rw [integral_sub_right_eq_self (fun z : E ↦ f ‖z‖) x,
    integral_fun_norm_addHaar volume f, finrank_euclideanSpace, smul_eq_mul, nsmul_eq_mul]
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
  rw [hn, Nat.succ_sub_one]
  simp only [smul_eq_mul]
  have he : (∫ s in Ioi (0:ℝ), s ^ n * f s) =
      ∫ s in (0:ℝ)..r, s ^ n * r ^ k - s ^ (n+k) := by
    rw [intervalIntegral.integral_of_le hr.le,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (show Ioc (0:ℝ) r ⊆ Ioi 0 from Ioc_subset_Ioi_self)]
    · refine setIntegral_congr_fun measurableSet_Ioc ?_
      intro s hs
      have hp : s ^ k ≤ r ^ k := pow_le_pow_left₀ hs.1.le hs.2 _
      dsimp only [f]
      rw [max_eq_left (sub_nonneg.mpr hp), mul_sub, pow_add]
    · intro s hs
      have hh : r ≤ s := le_of_not_ge fun h ↦ hs.2 ⟨hs.1,h⟩
      unfold f
      rw [max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ hr.le hh k)), mul_zero]
  rw [he, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_mul_const,
    integral_pow, integral_pow, zero_pow (Nat.succ_ne_zero _), zero_pow (Nat.succ_ne_zero _),
    show n + k + 1 = n.succ + k by omega, pow_add r n.succ k]
  push_cast
  field_simp
  ring

theorem cold_cap_integrable (x : E) (r : ℝ) (hr : 0 < r) (k : ℕ)
    (f : E → ℝ) (hf : Continuous f) :
    Integrable (fun z ↦ f z * max (r ^ k - ‖z - x‖ ^ k) 0) volume := by
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r)
  intro z hz
  rw [mem_closedBall,dist_eq_norm]
  apply le_of_not_ge
  intro h
  exact hz (by dsimp; rw [max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ hr.le h _)), mul_zero])

private lemma gibbs_ball_lower (U : E → ℝ) (hU : Differentiable ℝ U)
    (hZ : gibbsPartition U ≠ ⊤) (x : E) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      c * r ^ Fintype.card ι ≤ (gibbsMeasure U).real (closedBall x r) := by
  have := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  obtain ⟨y, _, hmax⟩ := (isCompact_closedBall x 1).exists_isMaxOn
    (nonempty_closedBall.mpr (by norm_num)) hU.continuous.continuousOn
  have hvol : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  have hZp : 0 < (gibbsPartition U).toReal :=
    ENNReal.toReal_pos (gibbsPartition_pos U hU).ne' hZ
  refine ⟨(gibbsPartition U).toReal⁻¹ * Real.exp (-U y) * volume.real (ball (0 : E) 1),
    by positivity, ?_⟩
  intro r hr hr1
  have hb : (gibbsPartition U)⁻¹ *
      (ENNReal.ofReal (Real.exp (-U y)) * volume (closedBall x r)) ≤
        gibbsMeasure U (closedBall x r) := by
    rw [gibbsMeasure, Measure.smul_apply, withDensity_apply _ measurableSet_closedBall,
      ← setLIntegral_const]
    apply mul_le_mul_right
    apply setLIntegral_mono' measurableSet_closedBall
    intro z hz
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (neg_le_neg (hmax (closedBall_subset_closedBall hr1 hz))))
  have hb' := ENNReal.toReal_mono (measure_ne_top _ _) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), ← measureReal_def,
    Measure.addHaar_real_closedBall _ _ hr.le, finrank_euclideanSpace] at hb'
  exact le_trans (le_of_eq (by ring)) hb'

private def coldTent (x : E) (r : ℝ) (z : E) := max (r - ‖z - x‖) 0

private lemma coldTent_lip (x : E) (r : ℝ) : LipschitzWith 1 (coldTent x r) := by
  apply LipschitzWith.max_const
  apply LipschitzWith.mk_one
  intro z w
  rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm, dist_eq_norm]
  exact (abs_norm_sub_norm_le _ _).trans_eq (congrArg norm (sub_sub_sub_cancel_right z w x))

private lemma coldTent_lower (U : E → ℝ) (hU : Differentiable ℝ U)
    (hZ : gibbsPartition U ≠ ⊤) (x : E) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      c * r ^ (Fintype.card ι + 1) ≤ ∫ z, coldTent x r z ∂gibbsMeasure U := by
  have := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  obtain ⟨c, hc, hb⟩ := gibbs_ball_lower U hU hZ x
  refine ⟨c / 2 ^ (Fintype.card ι + 1), by positivity, ?_⟩
  intro r hr hr1
  have hi : Integrable (coldTent x r) (gibbsMeasure U) := by
    apply (integrable_const r).mono' (coldTent_lip x r).continuous.aestronglyMeasurable
    apply ae_of_all
    intro z
    unfold coldTent
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (norm_nonneg _)) hr.le
  calc
    _ = c * (r / 2) ^ Fintype.card ι * (r / 2) := by rw [div_pow, pow_succ, pow_succ]; ring
    _ ≤ (gibbsMeasure U).real (closedBall x (r / 2)) * (r / 2) :=
      mul_le_mul_of_nonneg_right (hb _ (by positivity) (by linarith)) (by positivity)
    _ ≤ _ := by
      rw [← smul_eq_mul, ← integral_indicator_const (r / 2) measurableSet_closedBall]
      apply integral_mono ((integrable_const _).indicator measurableSet_closedBall) hi
      intro z
      unfold coldTent
      by_cases hz : z ∈ closedBall x (r / 2)
      · rw [indicator_of_mem hz]
        rw [mem_closedBall, dist_eq_norm] at hz
        exact le_max_of_le_left (by linarith)
      · rw [indicator_of_notMem hz]
        exact le_max_right _ _


private theorem cold_bump_of_normalizer (U : E → ℝ) (x : E)
    (c : ℝ) (hc : 0 < c)
    (hb : ∀ r : ℝ, 0 < r → r ≤ 1 →
      c * r ^ (Fintype.card ι + 1) ≤ ∫ z, coldTent x r z ∂gibbsMeasure U) :
    let C := max 1 c⁻¹; 1 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ f : E → ℝ,
      (∀ z, 0 ≤ f z) ∧ (∀ z, f z ≤ C / r ^ Fintype.card ι) ∧
      (∀ z, r < ‖z - x‖ → f z = 0) ∧ (∫ z, f z ∂gibbsMeasure U) = 1 ∧
      LipschitzWith (C / r ^ (Fintype.card ι + 1)).toNNReal f := by
  intro C
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨le_max_left _ _, ?_⟩
  intro r hr hr1
  let I := ∫ z, coldTent x r z ∂gibbsMeasure U
  have hI : 0 < I := lt_of_lt_of_le (by positivity) (hb r hr hr1)
  have hIc : I⁻¹ ≤ C / r ^ (Fintype.card ι + 1) := by
    calc
      _ ≤ (c * r ^ (Fintype.card ι + 1))⁻¹ := by
        rw [← one_div, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) (hb r hr hr1)
      _ = c⁻¹ / r ^ (Fintype.card ι + 1) := by rw [mul_inv, div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  refine ⟨fun z ↦ I⁻¹ * coldTent x r z, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z ↦ mul_nonneg (inv_nonneg.mpr hI.le) (le_max_right _ _)
  · intro z
    calc
      _ ≤ C / r ^ (Fintype.card ι + 1) * r :=
        mul_le_mul hIc (max_le (sub_le_self _ (norm_nonneg _)) hr.le)
          (le_max_right _ _) (by positivity)
      _ = C / r ^ Fintype.card ι := by rw [pow_succ]; field_simp
  · intro z hz
    change I⁻¹ * coldTent x r z = 0
    rw [coldTent, max_eq_right (sub_nonpos.mpr hz.le), mul_zero]
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hI.ne'
  · apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hI),
      Real.coe_toNNReal _ (by positivity), ← Real.dist_eq]
    exact mul_le_mul hIc ((coldTent_lip x r).dist_le_mul _ _ |>.trans_eq (by simp))
      dist_nonneg (by positivity)

/-- Nonnegative, normalized Lipschitz tests supported in small balls centered
at x. The constant is independent of the radius. -/
theorem convex_ula_cold_bump (U : E → ℝ) (hU : Differentiable ℝ U)
    (hZ : gibbsPartition U ≠ ⊤) (x : E) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ f : E → ℝ,
      (∀ z, 0 ≤ f z) ∧ (∀ z, f z ≤ C / r ^ Fintype.card ι) ∧
      (∀ z, r < ‖z - x‖ → f z = 0) ∧ (∫ z, f z ∂gibbsMeasure U) = 1 ∧
      LipschitzWith (C / r ^ (Fintype.card ι + 1)).toNNReal f := by
  obtain ⟨c, hc, hb⟩ := coldTent_lower U hU hZ x
  exact ⟨_, cold_bump_of_normalizer U x c hc hb⟩

/-- The density minimum on the unit ball times its volume, divided by d+1. -/
def coldBumpMass (U : E → ℝ) (x : E) : ℝ :=
  (gibbsPartition U).toReal⁻¹ * Real.exp (-sSup (U '' closedBall x 1)) *
    volume.real (ball (0 : E) 1) / ((Fintype.card ι : ℝ) + 1)

/-- Uniform bound for tests normalized by their Gibbs integral. -/
def coldBumpConstant (U : E → ℝ) (x : E) : ℝ := max 1 (coldBumpMass U x)⁻¹

/-- The tent integral saves a factor of 2^(d+1)/(d+1) relative to the
half-ball estimate. All constants use the prescribed point. -/
theorem convex_ula_cold_bump_explicit [Nonempty ι] (U : E → ℝ) (hU : Differentiable ℝ U)
    (hZ : gibbsPartition U ≠ ⊤) (x : E) :
    let C := coldBumpConstant U x
    1 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ f : E → ℝ,
      (∀ z, 0 ≤ f z) ∧ (∀ z, f z ≤ C / r ^ Fintype.card ι) ∧
      (∀ z, r < ‖z - x‖ → f z = 0) ∧ (∫ z, f z ∂gibbsMeasure U) = 1 ∧
      LipschitzWith (C / r ^ (Fintype.card ι + 1)).toNNReal f := by
  have hvol : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  have hZp : 0 < (gibbsPartition U).toReal :=
    ENNReal.toReal_pos (gibbsPartition_pos U hU).ne' hZ
  have hc : 0 < coldBumpMass U x := by unfold coldBumpMass; positivity
  apply cold_bump_of_normalizer U x (coldBumpMass U x) hc
  intro r hr hr'
  let b := Real.exp (-sSup (U '' closedBall x 1))
  have hi (f : E → ℝ) (hf : Continuous f) :
      Integrable (fun z ↦ f z * coldTent x r z) volume := by
    simpa only [coldTent, pow_one] using cold_cap_integrable x r hr 1 f hf
  have hbound : (∫ z, b * coldTent x r z) ≤ ∫ z, Real.exp (-U z) * coldTent x r z := by
    apply integral_mono (hi _ continuous_const) (hi _ (Real.continuous_exp.comp hU.continuous.neg))
    intro z
    by_cases hz : ‖z - x‖ ≤ r
    · apply mul_le_mul_of_nonneg_right _ (le_max_right _ _)
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      refine le_csSup ((isCompact_closedBall x 1).bddAbove_image hU.continuous.continuousOn)
        ⟨z, ?_, rfl⟩
      rw [mem_closedBall,dist_eq_norm]
      exact hz.trans hr'
    · have he : coldTent x r z = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_ge hz))
      simp only [he, mul_zero, le_rfl]
  have hint : (∫ z, coldTent x r z) = volume.real (ball (0 : E) 1) /
      ((Fintype.card ι : ℝ) + 1) * r ^ (Fintype.card ι + 1) := by
    simpa only [coldTent, pow_one, Nat.cast_one, mul_one] using cold_cap_integral x r hr 1
  rw [integral_gibbs_eq_weighted U hU, ENNReal.toReal_inv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hZp.le))
  rw [integral_const_mul, hint]
  unfold coldBumpMass b
  exact le_of_eq (by ring)

end ULA.Convex
