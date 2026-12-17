import UnadjustedLangevin.Convex.PairDrift
import UnadjustedLangevin.Convex.PairDissipation
import UnadjustedLangevin.Convex.ShiftMean

set_option linter.style.header false

/-! # Contraction on a sublevel via mean projections

Test the shift estimate with the projection along the initial separation.
The radial drift controls its second moment. Cocoercivity then turns the
decrease of the mean into contraction of the synchronous second moment. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem pair_projection_le {t D b e : ℝ} (ht : 0 < t) (hd : 0 ≤ D)
    (h : e ^ 2 ≤ 4 * D / t * b) (hb : b ≤ D * (t / 16)) : e ≤ D / 2 := by
  have hs : e ^ 2 ≤ (D / 2) ^ 2 := calc
    _ ≤ 4 * D / t * (D * (t / 16)) := h.trans (by gcongr)
    _ = _ := by field_simp; ring
  nlinarith only [hs, hd]

theorem ula_pair_local (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (c : E)
    (P : ℝ) (hP : 10000 ≤ P) (hLP : (L : ℝ) ≤ P)
    {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (n : ℕ) (ht : P ^ 24 ≤ (n : ℝ) * h) (ht' : (n : ℝ) * h ≤ 4 * P ^ 24)
    (hD : ∀ x, let μ := (ulaLawStep U h)^[n] (Measure.dirac x)
      Integrable (pairRadial P c) μ ∧
        (∫ z, pairRadial P c z ∂μ) ≤ pairRadial P c x / 2 + P ^ 16)
    (x y : E) (hxy : (pairRadial P c x + pairRadial P c y) / 2 ≤ P ^ 17) :
    (∫ w, ‖synchronousPosition U h x w n - synchronousPosition U h y w n‖ ^ 2
      ∂synchronousGaussian) ≤ (1 - (P ^ 26)⁻¹) * ‖x - y‖ ^ 2 := by
  let V := pairRadial P c
  let μ (z : E) := (ulaLawStep U h)^[n] (Measure.dirac z)
  let X (z : E) (w : ℕ → E) := synchronousPosition U h z w n
  let f := fun z : E ↦ ⟪x - y, z - c⟫
  have hp : 0 < P := by linarith
  have hp' : 1 ≤ P := by linarith
  have ht₀ : 0 < (n : ℝ) * h := lt_of_lt_of_le (by positivity) ht
  have hn : 0 < n := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at ht₀
  have hpow : 32 * P ^ 21 ≤ (n : ℝ) * h := by
    apply le_trans _ ht
    calc
      _ ≤ P * P ^ 21 := by gcongr; linarith
      _ = P ^ 22 := by ring
      _ ≤ P ^ 24 := pow_le_pow_right₀ hp' (by decide)
  have hb : 4 * ((n : ℝ) * h * (L : ℝ)) * (P ^ 26)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    calc
      _ ≤ 4 * (4 * P ^ 24 * P) := by gcongr
      _ = 16 * P ^ 25 := by ring
      _ ≤ P ^ 26 := by rw [pow_succ' P 25]; gcongr; linarith
  apply ula_pair_compact_loss U L hconv hU hLip hh hstep n x y _ (by positivity) hb
  have hd : ‖x - y‖ ^ 2 ≤ (n : ℝ) * h := by
    have htri : ‖x - y‖ ≤ ‖x - c‖ + ‖y - c‖ := by simpa using norm_sub_le (x-c) (y-c)
    have hs : ‖x - y‖ ^ 2 ≤ 2 * (‖x - c‖ ^ 2 + ‖y - c‖ ^ 2) := by
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖x-c‖ - ‖y-c‖)]
    nlinarith only [hs, pairRadial_sq hP c x, pairRadial_sq hP c y, hpow,
      mul_le_mul_of_nonneg_left hxy (show 0 ≤ P ^ 4 by positivity),
      show 0 ≤ P ^ 21 by positivity]
  have hv : (∫ z, V z ∂μ y) ≤ 2 * P ^ 17 := by
    unfold V μ
    linarith only [(hD y).2, hxy, pairRadial_one hp c x,
      pow_le_pow_right₀ hp' (by decide : 16 ≤ 17)]
  have hf : Measurable f := by unfold f; fun_prop
  have hf₂ (z : E) := pairRadial_projection (μ z) P hP c (x-y) (hD z).1
  have hshift := convex_ula_shift_mean U L hU hconv hLip hh hstep n hn x y hd f hf
    (hf₂ x).1 (hf₂ y).1
  have hproj : (∫ z, f z ∂μ x) - (∫ z, f z ∂μ y) ≤ ‖x - y‖ ^ 2 / 2 := by
    apply pair_projection_le ht₀ (sq_nonneg _) hshift
    refine (hf₂ y).2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    nlinarith only [hpow, mul_le_mul_of_nonneg_left hv (show 0 ≤ P ^ 4 by positivity)]
  have hm (z : E) : Measurable (X z) :=
    (synchronousPosition_measurable U L hLip h n).comp (measurable_const.prodMk measurable_id)
  have hmap (z : E) : μ z = synchronousGaussian.map (X z) :=
    (synchronousPosition_map_dirac U L hLip h n z).symm
  have hi (z : E) : Integrable (fun w ↦ f (X z w)) synchronousGaussian := by
    have : IsProbabilityMeasure (μ z) :=
      ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac z) n
    have hi : Integrable f (μ z) := (hf₂ z).1.integrable (by norm_num)
    rw [hmap] at hi
    exact hi.comp_measurable (hm z)
  rw [hmap x, hmap y, integral_map (hm x).aemeasurable hf.aestronglyMeasurable,
    integral_map (hm y).aemeasurable hf.aestronglyMeasurable,
    ← integral_sub (hi x) (hi y)] at hproj
  refine le_trans (le_of_eq ?_) hproj
  apply integral_congr_ae
  exact Eventually.of_forall fun w ↦ by simp only [f, X, inner_sub_right,
    sub_sub_sub_cancel_right]

end ULA.Convex
