import UnadjustedLangevin.Convex.ColdUnbounded
import UnadjustedLangevin.Convex.Synchronous
import UnadjustedLangevin.Projection

set_option linter.style.header false

/-! # Coupling ULA to its spherical Gaussian reference at every iterate

Both chains start at the same point and use the same Gaussian innovations.
The drift residual is measured at the original chain. -/

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace ULA.Convex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private lemma cold_comparison_rms (U : E → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (c x : E) {h M : ℝ} (hM₀ : 0 ≤ M)
    (n : ℕ) (hM : (∫ z, ‖z - c‖ ^ 2 ∂((ulaLawStep U h)^[n] (Measure.dirac x))) ≤ M ^ 2) :
    eLpNorm (fun w ↦ synchronousPosition U h x w n - c) 2 synchronousGaussian ≤
      ENNReal.ofReal M := by
  have hp (k : ℕ) := ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac x) k
  have hi (k : ℕ) : MemLp (fun z ↦ z) 2 ((ulaLawStep U h)^[k] (Measure.dirac x)) := by
    induction k with
    | zero =>
      apply MemLp.of_bound measurable_id.aestronglyMeasurable ‖x‖
      simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ulaLawStep_memLp_two U L hLip h _ ih
  have hm : Measurable (fun w ↦ synchronousPosition U h x w n) :=
    (synchronousPosition_measurable U L hLip h n).comp (measurable_const.prodMk measurable_id)
  have ht := Hilbert.projectedRMS_le_of_secondMoment _ (ContinuousLinearMap.id ℝ E) c M hM₀
    ((hi n).sub (memLp_const c)) hM
  rw [← synchronousPosition_map_dirac U L hLip, Hilbert.projectedRMS,
    eLpNorm_map_measure (by fun_prop) hm.aemeasurable] at ht
  exact ht

/-- Only a uniform root mean square bound on the gradient residual along
the actual orbit is needed. This can be small with exactly linear tails. -/
theorem cold_comparison_rms_gradient (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    {L₀ : ℝ≥0} (hLip : LipschitzWith L₀ (gradient U)) (c x : E) {h B : ℝ} (hh : 0 < h)
    (hstep : h * (L : ℝ) ≤ 1) (hB : 0 ≤ B)
    (hres : ∀ i : ℕ, eLpNorm (fun z ↦ (L : ℝ) • (z - c) - gradient U z) 2
      ((ulaLawStep U h)^[i] (Measure.dirac x)) ≤ ENNReal.ofReal B) (n : ℕ) :
    wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x))
      ((ulaLawStep (displacedFlatPotential (L : ℝ) c) h)^[n] (Measure.dirac x)) ≤
      ENNReal.ofReal ((1 - (1 - h * (L : ℝ)) ^ n) * (B / (L : ℝ))) := by
  let V := displacedFlatPotential (L : ℝ) c
  obtain ⟨_, _, hLipV, _, _, hg⟩ := displaced_flat_data_of_le (L := L) hL le_rfl c
  let X (i : ℕ) (w : ℕ → E) := synchronousPosition U h x w i
  let Y (i : ℕ) (w : ℕ → E) := synchronousPosition V h x w i
  let Z (i : ℕ) (w : ℕ → E) := X i w - Y i w
  let R (i : ℕ) (w : ℕ → E) := (L : ℝ) • (X i w - c) - gradient U (X i w)
  let q := 1 - h * (L : ℝ)
  have hq : 0 ≤ q := sub_nonneg.mpr hstep
  have hq₁ : q ≤ 1 := sub_le_self _ (by positivity)
  have hX (i : ℕ) : Measurable (X i) :=
    (synchronousPosition_measurable U L₀ hLip h i).comp (measurable_const.prodMk measurable_id)
  have hY (i : ℕ) : Measurable (Y i) :=
    (synchronousPosition_measurable V L hLipV h i).comp (measurable_const.prodMk measurable_id)
  have herror (i : ℕ) : eLpNorm (R i) 2 synchronousGaussian ≤ ENNReal.ofReal B := by
    have h := hres i
    have hg' := hLip.continuous
    rw [← synchronousPosition_map_dirac U L₀ hLip, eLpNorm_map_measure (by fun_prop)
      (hX i).aemeasurable] at h
    exact h
  have he (i : ℕ) : Z (i + 1) = q • Z i + h • R i := by
    funext w
    change malaProposal U h (X i w) (w i) - malaProposal V h (Y i w) (w i) =
      q • (X i w - Y i w) + h • ((L : ℝ) • (X i w - c) - gradient U (X i w))
    have hy : gradient V (Y i w) = (L : ℝ) • (Y i w - c) := hg _
    rw [malaProposal, malaProposal, hy, add_sub_add_right_eq_sub]
    unfold q
    module
  have hb (i : ℕ) : eLpNorm (Z i) 2 synchronousGaussian ≤
      ENNReal.ofReal ((1 - q ^ i) * (B / (L : ℝ))) := by
    induction i with
    | zero =>
      have hzero : Z 0 = 0 := by
        funext w
        exact sub_self x
      simp [hzero]
    | succ i ih =>
      rw [he]
      apply (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      rw [eLpNorm_const_smul, eLpNorm_const_smul, ← ofReal_norm, ← ofReal_norm,
        Real.norm_of_nonneg hq, Real.norm_of_nonneg hh.le]
      refine (add_le_add (mul_le_mul_right ih _) (mul_le_mul_right (herror i) _)).trans_eq ?_
      have hs : 0 ≤ 1 - q ^ i := sub_nonneg.mpr (pow_le_one₀ hq hq₁)
      rw [← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_mul hh.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rw [pow_succ]
      unfold q
      field_simp
      ring
  rw [← synchronousPosition_map_dirac U L₀ hLip, ← synchronousPosition_map_dirac V L hLipV]
  exact (wasserstein2_le_random_cost synchronousGaussian (X n) (Y n) (hX n) (hY n)).trans (hb n)

/-- The residual accumulates over a finite geometric sum. At the initial
point the comparison error is exactly zero. -/
theorem cold_comparison_sharp (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hLip : LipschitzWith L (gradient U)) (c x : E) {h β M : ℝ} (hh : 0 < h)
    (hstep : h * (L : ℝ) ≤ 1) (hβ : 0 ≤ β)
    (hres : ∀ z, ‖gradient U z - (L : ℝ) • (z - c)‖ ≤ β * ‖z - c‖)
    (hM₀ : 0 ≤ M)
    (hM : ∀ i : ℕ, (∫ z, ‖z - c‖ ^ 2 ∂((ulaLawStep U h)^[i] (Measure.dirac x))) ≤ M ^ 2)
    (n : ℕ) :
    wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x))
      ((ulaLawStep (displacedFlatPotential (L : ℝ) c) h)^[n] (Measure.dirac x)) ≤
      ENNReal.ofReal ((1 - (1 - h * (L : ℝ)) ^ n) * (β / (L : ℝ) * M)) := by
  rw [show β / (L : ℝ) * M = β * M / (L : ℝ) by ring]
  apply cold_comparison_rms_gradient U L hL hLip c x hh hstep (mul_nonneg hβ hM₀) _ n
  intro i
  let X (w : ℕ → E) := synchronousPosition U h x w i
  have hX : Measurable X :=
    (synchronousPosition_measurable U L hLip h i).comp (measurable_const.prodMk measurable_id)
  have hg' := hLip.continuous
  rw [← synchronousPosition_map_dirac U L hLip,
    eLpNorm_map_measure (by fun_prop) hX.aemeasurable]
  have hmono : eLpNorm (fun w ↦ (L : ℝ) • (X w - c) - gradient U (X w)) 2 synchronousGaussian ≤
      eLpNorm (β • (fun w ↦ X w - c)) 2 synchronousGaussian := by
    apply eLpNorm_mono (by fun_prop)
    intro w
    change ‖(L : ℝ) • (X w - c) - gradient U (X w)‖ ≤ ‖β • (X w - c)‖
    rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg hβ]
    exact hres _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hβ] at hmono
  rw [ENNReal.ofReal_mul hβ]
  exact hmono.trans (mul_le_mul_right (cold_comparison_rms U L hLip c x hM₀ i (hM i)) _)

/-- A uniform second moment of the original chain and a relative gradient
residual bound control every iterate of the Gaussian comparison. -/
theorem cold_comparison (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hLip : LipschitzWith L (gradient U)) (c x : E) {h β M : ℝ} (hh : 0 < h)
    (hstep : h * (L : ℝ) ≤ 1) (hβ : 0 ≤ β)
    (hres : ∀ z, ‖gradient U z - (L : ℝ) • (z - c)‖ ≤ β * ‖z - c‖)
    (hM₀ : 0 ≤ M)
    (hM : ∀ i : ℕ, (∫ z, ‖z - c‖ ^ 2 ∂((ulaLawStep U h)^[i] (Measure.dirac x))) ≤ M ^ 2)
    (n : ℕ) :
    wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x))
      ((ulaLawStep (displacedFlatPotential (L : ℝ) c) h)^[n] (Measure.dirac x)) ≤
      ENNReal.ofReal (β / (L : ℝ) * M) := by
  apply (cold_comparison_sharp U L hL hLip c x hh hstep hβ hres hM₀ hM n).trans
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (pow_nonneg (sub_nonneg.mpr hstep) _))

end ULA.Convex
