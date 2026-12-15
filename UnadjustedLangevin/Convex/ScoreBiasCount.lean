import UnadjustedLangevin.Convex.ScoreBias

set_option linter.style.header false

/-! # Strengthening the cold-start count on its full accuracy interval -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Lower bound on the target gradient energy from the virial identity. -/
lemma score_moment_energy (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (c : E) :
    (d : ℝ) ^ 2 ≤ scoreEnergy U * scoreMoment U c := by
  let S := scoreMoment U c
  let D := (d : ℝ)
  let π := gibbsMeasure U
  have : IsProbabilityMeasure π := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hπ : MemLp (fun z ↦ z - c) 2 π :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (convex_gibbs_integrable_norm_pow U hU.continuous hconv hZ c 2)
  have hd : 0 < D := Nat.cast_pos.mpr (NeZero.pos d)
  have hs : D / (L : ℝ) ≤ S := by
    simpa only [finrank_euclideanSpace_fin, D, S, scoreMoment] using
      convex_gibbs_spread U L hL hconv hU hLip hZ c
  have hS := (div_pos hd hL).trans_le hs
  have hleft := (score_pairing_integrable U L hLip c π hπ).const_mul (2 * D * S)
  have hg := score_gradient_mem U L hLip c π hπ
  have hI := (hg.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul (S ^ 2)
  have hJ := (hπ.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul (D ^ 2)
  have hw (z : E) : 2 * D * S * ⟪gradient U z, z - c⟫ ≤
      S ^ 2 * ‖gradient U z‖ ^ 2 + D ^ 2 * ‖z - c‖ ^ 2 := by
    linarith only [sq_nonneg (S * ‖gradient U z‖ - D * ‖z - c‖),
      mul_le_mul_of_nonneg_left (real_inner_le_norm (gradient U z) (z - c))
        (show 0 ≤ D * S by positivity)]
  have hu := integral_mono hleft (hI.add hJ) hw
  have hp : (∫ z, ⟪gradient U z, z - c⟫ ∂π) = D := by
    simpa only [finrank_euclideanSpace_fin] using gibbs_score_virial U L hconv hU hLip hZ c
  simp only [Pi.add_apply, integral_add hI hJ, integral_const_mul, hp] at hu
  change 2 * D * S * D ≤ S ^ 2 * scoreEnergy U + D ^ 2 * S at hu
  change D ^ 2 ≤ scoreEnergy U * S
  apply (mul_le_mul_iff_right₀ hS).mp
  linarith only [hu]

private lemma score_ratio_scalar {d L R I : ℝ} (hd : 0 < d) (hL : 0 < L)
    (hR : 0 < R) (hi : 0 < I) (hle : I ≤ L * d) (hR₀ : d ≤ L * R ^ 2)
    (hI : d ^ 2 ≤ I * R ^ 2) :
    1 ≤ coldStepSlope d L R * (I / (2 * scoreLinearPart d (R ^ 2) I L 0)) := by
  have hA : 0 < scoreLinearPart d (R ^ 2) I L 0 := by
    unfold scoreLinearPart
    simp only [zero_mul, zero_div, sub_zero, one_pow, one_mul]
    positivity
  have hupper : scoreLinearPart d (R ^ 2) I L 0 ≤ 2 * L * R := by
    unfold scoreLinearPart
    simp only [zero_mul, zero_div, sub_zero, one_pow, one_mul, mul_zero, mul_one,
      Real.sqrt_sq hR.le,
      zero_pow (by norm_num : 2 ≠ 0), add_zero]
    have hu : Real.sqrt (I + L * d + L ^ 2 * R ^ 2 / 4) ≤ 3 / 2 * L * R := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      linarith only [hle, mul_le_mul_of_nonneg_left hR₀ hL.le]
    linarith only [hu]
  unfold coldStepSlope
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hupper (sq_nonneg d),
    mul_le_mul_of_nonneg_left hI (show 0 ≤ L * R by positivity)]

/-- The new step restriction improves the old one, including at equality
in the spherical Gaussian case. -/
theorem scoreBiasSlope_improves (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (c : E) :
    1 ≤ coldStepSlope d L (coldRadius U c) * scoreBiasSlope U L c := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hs : (d : ℝ) / (L : ℝ) ≤ scoreMoment U c := by
    simpa only [finrank_euclideanSpace_fin, scoreMoment] using
      convex_gibbs_spread U L hL hconv hU hLip hZ c
  have hS := (div_pos hd hL).trans_le hs
  have hR : 0 < coldRadius U c := Real.sqrt_pos.mpr hS
  have heq : coldRadius U c ^ 2 = scoreMoment U c := Real.sq_sqrt hS.le
  have hi := scoreEnergy_pos U L hconv hU hLip hZ
  have hle : scoreEnergy U ≤ (L : ℝ) * d := by
    simpa only [finrank_euclideanSpace_fin, scoreEnergy, mul_comm] using
      integral_norm_sq_gradient_gibbs_le U L hU hLip hZ
  have hR₀ : (d : ℝ) ≤ (L : ℝ) * coldRadius U c ^ 2 := by
    rw [heq, mul_comm]; exact (div_le_iff₀ hL).mp hs
  have hI := score_moment_energy U L hL hconv hU hLip hZ c
  rw [← heq] at hI
  have hi' := score_ratio_scalar hd hL hR hi hle hR₀ hI
  rw [heq] at hi'
  simpa only [scoreBiasSlope, finrank_euclideanSpace_fin] using hi'

/-- The full explicit count interval is unchanged. Multiplying the old
correlation estimate by the score ratio strengthens the lower coefficient. -/
theorem convex_ula_score_count (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (hc : IsMinOn U univ c) (x : E) :
    let D := coldStepSlope d L (coldRadius U c)
    let e := coldWindow d L (coldRadius U c)
    let a := coldLowerFactor U L c x e
    let b := scoreBiasSlope U L c
    1 ≤ D * b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ e →
      b / ε * max (D * a * (1 + Real.log (1 / ε))) (coldFloor d L ε) ≤
        (coldUlaOptimalCount U x ε : ℝ) := by
  intro D e a b
  have hwin := convex_ula_cold_window U L hL hconv hU hLip hZ c hc x
  have hcorr := convex_ula_cold_lower_explicit U L hL hconv hU hLip hZ c hc x
  rw [finrank_euclideanSpace_fin] at hwin hcorr
  refine ⟨scoreBiasSlope_improves U L hL hconv hU hLip hZ c, ?_⟩
  intro ε hε he
  let N := coldUlaOptimalCount U x ε
  obtain ⟨h, hh, hacc⟩ := (coldUlaOptimalCount_isLeast d U L hL hconv hU hLip hZ x hε).1
  have hb := (convex_ula_score_step U L hL hconv hU hLip hZ c (Measure.dirac x)
    hh hε N hacc).1
  obtain ⟨hD, _, _, _, hr⟩ := hwin
  obtain ⟨hhε, _, hfloor⟩ := hr ε hε he h hh N hacc
  have hcap : h ≤ 1 / (L : ℝ) := by
    have hs : ε ≤ 1 / ((L : ℝ) * D) := he.trans (min_le_right _ _)
    apply (le_div_iff₀ hL).mpr
    have hD₀ : 0 < D := hD
    change h ≤ D * ε at hhε
    linarith only [mul_le_mul_of_nonneg_right hhε hL.le, (le_div_iff₀ (mul_pos hL hD₀)).mp hs]
  rw [min_eq_left hcap] at hb
  have hb₀ : 0 < b := scoreBiasSlope_pos U L hconv hU hLip hZ c
  have htime := (hcorr.2.2.2.2 ε hε he h hh N hacc).1
  have hm : max (D * a * (1 + Real.log (1 / ε))) (coldFloor d L ε) ≤ N * h := max_le htime hfloor
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ b / ε)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hε]
  change h * b ≤ ε at hb
  change _ ≤ (N : ℝ) * ε
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) N)]

end ULA.Convex
