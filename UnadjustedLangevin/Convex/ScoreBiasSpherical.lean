import UnadjustedLangevin.Convex.ScoreBiasCount

set_option linter.style.header false

/-! # Exact calibration of the score bound on spherical Gaussians

A single algebraic identity identifies the general nonlinear lower bound
with the full stationary Gaussian error, throughout the range hL ≤ 1.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

private lemma score_linear_spherical {L R t : ℝ} (hL : 0 < L) (hR : 0 < R)
    (htL : t * L ≤ 1) :
    scoreLinearPart (L * R ^ 2) (R ^ 2) ((L * R) ^ 2) L t = (2 - t * L) * L * R := by
  have h₁ : (1 - t * L / 2) ^ 2 * (L * R) ^ 2 +
      L * (1 - t * L / 2) * (L * R ^ 2) + L ^ 2 * R ^ 2 / 4 =
      ((3 / 2 - t * L / 2) * L * R) ^ 2 := by ring
  have h₂ : R ^ 2 - 2 * t * (L * R ^ 2) + t ^ 2 * (L * R) ^ 2 =
      ((1 - t * L) * R) ^ 2 := by ring
  have ha : 0 ≤ 3 / 2 - t * L / 2 := by linarith
  have hb := sub_nonneg.mpr htL
  unfold scoreLinearPart
  rw [h₁, h₂, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  ring

private lemma score_root_spherical {L R t : ℝ} (hL : 0 < L) (hR : 0 < R)
    (htL : t * L ≤ 1) :
    scoreBiasRoot (L * R ^ 2) (R ^ 2) ((L * R) ^ 2) L t =
      R * (1 / Real.sqrt (1 - t * L / 2) - 1) := by
  let s := Real.sqrt (1 - t * L / 2)
  have hw : 0 < 1 - t * L / 2 := by linarith
  have hs : 0 < s := Real.sqrt_pos.mpr hw
  have hs₂ : s ^ 2 = 1 - t * L / 2 := Real.sq_sqrt hw.le
  have hk : ((2 - t * L) * L * R) ^ 2 + 2 * (L - t * L ^ 2 / 2) * t * (L * R) ^ 2 =
      (2 * s * L * R) ^ 2 := by
    linarith only [congrArg (fun z ↦ 4 * z * L ^ 2 * R ^ 2) hs₂]
  unfold scoreBiasRoot
  rw [score_linear_spherical hL hR htL]
  dsimp only
  rw [hk, Real.sqrt_sq (by positivity)]
  change _ = R * (1 / s - 1)
  have ht : 0 < 2 - t * L := by linarith
  field_simp
  linarith only [hs₂]

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The score slope recovers the Gaussian leading coefficient and its
finite-step companion recovers the exact stationary radius discrepancy. -/
theorem scoreBias_spherical (c : E) (L : ℝ≥0) (hL : 0 < (L : ℝ)) :
    let U := displacedFlatPotential (L : ℝ) c
    scoreBiasSlope U L c = Real.sqrt ((L : ℝ) * d) / 4 ∧
      ∀ h : ℝ, h * (L : ℝ) ≤ 1 →
        scoreBiasRoot d (scoreMoment U c) (scoreEnergy U) L h =
          Real.sqrt ((d : ℝ) / L) * (1 / Real.sqrt (1 - h * L / 2) - 1) := by
  intro U
  obtain ⟨hc, hu, hl, hz, _, hg⟩ := displaced_flat_data_of_le (L := L) hL le_rfl c
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hs : (L : ℝ) * scoreMoment U c = d := by
    have hv := gibbs_score_virial U L hc hu hl hz c
    change ∀ z, gradient U z = (L : ℝ) • (z - c) at hg
    simp only [hg, real_inner_smul_left, real_inner_self_eq_norm_sq, integral_const_mul,
      finrank_euclideanSpace_fin] at hv
    exact hv
  let R := Real.sqrt ((d : ℝ) / L)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR₂ : R ^ 2 = (d : ℝ) / L := Real.sq_sqrt (by positivity)
  have hS : scoreMoment U c = R ^ 2 := by rw [hR₂, eq_div_iff hL.ne', mul_comm]; exact hs
  have hI : scoreEnergy U = ((L : ℝ) * R) ^ 2 := by
    change ∀ z, gradient U z = (L : ℝ) • (z - c) at hg
    unfold scoreEnergy
    simp only [hg, norm_smul, Real.norm_eq_abs, abs_of_pos hL, mul_pow, integral_const_mul]
    rw [← hS]
    rfl
  rw [hS] at hs
  constructor
  · unfold scoreBiasSlope
    rw [finrank_euclideanSpace_fin, hS, hI, ← hs, score_linear_spherical hL hR (by simp),
      show (L : ℝ) * ((L : ℝ) * R ^ 2) = ((L : ℝ) * R) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    field_simp
    ring
  · intro h hh
    change _ = R * (1 / Real.sqrt (1 - h * L / 2) - 1)
    rw [hS, hI, ← hs]
    exact score_root_spherical hL hR hh

end ULA.Convex
