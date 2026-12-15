import UnadjustedLangevin.Convex.CoreMoment

set_option linter.style.header false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

local notation "E" => EuclideanSpace ℝ (Fin 1)

private lemma unit_tail_square {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 ≤ 0.03 * Real.exp (5 * u) := by
  have he : 6 * u ≤ Real.exp (5 * u / 2) := by
    have hb := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (5 * u / 2 - 1))
      (Real.exp_pos 1).le
    rw [← Real.exp_add, show 1 + (5 * u / 2 - 1) = 5 * u / 2 by ring] at hb
    linarith only [hb, mul_le_mul_of_nonneg_right Real.exp_one_gt_d9.le hu, hu]
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 6 * u) he 2
  rw [sq (Real.exp _), ← Real.exp_add, add_halves] at h
  linarith only [h, sq_nonneg u]

private lemma unit_residual_sq {t g : ℝ} (h : min t 10 ≤ g ∧ g ≤ max t (-10)) :
    (t - g)^2 ≤ 0.03 * Real.exp (-50) * (Real.exp (5 * t) + Real.exp (5 * (-t))) := by
  rcases lt_or_ge t (-10) with ht | ht
  · rw [min_eq_left (by linarith : t ≤ 10), max_eq_right ht.le] at h
    have h₁ := unit_tail_square (u := -t - 10) (by linarith)
    rw [show 5 * (-t - 10) = -50 + 5 * (-t) by ring, Real.exp_add] at h₁
    have h₂ := pow_le_pow_left₀ (sub_nonneg.mpr h.1) (show g-t ≤ -t-10 by linarith [h.2]) 2
    linarith only [h₁, h₂, mul_pos (Real.exp_pos (-50)) (Real.exp_pos (5 * t))]
  · rw [max_eq_left ht] at h
    rcases le_or_gt t 10 with hi | hi
    · rw [min_eq_left hi] at h
      rw [le_antisymm h.1 h.2, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0)]
      positivity
    · rw [min_eq_right hi.le] at h
      have h₁ := unit_tail_square (u := t - 10) (by linarith)
      rw [show 5 * (t - 10) = -50 + 5 * t by ring, Real.exp_add] at h₁
      have h₂ := pow_le_pow_left₀ (sub_nonneg.mpr h.2) (sub_le_sub_left h.1 t) 2
      linarith only [h₁, h₂, mul_pos (Real.exp_pos (-50)) (Real.exp_pos (5 * (-t)))]

private lemma unit_residual_numeric :
    0.03 * Real.exp (-50) * (Real.exp 25 + Real.exp 25) ≤ (0.000001 : ℝ)^2 := by
  rw [← two_mul, show 0.03 * Real.exp (-50) * (2 * Real.exp 25) =
    0.06 * (Real.exp (-50) * Real.exp 25) by ring, ← Real.exp_add,
    show (-50 : ℝ) + 25 = -((25 : ℕ) * (1 : ℝ)) by norm_num, Real.exp_neg,
    Real.exp_nat_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have hx := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) Real.exp_one_gt_d9.le 25
  linarith only [hx]

/-- A bound on the gradient residual in the actual cold chain.
There is no small global relative error bound for a clipped gradient. -/
theorem UnitCore.rms {U : E → ℝ} {c x : E} (hc : UnitCore U c)
    {L : ℝ≥0} (hl : LipschitzWith L (gradient U)) (hx : ‖x - c‖ ≤ 5)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 3 / 4) (n : ℕ) :
    eLpNorm (fun z ↦ (z - c) - gradient U z) 2
      ((ulaLawStep U h)^[n] (Measure.dirac x)) ≤ ENNReal.ofReal 0.000001 := by
  let μ := (ulaLawStep U h)^[n] (Measure.dirac x)
  let P (z : E) := Real.exp (5 * (z 0 - c 0))
  let Q (z : E) := Real.exp (5 * (-(z 0 - c 0)))
  let A := 0.03 * Real.exp (-50)
  have ha : 0 ≤ A := by unfold A; positivity
  have hp : (∫⁻ z, ENNReal.ofReal (P z) ∂μ) ≤ ENNReal.ofReal (Real.exp 25) := by
    simpa only [one_mul] using hc.moment hl hx hh hh' 1 (Or.inl rfl) n
  have hq : (∫⁻ z, ENNReal.ofReal (Q z) ∂μ) ≤ ENNReal.ofReal (Real.exp 25) := by
    simpa only [neg_one_mul] using hc.moment hl hx hh hh' (-1) (Or.inr rfl) n
  have hsq : (∫⁻ z, ENNReal.ofReal (‖(z - c) - gradient U z‖^2) ∂μ) ≤
      ENNReal.ofReal ((0.000001 : ℝ)^2) := by
    have hpq : (∫⁻ z, ENNReal.ofReal (P z) + ENNReal.ofReal (Q z) ∂μ) ≤
        ENNReal.ofReal (Real.exp 25) + ENNReal.ofReal (Real.exp 25) := by
      rw [lintegral_add_right _ (show Measurable (fun z ↦ ENNReal.ofReal (Q z)) by
        unfold Q; fun_prop)]
      exact add_le_add hp hq
    have hs := mul_le_mul_right hpq (ENNReal.ofReal A)
    rw [← lintegral_const_mul _ (by unfold P Q; fun_prop),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul ha] at hs
    refine (le_trans ?_ hs).trans (ENNReal.ofReal_le_ofReal unit_residual_numeric)
    apply lintegral_mono
    intro z
    dsimp only
    rw [← ENNReal.ofReal_add (show 0 ≤ P z from (Real.exp_pos _).le)
      (show 0 ≤ Q z from (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul ha, unit_norm_eq, PiLp.sub_apply, PiLp.sub_apply, sq_abs]
    exact ENNReal.ofReal_le_ofReal (unit_residual_sq (hc z))
  have hcont := hl.continuous
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (by fun_prop)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hsq
  refine (ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.000001)]

end ULA.Convex
