import UnadjustedLangevin.Convex.ColdUnbounded

set_option linter.style.header false

/-! # Sharp step and time estimates for a displaced spherical Gaussian

Here t is precision times step and b is the root mean square radius of the target
about its center. The mean and the missing variance decay at different rates.
Keeping both terms gives joint estimates even when the radius varies with accuracy.
-/

noncomputable section

open Filter
open scoped Topology

namespace ULA.Convex

/-- The larger of the mean and variance relaxation times, in units of inverse precision. -/
def coldIsotropicTime (b ε : ℝ) : ℝ :=
  max (Real.log (1 / ε)) (Real.log (b / ε) / 2)

private theorem geometric_log_bound {z u : ℝ} {n : ℕ}
    (hz : 0 < z) (h : z ^ n ≤ u) :
    Real.log (1 / u) * z ≤ (n : ℝ) * (1 - z) := by
  have hl := Real.log_le_log (pow_pos hz _) h
  rw [Real.log_pow] at hl
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at hi
  have hi' := mul_le_mul_of_nonneg_right hi hz.le
  rw [sub_mul, inv_mul_cancel₀ hz.ne', one_mul] at hi'
  rw [one_div, Real.log_inv]
  linarith only [mul_le_mul_of_nonneg_right hl hz.le,
    mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg (α := ℝ) n)]

/-- Both necessary geometric inequalities contribute to the count lower bound. -/
theorem coldIsotropic_rate_lower {b ε δ t : ℝ} {N : ℕ}
    (hb : 0 < b) (he : 0 < ε) (hd : δ ≤ 1)
    (hsmall : 8 * ε ≤ δ * b) (ht : 0 < t) (hcap : t * b ≤ 4 * ε)
    (hm : (1 - t) ^ N ≤ ε)
    (hv : (1 - t) ^ (2 * N) ≤ 4 * ε / b) :
    (1 - δ) * (coldIsotropicTime b ε - Real.log 2) * b ≤ 4 * ε * (N : ℝ) := by
  have ht' : t ≤ δ / 2 := (mul_le_mul_iff_left₀ hb).mp (by linarith only [hcap, hsmall])
  have hz : 0 < 1 - t := by linarith
  have hmean := geometric_log_bound hz hm
  have htwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmax : (coldIsotropicTime b ε - Real.log 2) * (1 - t) ≤ (N : ℝ) * t := by
    unfold coldIsotropicTime
    rcases le_total (Real.log (b / ε) / 2) (Real.log (1 / ε)) with hl | hl
    · rw [max_eq_left hl]
      linarith only [hmean, mul_nonneg htwo hz.le]
    rw [max_eq_right hl]
    have hvar := geometric_log_bound hz hv
    push_cast at hvar
    rw [show 1 / (4 * ε / b) = b / ε / 4 by field_simp,
      Real.log_div (by positivity) (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hvar
    push_cast at hvar
    linarith only [hvar]
  by_cases hh : 0 ≤ coldIsotropicTime b ε - Real.log 2
  · have hrel : 1 - δ ≤ 1 - t := by linarith only [ht, ht']
    have hN := (mul_le_mul_of_nonneg_left hrel hh).trans hmax
    linarith only [mul_le_mul_of_nonneg_right hN hb.le,
      mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg (α := ℝ) N)]
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr hd) (le_of_not_ge hh)) hb.le).trans (by positivity)

private theorem coldIsotropic_inflation {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    4 * ((Real.sqrt (1 - t / 2))⁻¹ - 1) ≤ t * (1 + t) := by
  let s := Real.sqrt (1 - t / 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hsq : s ^ 2 = 1 - t / 2 := Real.sq_sqrt (by linarith)
  have hmul : 4 * (1 - s) * s ≤ t := by
    nlinarith only [hsq, sq_nonneg (1 - s)]
  have ht₁ : 1 ≤ (1 + t) * s ^ 2 := by
    rw [hsq]
    nlinarith only [ht, ht']
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hs)).mp
  change 4 * (s⁻¹ - 1) * s ^ 2 ≤ _
  calc
    _ = 4 * (1 - s) * s := by field_simp
    _ ≤ t := hmul
    _ ≤ _ := by simpa only [mul_one, mul_assoc] using mul_le_mul_of_nonneg_left ht₁ ht.le

/-- A fixed step leaving a fraction of the error for the two transient terms. -/
theorem coldIsotropic_rate_upper {b ε δ : ℝ}
    (hb : 0 < b) (he : 0 < ε) (hd : 0 < δ) (hd₁ : δ ≤ 1) (hsmall : 8 * ε ≤ δ * b) :
    let t := 4 * ε / ((1 + δ) * b)
    0 < t ∧ t ≤ 1 ∧ ∀ n : ℕ, coldIsotropicTime b ε + Real.log (8 / δ) ≤ (n : ℝ) * t →
      Real.exp (-(n : ℝ) * t) + b * Real.exp (-2 * (n : ℝ) * t) +
        b * ((Real.sqrt (1 - t / 2))⁻¹ - 1) ≤ ε := by
  intro t
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ δ / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < (1 + δ) * b)).mpr
    linarith only [hsmall, mul_nonneg (sq_nonneg δ) hb.le]
  refine ⟨ht, by linarith, fun n hn ↦ ?_⟩
  have hmean : Real.exp (-(n : ℝ) * t) ≤ ε * (δ / 8) := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < ε * (δ / 8))).mp
    have hl : Real.log (1 / ε) ≤ coldIsotropicTime b ε := le_max_left _ _
    rw [one_div, Real.log_inv] at hl
    rw [Real.log_mul he.ne' (by positivity), Real.log_div hd.ne' (by norm_num)]
    rw [Real.log_div (by norm_num) hd.ne'] at hn
    linarith only [hl, hn]
  have hvar : b * Real.exp (-2 * (n : ℝ) * t) ≤ ε * (δ / 8) := by
    rw [← le_div_iff₀' hb]
    apply (Real.le_log_iff_exp_le (by positivity : 0 < ε * (δ / 8) / b)).mp
    have hl : Real.log (b / ε) / 2 ≤ coldIsotropicTime b ε := le_max_right _ _
    have hlog : 0 ≤ Real.log (8 / δ) := Real.log_nonneg ((one_le_div hd).mpr (by linarith))
    rw [Real.log_div hb.ne' he.ne'] at hl
    rw [Real.log_div (by positivity) hb.ne', Real.log_mul he.ne' (by positivity),
      Real.log_div hd.ne' (by norm_num)]
    rw [Real.log_div (by norm_num) hd.ne'] at hn hlog
    linarith only [hl, hn, hlog]
  have hinf := coldIsotropic_inflation ht (by linarith)
  have htb : (1 + δ) * b * t = 4 * ε := by unfold t; field_simp
  have hfloor : (1 + δ) * (b * ((Real.sqrt (1 - t / 2))⁻¹ - 1)) ≤ ε * (1 + δ / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hinf (show 0 ≤ (1 + δ) * b by positivity)
    rw [← mul_assoc _ t, htb] at hmul
    linarith only [hmul, mul_le_mul_of_nonneg_left ht' he.le]
  apply (add_le_add (add_le_add hmean hvar) le_rfl).trans
  apply (mul_le_mul_iff_right₀ (show 0 < 1 + δ by positivity)).mp
  linarith only [hfloor, mul_le_mul_of_nonneg_left hd₁ (mul_pos he hd).le]

end ULA.Convex
