import UnadjustedLangevin.Convex.ColdIsotropicExact
import UnadjustedLangevin.Convex.RootNumerical

set_option linter.style.header false

/-! # A uniform fixed-step count for the spherical reference chain

The third term of the log series pays for rounding the count down. The
remaining exponential decay offsets the increasing variance error.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace ULA.Convex

private lemma reference_log {h : ℝ} (hh : 0 < h) (hcap : h ≤ 1 / 27) :
    h + h ^ 2 / 2 + h ^ 3 / 3 ≤ -Real.log (1 - h) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := h)
    (by rw [abs_of_pos hh]; linarith only [hcap])
  have hl := hs.summable.sum_le_tsum (Finset.range 3) (fun _ _ ↦ by positivity)
  rw [hs.tsum_eq] at hl
  norm_num [Finset.sum_range_succ] at hl
  exact hl

private lemma reference_exponent {h t : ℝ} (hh : 0 < h) (hcap : h ≤ 1 / 27)
    (ht : 5.6 ≤ t) (n : ℕ) (hn : t ≤ (n : ℝ) * h + h) :
    2 * t + (3.6 * h + 2.6 * h ^ 2) ≤ 2 * n * (-Real.log (1 - h)) := by
  have hc := mul_le_mul_of_nonneg_left (reference_log hh hcap) (Nat.cast_nonneg n)
  have hu := mul_le_mul_of_nonneg_right hn
    (show 0 ≤ 1 + h / 2 + h ^ 2 / 3 by positivity)
  have ht' := mul_le_mul_of_nonneg_right ht (show 0 ≤ h / 2 + h ^ 2 / 3 by positivity)
  linarith only [hc, hu, ht', mul_le_mul_of_nonneg_right hcap (sq_nonneg h), sq_nonneg h]

private lemma reference_exp_cover {h : ℝ} (hh : 0 < h) (hcap : h ≤ 1 / 27) :
    Real.exp (-2) ≤ (0.13534 - 0.464 * h) * Real.exp (3.6 * h + 2.6 * h ^ 2) := by
  have hp : 0 < 0.13534 - 0.464 * h := by linarith only [hcap]
  have he : Real.exp (-2) ≤ 0.13534 := by
    rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add]
    exact (mul_self_le_mul_self (Real.exp_nonneg _) Real.exp_neg_one_lt_d9.le).trans
      (by norm_num)
  have hx : 1 + 3.6 * h + 9.08 * h ^ 2 ≤ Real.exp (3.6 * h + 2.6 * h ^ 2) := by
    refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (by positivity))
    linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 3.6 * h)
      (le_add_of_nonneg_right (by positivity : 0 ≤ 2.6 * h ^ 2)) 2]
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hx hp.le))
  linarith only [hh, mul_le_mul_of_nonneg_right hcap hh.le,
    mul_le_mul_of_nonneg_right hcap (sq_nonneg h)]

private lemma reference_mean {h ε : ℝ} (hh : 0 < h) (hcap : h ≤ 1 / 27)
    (he : 0 < ε) (he' : ε ≤ 0.01) (n : ℕ) (hn : 1 + Real.log (1 / ε) ≤ (n : ℝ) * h + h) :
    ((1 - h) ^ n) ^ 2 ≤ (0.13534 - 0.464 * h) * ε ^ 2 := by
  have ht : 5.6 ≤ 1 + Real.log (1 / ε) :=
    (show (5.6 : ℝ) ≤ 5.60517 by norm_num).trans (root_numerical_log.2.1.trans
      (add_le_add le_rfl (Real.log_le_log (by norm_num) (one_div_le_one_div_of_le he he'))))
  have hb := reference_exponent hh hcap ht n hn
  rw [Real.log_div one_ne_zero he.ne', Real.log_one] at hb
  let D := 3.6 * h + 2.6 * h ^ 2
  have hx : ((1 - h) ^ n) ^ 2 * Real.exp D ≤ Real.exp (-2) * ε ^ 2 := by
    rw [show (1 - h) ^ n = Real.exp (n * Real.log (1 - h)) by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hcap])],
      show ε ^ 2 = Real.exp ((2 : ℕ) * Real.log ε) by rw [Real.exp_nat_mul, Real.exp_log he],
      ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold D
    push_cast
    linarith only [hb]
  apply (mul_le_mul_iff_left₀ (Real.exp_pos D)).mp
  refine hx.trans ((mul_le_mul_of_nonneg_right (reference_exp_cover hh hcap)
    (sq_nonneg ε)).trans_eq ?_)
  unfold D
  ring

private lemma reference_scale {h ε q : ℝ} (hh : 0 < h) (hcap : h ≤ 1 / 27)
    (he : 0 < ε) (he' : ε ≤ 0.01) (heq : h = 100 * ε / 27)
    (hq : q ^ 2 ≤ (0.13534 - 0.464 * h) * ε ^ 2) :
    q ^ 2 + (Real.sqrt (1 - q ^ 2) * (Real.sqrt (1 - h / 2))⁻¹ - 1) ^ 2 ≤ ε ^ 2 := by
  let s := Real.sqrt (1 - h / 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith only [hcap])
  have hs₂ : s ^ 2 = 1 - h / 2 := Real.sq_sqrt (by linarith only [hcap])
  have hq' : q ^ 2 ≤ h / 2 := by
    linarith only [hq, he, heq, mul_le_mul_of_nonneg_right he' he.le, mul_nonneg hh.le
      (sq_nonneg ε)]
  have hlo : s ≤ Real.sqrt (1 - q ^ 2) :=
    Real.sqrt_le_sqrt (sub_le_sub_left hq' 1)
  have hhi : Real.sqrt (1 - q ^ 2) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith only [sq_nonneg q]⟩
  have hv : (Real.sqrt (1 - q ^ 2) * s⁻¹ - 1) ^ 2 ≤ (h / (2 * s * (1 + s))) ^ 2 := by
    rw [← div_eq_mul_inv]
    apply pow_le_pow_left₀ (sub_nonneg.mpr ((one_le_div hs).mpr hlo)) _ 2
    calc
      _ ≤ 1 / s - 1 :=
        sub_le_sub (div_le_div_of_nonneg_right hhi hs.le) le_rfl
      _ = h / (2 * s * (1 + s)) := by field_simp; linarith only [hs₂]
  have hp : 4 - 3 * h ≤ s ^ 2 * (1 + s) ^ 2 := by
    linarith only [hs₂, mul_nonneg (sq_nonneg (s - 1))
      (show 0 ≤ s ^ 2 + 4 * s + 2 by positivity)]
  have hu : (100 / 27 : ℝ) ^ 2 ≤ (0.86466 + 0.464 * h) * (4 * (4 - 3 * h)) := by
    linarith only [hcap, mul_le_mul_of_nonneg_right hcap hh.le]
  have hb : (h / (2 * s * (1 + s))) ^ 2 ≤ (0.86466 + 0.464 * h) * ε ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have hl := hu.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp
      (by norm_num : (0 : ℝ) ≤ 4)) (by positivity))
    rw [heq] at hl ⊢
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg ε)]
  change q ^ 2 + (Real.sqrt (1 - q ^ 2) * s⁻¹ - 1) ^ 2 ≤ ε ^ 2
  linarith only [hq, hv, hb]

local notation "E" => EuclideanSpace ℝ (Fin 1)

/-- At every tolerance up to one hundredth, one fixed step reaches and
maintains the required distance from a prescribed unit displacement. -/
theorem unit_reference_steps (c x : E) (hx : ‖x - c‖ = 1)
    (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 0.01) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 / 4 ∧ ∃ N : ℕ,
      (N : ℝ) ≤ 0.27 * (1 + Real.log (1 / ε)) / ε ∧ ∀ n ≥ N,
        wasserstein2 ((ulaLawStep (displacedFlatPotential 1 c) h)^[n] (Measure.dirac x))
          (gibbsMeasure (displacedFlatPotential 1 c)) ≤ ENNReal.ofReal ε := by
  let h := 100 * ε / 27
  let t := 1 + Real.log (1 / ε)
  let N := ⌊t / h⌋₊
  have hh : 0 < h := by unfold h; positivity
  have hcap : h ≤ 1 / 27 := by unfold h; linarith only [he']
  have ht : 0 ≤ t := add_nonneg zero_le_one
    (Real.log_nonneg ((one_le_div he).mpr (by linarith only [he'])))
  refine ⟨h, hh, by linarith only [hcap], N, ?_, ?_⟩
  · refine (Nat.floor_le (div_nonneg ht hh.le)).trans_eq ?_
    unfold h t
    field_simp
    ring
  intro n hn
  have htime : t ≤ (n : ℝ) * h + h := by
    have hN : t / h < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [(div_lt_iff₀ hh).mp hN, mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hn) hh.le]
  have hq := reference_mean hh hcap he he' n htime
  rw [displaced_flat_exact c x zero_lt_one hh (by linarith only [hcap]) n]
  simp only [Nat.cast_one, Real.sqrt_one, div_one, hx, one_pow, one_mul, mul_one]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr
    ⟨he.le, reference_scale hh hcap he he' rfl hq⟩)

end ULA.Convex
