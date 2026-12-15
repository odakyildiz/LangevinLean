import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

/-! # A lower count from a mean estimate with a controlled remainder

The full logarithm of the largest admissible contraction gives a sharp
scale factor throughout the tolerance interval. -/

noncomputable section
namespace ULA.Convex

/-- A coefficient for the mean lower bound on the window ending at e. -/
def coldMeanSlope (r L D e τ : ℝ) : ℝ :=
  min 1 (Real.log (r / ((1 + τ) * e)) / (1 + Real.log (1 / e))) * e /
    (-Real.log (1 - L * D * e))

private lemma cold_mean_log_step {L D e ε h : ℝ}
    (hL : 0 < L) (he : 0 < e) (hcap : L * D * e < 1)
    (hε : 0 < ε) (hεe : ε ≤ e) (hhD : h ≤ D * ε) :
    0 < 1 - h * L ∧
      -Real.log (1 - h * L) ≤ ε / e * (-Real.log (1 - L * D * e)) := by
  have ha : 0 ≤ ε / e := by positivity
  have hb : 0 ≤ 1 - ε / e := sub_nonneg.mpr ((div_le_one he).mpr hεe)
  have hx : 0 < 1 - L * D * e := sub_pos.mpr hcap
  have hm := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1 - L * D * e ∈ Set.Ioi (0:ℝ) from hx)
    (show (1:ℝ) ∈ Set.Ioi (0:ℝ) by norm_num) ha hb (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, mul_one] at hm
  have hp : 0 < ε / e * (1 - L * D * e) + (1 - ε / e) :=
    add_pos_of_pos_of_nonneg (mul_pos (div_pos hε he) hx) hb
  have hle : ε / e * (1 - L * D * e) + (1 - ε / e) ≤ 1 - h * L := by
    rw [show ε / e * (1 - L * D * e) + (1 - ε / e) = 1 - D * ε * L by
      field_simp
      ring]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hhD hL.le) _
  refine ⟨hp.trans_le hle, ?_⟩
  rw [mul_neg]
  exact neg_le_neg (hm.trans (Real.log_le_log hp hle))

private lemma cold_mean_log_window {r e τ ε : ℝ} (hr : 0 < r) (he : 0 < e)
    (he₁ : e ≤ 1) (hτ : 0 ≤ τ) (hε : 0 < ε) (hεe : ε ≤ e) :
    let J := min 1 (Real.log (r / ((1 + τ) * e)) / (1 + Real.log (1 / e)))
    J * (1 + Real.log (1 / ε)) ≤ Real.log (r / ((1 + τ) * ε)) := by
  intro J
  have hs : 0 < 1 + Real.log (1 / e) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg ((one_le_div he).mpr he₁))
  have hJ : J * (1 + Real.log (1 / e)) ≤ Real.log (r / ((1 + τ) * e)) :=
    (le_div_iff₀ hs).mp (min_le_right _ _)
  have hJ₁ : J ≤ 1 := min_le_left _ _
  have hlog : 0 ≤ Real.log (e / ε) := Real.log_nonneg ((one_le_div hε).mpr hεe)
  have hε' : Real.log (1 / ε) = Real.log (1 / e) + Real.log (e / ε) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hr' : Real.log (r / ((1 + τ) * ε)) =
      Real.log (r / ((1 + τ) * e)) + Real.log (e / ε) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [hε', hr']
  linarith only [hJ, mul_le_mul_of_nonneg_right hJ₁ hlog]

/-- A general mean estimate gives a count whenever the residual remains
small up to the proposed lower time. There is no lower curvature hypothesis. -/
theorem cold_mean_scalar {d L D e r m β τ ε h : ℝ} {N : ℕ}
    (hd : 0 ≤ d) (hL : 0 < L) (hD : 0 < D) (he : 0 < e) (he₁ : e ≤ 1)
    (hcap : L * D * e < 1) (hr : 0 < r) (_hm : 0 ≤ m) (hβ : 0 ≤ β) (hτ : 0 ≤ τ)
    (hε : 0 < ε) (hεe : ε ≤ e) (_hh : 0 < h) (hhD : h ≤ D * ε)
    (hmean : r * (1 - h * L) ^ N ≤ ε + m + (β / L) * Real.sqrt (r ^ 2 + 2 * d * (N * h)))
    (hsmall : m + (β / L) * Real.sqrt
      (r ^ 2 + 2 * d * (D * coldMeanSlope r L D e τ * (1 + Real.log (1 / ε)))) ≤ τ * ε) :
    coldMeanSlope r L D e τ * (1 + Real.log (1 / ε)) / ε ≤ (N : ℝ) := by
  let F := 1 + Real.log (1 / ε)
  let J := min 1 (Real.log (r / ((1 + τ) * e)) / (1 + Real.log (1 / e)))
  let c := coldMeanSlope r L D e τ
  apply le_of_not_gt
  intro hlt
  have htime : (N : ℝ) * h ≤ D * c * F := by
    calc
      _ ≤ N * (D * ε) := mul_le_mul_of_nonneg_left hhD (Nat.cast_nonneg N)
      _ = D * (N * ε) := by ring
      _ ≤ D * (c * F) := mul_le_mul_of_nonneg_left ((lt_div_iff₀ hε).mp hlt).le hD.le
      _ = _ := (mul_assoc _ _ _).symm
  have hres : m + β / L * Real.sqrt (r ^ 2 + 2 * d * (N * h)) ≤ τ * ε := by
    apply le_trans _ hsmall
    gcongr
  obtain ⟨hq, hstep⟩ := cold_mean_log_step hL he hcap hε hεe hhD
  have hprod : (1 - h * L) ^ N * (r / ((1 + τ) * ε)) ≤ 1 := by
    rw [← mul_div_assoc]
    exact (div_le_one (by positivity)).mpr (by linarith only [hmean,hres])
  have hlog := Real.log_nonpos (by positivity) hprod
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have hratio : J * F ≤ N * (ε / e * (-Real.log (1 - L * D * e))) := by
    apply (cold_mean_log_window hr he he₁ hτ hε hεe).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg N))
    linarith only [hlog]
  have hp : 0 < -Real.log (1 - L * D * e) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr hcap) (sub_lt_self _ (by positivity)))
  change (J * e / (-Real.log (1 - L * D * e))) * F / ε > (N : ℝ) at hlt
  rw [div_mul_eq_mul_div, div_div, gt_iff_lt, lt_div_iff₀ (by positivity)] at hlt
  have hbound := mul_le_mul_of_nonneg_right hratio he.le
  rw [mul_assoc (N:ℝ), mul_right_comm (ε / e), div_mul_cancel₀ _ he.ne'] at hbound
  linarith only [hlt,hbound]

end ULA.Convex
