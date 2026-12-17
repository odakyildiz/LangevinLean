import UnadjustedLangevin.Convex.ColdIsotropicTail

set_option linter.style.header false

/-! # Three necessary inequalities for persistent accuracy

The limiting bias bounds the step. The error at the first required iterate
bounds its mean and, together with the bias, the missing variance. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ULA.Convex

/-- The prescribed starting point is at unit distance from the center.
No stability or small-step assumption is needed. -/
theorem coldIsotropic_lower {d : ℕ} [NeZero d] {α h ε : ℝ}
    (hα : 0 < α) (c : EuclideanSpace ℝ (Fin d)) (hc : ‖c‖ = 1)
    (hh : 0 < h) (hε : 0 < ε) (N : ℕ)
    (hacc : ∀ n ≥ N, wasserstein2
      ((ulaLawStep (displacedFlatPotential α c) h)^[n] (Measure.dirac 0))
      (gibbsMeasure (displacedFlatPotential α c)) ≤ ENNReal.ofReal ε) :
    let b := Real.sqrt (d : ℝ) / Real.sqrt α
    α * h * b ≤ 4 * ε ∧ (1 - α * h) ^ N ≤ ε ∧
      (1 - α * h) ^ (2 * N) ≤ 4 * ε / b := by
  intro b
  have hb : 0 < b := div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos _)))
    (Real.sqrt_pos.mpr hα)
  have he : coldUlaTailError (displacedFlatPotential α c) 0 h N ≤ ENNReal.ofReal ε :=
    iSup₂_le hacc
  have hs : α * h < 2 := by
    by_contra! hge
    rw [displaced_flat_tail_unstable c 0 hα hh hge N] at he
    exact ENNReal.ofReal_lt_top.not_ge he
  let q := (1 - α * h) ^ N
  let s := Real.sqrt (1 - α * h / 2)
  let r := Real.sqrt (1 - q ^ 2)
  have hs₀ : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs₂ : s ^ 2 = 1 - α * h / 2 := Real.sq_sqrt (by linarith)
  have hq : q ^ 2 ≤ 1 := by
    unfold q
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_one₀ (sq_nonneg _) (by nlinarith only [mul_pos hα hh, hs])
  have hr₂ : r ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hq)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hr₁ : r ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  rw [displaced_flat_tail_exact c 0 hα hh hs N, max_le_iff,
    ENNReal.ofReal_le_ofReal_iff hε.le, ENNReal.ofReal_le_ofReal_iff hε.le, Real.sqrt_le_iff,
    zero_sub, norm_neg, hc, one_pow, mul_one] at he
  have hfirst : q ^ 2 + b ^ 2 * (r * s⁻¹ - 1) ^ 2 ≤ ε ^ 2 := he.1.2
  have hlast : b * (s⁻¹ - 1) ≤ ε := he.2
  refine ⟨?_, ?_, ?_⟩
  · have hlin : α * h ≤ 4 * (s⁻¹ - 1) := by
      have hrec : 2 ≤ s + s⁻¹ := by
        apply (mul_le_mul_iff_left₀ hs₀).mp
        rw [add_mul, inv_mul_cancel₀ hs₀.ne']
        nlinarith only [sq_nonneg (s - 1)]
      nlinarith only [hs₂, hrec, sq_nonneg (s - 1)]
    linarith only [mul_le_mul_of_nonneg_right hlin hb.le, hlast]
  · exact le_trans (le_abs_self q) ((sq_le_sq₀ (abs_nonneg _) hε.le).mp (by
      rw [sq_abs]
      exact (le_add_of_nonneg_right (by positivity)).trans hfirst))
  · have hgap : -(b * (r * s⁻¹ - 1)) ≤ ε := by
      apply le_trans (neg_le_abs _)
      apply (sq_le_sq₀ (abs_nonneg _) hε.le).mp
      rw [sq_abs, mul_pow]
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans hfirst
    have hm : b * (1 - r) ≤ 2 * ε := by
      linarith only [hgap, mul_le_mul_of_nonneg_left hlast hr₀,
        mul_le_mul_of_nonneg_right hr₁ hε.le]
    have ht : q ^ 2 ≤ 2 * (1 - r) := by linarith only [hr₂, sq_nonneg (1 - r)]
    rw [Nat.mul_comm, pow_mul, le_div_iff₀ hb]
    linarith only [hm, mul_le_mul_of_nonneg_right ht hb.le]

end ULA.Convex
