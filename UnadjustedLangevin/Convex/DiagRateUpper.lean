import UnadjustedLangevin.Convex.DiagRateNecessary

set_option linter.style.header false

/-! # Diagonal Gaussian error with the exact cold relaxation rate

The transient uncertainty and stationary inflation act in opposite
directions on each standard deviation. We may add their squared errors
instead of losing the leading constant in a two-term inequality. -/

noncomputable section

open Filter
open scoped Topology

namespace ULA.Convex.Diagonal

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {α : Fin d → ℝ} {h : ℝ}

/-- Root mean square distance under the target from the actual starting point. -/
def radius (α : Fin d → ℝ) (c x : E) : ℝ :=
  Real.sqrt (∑ i, ((x i - c i) ^ 2 + (Real.sqrt (α i))⁻¹ ^ 2))

private lemma stddev_sq_le {t q : ℝ} (ht : 1 ≤ t) (hq : q ^ 2 ≤ 1) :
    (Real.sqrt (1 - q ^ 2) * t - 1) ^ 2 ≤ (t - 1) ^ 2 + (q ^ 2) ^ 2 := by
  let s := Real.sqrt (1 - q ^ 2)
  have hp : 0 ≤ s := Real.sqrt_nonneg _
  have hs : s ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have hl : 1 - q ^ 2 ≤ s := by
    rw [show 1 - q ^ 2 = s ^ 2 from (Real.sq_sqrt (sub_nonneg.mpr hq)).symm]
    exact pow_le_of_le_one hp hs (by norm_num)
  rcases le_total 1 (s * t) with h | h
  · have hu : s * t ≤ t := mul_le_of_le_one_left (zero_le_one.trans ht) hs
    exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub hu le_rfl) 2).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  · have hv := hl.trans (le_mul_of_one_le_right hp ht)
    have hu := pow_le_pow_left₀ (sub_nonneg.mpr h) (show 1 - s * t ≤ q ^ 2 by linarith) 2
    rw [sub_sq_comm] at hu
    exact hu.trans (le_add_of_nonneg_left (sq_nonneg _))

private lemma mean_sq_le {r a u q : ℝ} (hh : 0 < h) (n : ℕ)
    (hs : r ≤ speed a u) (hq : 0 ≤ q) (he : q ≤ Real.exp (-(a * h * n))) :
    (q * u) ^ 2 ≤ u ^ 2 * Real.exp (-(r * h * n)) ^ 2 := by
  by_cases hu : u = 0
  · simp [hu]
  · simp only [speed, ite_eq_right hu] at hs
    have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hh.le)
      (Nat.cast_nonneg (α := ℝ) n)
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hq (he.trans (Real.exp_le_exp.mpr (neg_le_neg hc))) 2) (sq_nonneg _)

private lemma coord_error {r a u : ℝ} (ha : 0 < a) (hh : 0 < h) (hs : a * h ≤ 1)
    (hr : r ≤ speed a u) (n : ℕ) :
    let q := (1 - a * h) ^ n
    let v := (Real.sqrt (1 - a * h / 2))⁻¹
    (q * u) ^ 2 + ((Real.sqrt (1 - q ^ 2) * v - 1) * (Real.sqrt a)⁻¹) ^ 2 ≤
      ((v - 1) * (Real.sqrt a)⁻¹) ^ 2 + (u ^ 2 + (Real.sqrt a)⁻¹ ^ 2) *
        Real.exp (-(r * h * n)) ^ 2 := by
  intro q v
  have hq : 0 ≤ q := pow_nonneg (sub_nonneg.mpr hs) _
  have hq₁ : q ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hs) (sub_le_self _ (by positivity))
  have he : q ≤ Real.exp (-(a * h * n)) := by
    rw [mul_comm (a * h), ← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hs)
      (by linarith only [Real.add_one_le_exp (-(a * h))]) _
  have hr₂ : r ≤ 2 * a := by
    unfold speed at hr
    split at hr <;> linarith
  have he₂ : q ^ 2 ≤ Real.exp (-(r * h * n)) := by
    apply (pow_le_pow_left₀ hq he 2).trans
    rw [sq, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr₂ hh.le)
      (Nat.cast_nonneg (α := ℝ) n)]
  have hv : 1 ≤ v := by
    unfold v
    rw [← one_div]
    exact (one_le_div (Real.sqrt_pos.mpr (by linarith))).mpr
      (Real.sqrt_le_one.mpr (sub_le_self _ (by positivity)))
  have hstd := stddev_sq_le hv (pow_le_one₀ hq hq₁)
  have hsq := hstd.trans (add_le_add le_rfl (pow_le_pow_left₀ (sq_nonneg _) he₂ 2))
  have hμ := mean_sq_le hh n hr hq he
  rw [mul_pow (_ - 1), mul_pow (v - 1)]
  linarith only [hμ, mul_le_mul_of_nonneg_right hsq (sq_nonneg (Real.sqrt a)⁻¹)]

/-- Keep the squared-error contributions separate, uniformly over all iterations. -/
theorem error_sq_upper [NeZero d] (ha : ∀ i, 0 < α i) (c x : E) (hh : 0 < h)
    (hs : ∀ i, α i * h ≤ 1) (n : ℕ) :
    error α c x h n ^ 2 ≤ bias α h ^ 2 +
      radius α c x ^ 2 * Real.exp (-(rate α c x * h * n)) ^ 2 := by
  unfold error bias radius
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  exact coord_error (ha i) hh (hs i)
    (Finset.inf'_le (fun j ↦ speed (α j) (x j - c j)) hi) n

end ULA.Convex.Diagonal
