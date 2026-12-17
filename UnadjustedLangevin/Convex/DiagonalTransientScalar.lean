import UnadjustedLangevin.Convex.DiagonalPrecision

set_option linter.style.header false

/-! # Coordinate estimates for the distance to the invariant law -/

noncomputable section
namespace ULA.Convex.Diagonal

/-- A lower prefactor from either the initial displacement or the variance deficit. -/
def amplitude (a u : ℝ) : ℝ := if u = 0 then (Real.sqrt a)⁻¹ / 2 else |u|

lemma amplitude_pos {a : ℝ} (ha : 0 < a) (u : ℝ) : 0 < amplitude a u := by
  unfold amplitude
  split_ifs with hu
  · positivity
  · exact abs_pos.mpr hu

/-- Squared contribution to the distance to the numerical stationary law. -/
def transientCost (a u h : ℝ) (n : ℕ) :=
  let q := (1 - a * h) ^ n
  let s := (Real.sqrt (1 - a * h / 2))⁻¹ * (Real.sqrt a)⁻¹
  (q * u) ^ 2 + (Real.sqrt (1 - q ^ 2) * s - s) ^ 2

lemma transientCost_nonneg (a u h : ℝ) (n : ℕ) : 0 ≤ transientCost a u h n :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma power_bounds {a h : ℝ} (hs : a * h < 1) (n : ℕ) :
    Real.exp (-(a / (1 - a * h) * n * h)) ≤ (1 - a * h) ^ n ∧
    (1 - a * h) ^ n ≤ Real.exp (-(a * n * h)) := by
  have hp : 0 < 1 - a * h := sub_pos.mpr hs
  constructor
  · have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hl
    have he : -(a / (1 - a * h) * h) ≤ Real.log (1 - a * h) := by
      have hq : (1 - a * h)⁻¹ - 1 = a / (1 - a * h) * h := by field_simp; ring
      linarith only [hl, hq]
    rw [← Real.log_le_log_iff (Real.exp_pos _) (pow_pos hp _), Real.log_exp, Real.log_pow]
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n)]
  · rw [mul_right_comm a, mul_comm (a * h), ← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hp.le (by linarith only [Real.add_one_le_exp (-(a * h))]) _

private lemma scale_bounds {a h q : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hs : a * h < 1) (hq : q ^ 2 ≤ 1) :
    let s := (Real.sqrt (1 - a * h / 2))⁻¹ * (Real.sqrt a)⁻¹
    ((Real.sqrt a)⁻¹ / 2 * q ^ 2) ^ 2 ≤ (Real.sqrt (1 - q ^ 2) * s - s) ^ 2 ∧
      (Real.sqrt (1 - q ^ 2) * s - s) ^ 2 ≤
        2 * (Real.sqrt a)⁻¹ ^ 2 * (q ^ 2) ^ 2 := by
  intro s
  let r := Real.sqrt (1 - q ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr₁ : r ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have hr₂ : r ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hq)
  have hrl : q ^ 2 / 2 ≤ 1 - r := by linarith only [hr₂, sq_nonneg (1 - r)]
  have hru : 1 - r ≤ q ^ 2 := by
    linarith only [hr₂, mul_nonneg hr (sub_nonneg.mpr hr₁)]
  have ht : 0 < 1 - a * h / 2 := by linarith only [hs]
  have ht₁ : 1 ≤ (Real.sqrt (1 - a * h / 2))⁻¹ := by
    rw [← one_div]
    exact (one_le_div (Real.sqrt_pos.mpr ht)).mpr
      (Real.sqrt_le_one.mpr (sub_le_self _ (by positivity)))
  have ht₂ : (Real.sqrt (1 - a * h / 2))⁻¹ ^ 2 ≤ 2 := by
    rw [inv_pow, Real.sq_sqrt ht.le, ← one_div, div_le_iff₀ ht]
    linarith only [hs]
  have hsl : (Real.sqrt a)⁻¹ ≤ s := le_mul_of_one_le_left (by positivity) ht₁
  have hsu : s ^ 2 ≤ 2 * (Real.sqrt a)⁻¹ ^ 2 := by
    unfold s
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right ht₂ (sq_nonneg _)
  rw [sub_sq_comm, ← one_sub_mul]
  constructor
  · apply pow_le_pow_left₀ (by positivity)
    have hm := mul_le_mul hrl hsl (by positivity) (sub_nonneg.mpr hr₁)
    linarith only [hm]
  · rw [mul_pow, mul_comm _ (s ^ 2)]
    exact mul_le_mul hsu (pow_le_pow_left₀ (sub_nonneg.mpr hr₁) hru 2) (sq_nonneg _)
      (by positivity)

/-- The active mode yields a lower bound for this coordinate. The upper bound
can use any common rate below its speed. -/
theorem transientCost_bounds {a h u r : ℝ} (ha : 0 < a) (hh : 0 < h) (hs : a * h < 1)
    (hr : r ≤ speed a u) (n : ℕ) :
    (amplitude a u * Real.exp (-(speed a u / (1 - a * h) * n * h))) ^ 2 ≤
      transientCost a u h n ∧
    transientCost a u h n ≤ (u ^ 2 + 2 * (Real.sqrt a)⁻¹ ^ 2) *
      Real.exp (-(r * n * h)) ^ 2 := by
  let q := (1 - a * h) ^ n
  have hq : 0 ≤ q := pow_nonneg (sub_nonneg.mpr hs.le) _
  have hq₁ : q ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hs.le) (sub_le_self _ (by positivity))
  obtain ⟨hl, hu⟩ := power_bounds hs n
  obtain ⟨hl', hu'⟩ := scale_bounds ha hh hs (pow_le_one₀ hq hq₁)
  unfold transientCost
  dsimp only
  have htr (a b : ℝ) (hab : a ≤ b) : a * n * h ≤ b * n * h :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _)) hh.le
  constructor
  · by_cases hx : u = 0
    · simp only [amplitude, speed, ite_eq_left hx]
      refine le_trans ?_ (le_trans hl' (le_add_of_nonneg_left (sq_nonneg _)))
      have hi := pow_le_pow_left₀ (Real.exp_pos _).le hl 2
      rw [sq, ← Real.exp_add] at hi
      rw [show -(2 * a / (1 - a * h) * n * h) = -(a / (1 - a * h) * n * h) +
        -(a / (1 - a * h) * n * h) by ring]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hi (by positivity)) _
    · simp only [amplitude, speed, ite_eq_right hx]
      refine le_trans ?_ (le_add_of_nonneg_right (sq_nonneg _))
      rw [mul_pow, sq_abs, mul_pow, mul_comm (q ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _) (sq_nonneg _)
  · have hr₂ : r ≤ 2 * a := by unfold speed at hr; split at hr <;> linarith
    have he₂ : q ^ 2 ≤ Real.exp (-(r * n * h)) := by
      apply (pow_le_pow_left₀ hq hu 2).trans
      rw [sq, ← Real.exp_add, Real.exp_le_exp]
      linarith only [htr _ _ hr₂]
    rw [add_mul]
    refine add_le_add ?_ (hu'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) he₂ _) (by positivity)))
    by_cases hx : u = 0
    · simp [hx]
    simp only [speed, ite_eq_right hx] at hr
    have he := hu.trans (Real.exp_le_exp.mpr (neg_le_neg (htr _ _ hr)))
    rw [mul_pow, mul_comm _ (u ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq he _) (sq_nonneg _)

end ULA.Convex.Diagonal
