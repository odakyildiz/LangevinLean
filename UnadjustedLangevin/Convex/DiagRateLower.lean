import UnadjustedLangevin.Convex.DiagRateNecessary

set_option linter.style.header false

/-! # Time required to extinguish a single slow coordinate -/

noncomputable section

open Filter
open scoped Topology

namespace ULA.Convex.Diagonal

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {α : Fin d → ℝ} {c x : EuclideanSpace ℝ (Fin d)} {h ε : ℝ} {N : ℕ}

/-- If the mean initially agrees, test the missing variance instead. -/
def multiplier (a u : ℝ) : ℝ :=
  if u = 0 then 4 * Real.sqrt a else |u|⁻¹

private lemma geometric_log {z v : ℝ} (hz : 0 < z) (hv : 0 < v) (he : 0 < ε)
    (hu : z ^ N ≤ ε * v) :
    (Real.log (1 / ε) - Real.log v) * z ≤ (N : ℝ) * (1 - z) := by
  have hl := Real.log_le_log (pow_pos hz _) hu
  rw [Real.log_pow, Real.log_mul he.ne' hv.ne'] at hl
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at hi
  have hi' := mul_le_mul_of_nonneg_right hi hz.le
  rw [sub_mul, inv_mul_cancel₀ hz.ne', one_mul] at hi'
  rw [one_div, Real.log_inv]
  linarith only [mul_le_mul_of_nonneg_right hl hz.le,
    mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg (α := ℝ) N)]

private lemma mean_or_variance {a u : ℝ} (ha : 0 < a) (he : 0 < ε) (hs : a * h < 1)
    (hm : (1 - a * h) ^ N * |u| ≤ ε)
    (hv : (1 - a * h) ^ (2 * N) ≤ 4 * ε * Real.sqrt a) :
    (Real.log (1 / ε) - Real.log (multiplier a u)) * (1 - a * h) ≤
      speed a u * h * N := by
  by_cases hu : u = 0
  · have hl := geometric_log (N := 2 * N) (sub_pos.mpr hs)
      (show 0 < 4 * Real.sqrt a by positivity) he (by linarith only [hv])
    simp only [speed, multiplier, ite_eq_left hu]
    push_cast at hl
    linarith only [hl]
  · have hp : 0 < |u| := abs_pos.mpr hu
    have hl := geometric_log (N := N) (sub_pos.mpr hs) (inv_pos.mpr hp)
      he (by rw [← div_eq_mul_inv]; exact (le_div_iff₀ hp).mpr hm)
    simp only [speed, multiplier, ite_eq_right hu]
    linarith only [hl]

/-- Each coordinate gives an elapsed time restriction. -/
theorem time_lower (ha : ∀ i, 0 < α i) (hh : 0 < h) (hs : ∀ i, α i * h ≤ 1)
    (he : 0 < ε) (hacc : ∀ n ≥ N, error α c x h n ≤ ε) (i : Fin d)
    (hi : α i * h < 1) :
    (Real.log (1 / ε) - Real.log (multiplier (α i) (x i - c i))) * (1 - α i * h) ≤
      speed (α i) (x i - c i) * h * N := by
  obtain ⟨hm, hv⟩ := (necessary ha hh hs he hacc).2 i
  exact mean_or_variance (ha i) he hi hm hv

/-- Multiply the time constraint by the stationary slope. The common
step satisfies the stationary restriction regardless of which coordinate
is slowest. -/
theorem count_lower [NeZero d] (ha : ∀ i, 0 < α i) (hh : 0 < h)
    {δ K : ℝ} (hd : δ < 1) (hs : ∀ i, α i * h ≤ δ)
    (he : 0 < ε) (hacc : ∀ n ≥ N, error α c x h n ≤ ε) (i : Fin d)
    (hi : rate α c x = speed (α i) (x i - c i))
    (hk : Real.log (multiplier (α i) (x i - c i)) ≤ K) :
    slope α * (1 - δ) * (Real.log (1 / ε) - K) ≤ rate α c x * ε * N := by
  have hb := slope_pos ha
  have hr := rate_pos ha c x
  have hs' : ∀ j, α j * h ≤ 1 := fun j ↦ (hs j).trans hd.le
  have hcap := (necessary ha hh hs' he hacc).1
  have ht := time_lower ha hh hs' he hacc i ((hs i).trans_lt hd)
  rw [← hi] at ht
  by_cases hl : 0 ≤ Real.log (1 / ε) - K
  · have h' : (Real.log (1 / ε) - K) * (1 - δ) ≤ rate α c x * h * N :=
      (mul_le_mul (sub_le_sub_left hk _) (sub_le_sub_left (hs i) _)
        (sub_nonneg.mpr hd.le) (hl.trans (sub_le_sub_left hk _))).trans ht
    linarith only [mul_le_mul_of_nonneg_left h' hb.le,
      mul_le_mul_of_nonneg_left hcap (mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) N))]
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb.le (sub_nonneg.mpr hd.le))
      (le_of_not_ge hl)).trans (by positivity)

end ULA.Convex.Diagonal
