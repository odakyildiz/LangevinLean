import UnadjustedLangevin.Convex.RootCount

set_option linter.style.header false

/-! # Rounding a point-start count with separate scales for bias and transient error -/

noncomputable section
open ULA.Convex

namespace ULA.StrictConvex

/-- The initial displacement D enters only through the logarithm. The scale s
controls the stationary bias, the step size and the cost of rounding up. -/
theorem point_count_bound {A B r H ε s D : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hr : 0 < r) (hH : 0 < H)
    (he : 0 < ε) (he₁ : ε ≤ s) (hD : 0 ≤ D) :
    let h := min H (ε / (2 * (B * s)))
    (rootCount (A * (s + D)) (B * s) r ε h : ℝ) ≤
      rootCountFactor A B r H * (s / ε) * (1 + Real.log ((s + D) / ε)) := by
  intro h
  let M := max (1 / H) (2 * B)
  let K := max 1 (Real.log (2 * A))
  let W := s / ε * (1 + Real.log ((s + D) / ε))
  have hs := he.trans_le he₁
  have hl : 0 ≤ Real.log ((s + D) / ε) :=
    Real.log_nonneg ((one_le_div he).mpr (he₁.trans (le_add_of_nonneg_right hD)))
  have hw : 1 ≤ W := one_le_mul_of_one_le_of_one_le ((one_le_div he).mpr he₁)
    (le_add_of_nonneg_right hl)
  have hM : 0 < M := (by positivity : 0 < 2 * B).trans_le (le_max_right _ _)
  have hK : 1 ≤ K := le_max_left _ _
  have hK' := zero_lt_one.trans_le hK
  have hw' := zero_lt_one.trans_le hw
  have hsmall : B * s * h ≤ ε / 2 := by
    have hh : h ≤ ε / (2 * (B * s)) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity)).mp hh]
  have hlog : Real.log (A * (s + D) / (ε - B * s * h)) ≤
      K * (1 + Real.log ((s + D) / ε)) := by
    calc
      _ ≤ Real.log (2 * A * ((s + D) / ε)) := by
        rw [show 2 * A * ((s + D) / ε) = A * (s + D) / (ε / 2) by ring]
        exact Real.log_le_log (div_pos (by positivity) (by linarith only [he, hsmall]))
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hsmall]))
      _ ≤ _ := by
        rw [Real.log_mul (by positivity) (by positivity)]
        linarith only [show Real.log (2 * A) ≤ K from le_max_right _ _,
          mul_le_mul_of_nonneg_right hK hl]
  have hmin : ε / (M * s) ≤ h := by
    refine le_min ?_ (div_le_div_of_nonneg_left he.le (by positivity) ?_)
    · have ht : 1 ≤ M * H := (div_le_iff₀ hH).mp (show 1 / H ≤ M from le_max_left _ _)
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [he₁, mul_le_mul_of_nonneg_right ht hs.le]
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le
  have hbound : rootClock (A * (s + D)) (B * s) r ε h ≤ M * K / r * W := by
    unfold rootClock
    calc
      _ ≤ K * (1 + Real.log ((s + D) / ε)) / (r * (ε / (M * s))) := by
        apply div_le_div₀ _ hlog (by positivity) (by gcongr)
        exact mul_nonneg hK'.le (by linarith only [hl])
      _ = _ := by unfold W; field_simp
  calc
    _ ≤ (⌈M * K / r * W⌉₊ : ℝ) := Nat.cast_le.mpr (Nat.ceil_mono hbound)
    _ ≤ M * K / r * W + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ M * K / r * W + W := by gcongr
    _ = _ := by unfold rootCountFactor W K M; ring

end ULA.StrictConvex
