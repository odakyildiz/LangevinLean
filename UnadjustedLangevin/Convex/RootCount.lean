import UnadjustedLangevin.Convex.RootData
import UnadjustedLangevin.Convex.RootOptimalStep

set_option linter.style.header false

/-! # Explicit counts with separate stationary and transient constants -/

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal

namespace ULA.Convex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A geometric transient and a separate linear error for the original ULA law. -/
def RootControl (U : E → ℝ) (x : E) (A B r H : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧ 0 < r ∧ 0 < H ∧
    ∀ h, 0 < h → h ≤ H → ∀ n : ℕ,
      wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        ENNReal.ofReal (A * Real.exp (-(r * (n : ℝ) * h)) + B * h)

/-- A simple coefficient for all errors up to one, including rounding. -/
def rootCountFactor (A B r H : ℝ) : ℝ :=
  1 + max (1 / H) (2 * B) * max 1 (Real.log (2 * A)) / r

variable {U : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {A B r H ε : ℝ}

/-- The count for every admissible bias allocation, without an asymptotic relaxation. -/
theorem RootControl.iteration (hctrl : RootControl U x A B r H)
    {h : ℝ} (hh : 0 < h) (hle : h ≤ H) (he : B * h < ε) :
    ∀ n ≥ rootCount A B r ε h,
      wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        ENNReal.ofReal ε := by
  obtain ⟨hA, _, hr, _, hq⟩ := hctrl
  intro n hn
  exact (hq h hh hle n).trans
    (ENNReal.ofReal_le_ofReal ((rootCount_le_iff hA hr hh he n).mp hn))

/-- Optimize the sufficient integer count including the step ceiling. -/
theorem RootControl.optimal_step (hctrl : RootControl U x A B r H)
    (he : 0 < ε) (heA : ε < A) :
    ∃ t : ℝ, 0 < t ∧ t < ε / B ∧ Real.log (A / (ε - B * t)) = B * t / (ε - B * t) ∧
      let s := min H t
      0 < s ∧ B * s < ε ∧
      (∀ n ≥ rootCount A B r ε s, wasserstein2 ((ulaLawStep U s)^[n] (Measure.dirac x))
        (gibbsMeasure U) ≤ ENNReal.ofReal ε) ∧
      (∀ (h : ℝ) (n : ℕ), 0 < h → h ≤ H → A * Real.exp (-(r * (n : ℝ) * h)) + B * h ≤ ε →
        rootCount A B r ε s ≤ n) := by
  obtain ⟨hA, hB, hr, hH, _⟩ := id hctrl
  obtain ⟨t, ht, ht', heq, hs, hb, _, _, hl⟩ := ula_root_optimal_step A B r H ε hA hB hr hH he heA
  exact ⟨t, ht, ht', heq, hs, hb, hctrl.iteration hs (min_le_left _ _) hb, hl⟩

/-- Rounding and the small-error simplification with no common scale envelope. -/
theorem root_count_bound (hA : 0 < A) (hB : 0 < B) (hr : 0 < r) (hH : 0 < H)
    (he : 0 < ε) (he₁ : ε ≤ 1) :
    let h := min H (ε / (2 * B))
    (rootCount A B r ε h : ℝ) ≤ rootCountFactor A B r H * (1 + Real.log (1 / ε)) / ε := by
  intro h
  let D := max (1 / H) (2 * B)
  let K := max 1 (Real.log (2 * A))
  let W := (1 + Real.log (1 / ε)) / ε
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div he).mpr he₁)
  have hw : 1 ≤ W := (one_le_div he).mpr (by linarith)
  have hD : 0 < D := (by positivity : 0 < 2 * B).trans_le (le_max_right _ _)
  have hK : 1 ≤ K := le_max_left _ _
  have hK' := zero_lt_one.trans_le hK
  have hw' := zero_lt_one.trans_le hw
  have hh : 0 < h := lt_min hH (by positivity)
  have hsmall : B * h ≤ ε / 2 := by
    have hh' : h ≤ ε / (2 * B) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity)).mp hh']
  have hlog : Real.log (A / (ε - B * h)) ≤ K * (1 + Real.log (1 / ε)) := by
    calc
      _ ≤ Real.log (2 * A * (1 / ε)) := by
        rw [show 2 * A * (1 / ε) = A / (ε / 2) by ring]
        exact Real.log_le_log (div_pos hA (by linarith))
          (div_le_div_of_nonneg_left hA.le (by positivity) (by linarith))
      _ ≤ _ := by
        rw [Real.log_mul (by positivity) (by positivity)]
        linarith only [show Real.log (2 * A) ≤ K from le_max_right _ _,
          mul_le_mul_of_nonneg_right hK hl]
  have hmin : ε / D ≤ h := by
    refine le_min ?_ (div_le_div_of_nonneg_left he.le (by positivity) (le_max_right _ _))
    have ht : 1 / H ≤ D := le_max_left _ _
    exact (div_le_iff₀ hD).mpr (he₁.trans (by simpa [mul_comm] using (div_le_iff₀ hH).mp ht))
  have hbound : rootClock A B r ε h ≤ D * K / r * W := by
    unfold rootClock
    calc
      _ ≤ K * (1 + Real.log (1 / ε)) / (r * (ε / D)) := by
        apply div_le_div₀ _ hlog (by positivity) (by gcongr)
        exact mul_nonneg hK'.le (by linarith)
      _ = _ := by unfold W; field_simp
  calc
    _ ≤ (⌈D * K / r * W⌉₊ : ℝ) := Nat.cast_le.mpr (Nat.ceil_mono hbound)
    _ ≤ D * K / r * W + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ D * K / r * W + W := by gcongr
    _ = _ := by unfold rootCountFactor W K D; ring

end ULA.Convex
