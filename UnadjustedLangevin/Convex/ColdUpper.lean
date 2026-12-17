import UnadjustedLangevin.Convex.ColdMatching

set_option linter.style.header false

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

/-- The normalized count on a full tolerance interval. The bias share θ can
be chosen at the right endpoint, including a ceiling on the step. -/
def coldUpper (A B r H e θ : ℝ) : ℝ :=
  let l := 1 + Real.log (1 / e)
  let D := max (e / H) (B / θ)
  let k := max 1 (Real.log (A / ((1 - θ) * e)) / l)
  e / l + D * k / r

variable {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
  {A B r H e θ ε : ℝ}

/-- A single normalized upper coefficient for every tolerance up to e. -/
theorem RootControl.uniform (ctrl : RootControl U x A B r H)
    (he : 0 < e) (he₁ : e ≤ 1) (ht : 0 < θ) (ht₁ : θ < 1) :
    0 < coldUpper A B r H e θ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ e →
      ∃ n ∈ coldUlaCounts U x ε, (n : ℝ) ≤ coldUpper A B r H e θ *
        (1 + Real.log (1 / ε)) / ε := by
  obtain ⟨hA, hB, hr, hH, _⟩ := id ctrl
  let l (v : ℝ) := 1 + Real.log (1 / v)
  let D := max (e / H) (B / θ)
  let k := max 1 (Real.log (A / ((1 - θ) * e)) / l e)
  have hD : 0 < D := lt_of_lt_of_le (by positivity : 0 < e / H) (le_max_left _ _)
  have hk : 1 ≤ k := le_max_left _ _
  have hk₀ := zero_lt_one.trans_le hk
  have hl : 0 < l e := add_pos_of_pos_of_nonneg zero_lt_one
    (Real.log_nonneg ((one_le_div he).mpr he₁))
  change 0 < e / l e + D * k / r ∧ _
  refine ⟨by positivity, ?_⟩
  intro ε hε hεe
  let h := ε / D
  have hh : 0 < h := by unfold h; positivity
  have hcap : h ≤ H := by
    apply (div_le_iff₀ hD).mpr
    have h₁ : e / H ≤ D := le_max_left _ _
    exact hεe.trans (by rw [mul_comm]; exact (div_le_iff₀ hH).mp h₁)
  have hb : B * h ≤ θ * ε := by
    have h₂ : B / θ ≤ D := le_max_right _ _
    unfold h
    rw [← mul_div_assoc, div_le_iff₀ hD]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp h₂) hε.le]
  have hbe := hb.trans_lt (mul_lt_of_lt_one_left hε ht₁)
  have hl' : l e ≤ l ε := add_le_add le_rfl (Real.log_le_log (by positivity)
    (one_div_le_one_div_of_le hε hεe))
  have hlε := hl.trans_le hl'
  have hθ := sub_pos.mpr ht₁
  have hlog : Real.log (A / (ε - B * h)) ≤ k * l ε := by
    calc
      _ ≤ Real.log (A / ((1 - θ) * ε)) :=
        Real.log_le_log (by exact div_pos hA (sub_pos.mpr hbe))
          (div_le_div_of_nonneg_left hA.le (by positivity) (by linarith))
      _ = Real.log (A / ((1 - θ) * e)) + (l ε - l e) := by
        unfold l
        rw [Real.log_div hA.ne' (by positivity), Real.log_div hA.ne' (by positivity),
          Real.log_mul hθ.ne' hε.ne', Real.log_mul hθ.ne' he.ne',
          Real.log_div one_ne_zero hε.ne', Real.log_div one_ne_zero he.ne']
        ring
      _ ≤ _ := by
        have h₀ : Real.log (A / ((1 - θ) * e)) / l e ≤ k := le_max_right _ _
        linarith only [(div_le_iff₀ hl).mp h₀,
          mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hl')]
  refine ⟨rootCount A B r ε h, ⟨h, hh, ctrl.iteration hh hcap hbe⟩, ?_⟩
  have hclock : rootClock A B r ε h ≤ D * k / r * l ε / ε := by
    unfold rootClock
    refine (div_le_div_of_nonneg_right hlog (by positivity : 0 ≤ r * h)).trans_eq ?_
    unfold h
    field_simp
  have hone : 1 ≤ e / l e * l ε / ε := by
    rw [one_le_div hε, div_mul_eq_mul_div, le_div_iff₀ hl]
    exact mul_le_mul hεe hl' hl.le he.le
  calc
    _ ≤ (⌈D * k / r * l ε / ε⌉₊ : ℝ) := Nat.cast_le.mpr (Nat.ceil_mono hclock)
    _ ≤ D * k / r * l ε / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ D * k / r * l ε / ε + e / l e * l ε / ε := by gcongr
    _ = _ := by unfold coldUpper; dsimp only [D, k, l]; ring

end ULA.Convex
