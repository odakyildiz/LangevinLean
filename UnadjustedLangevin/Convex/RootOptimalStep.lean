import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Exact minimization of the two-term error certificate

Choose a fixed step to minimize the sufficient count obtained from the
transient and bias coefficients. The integer optimum follows by rounding
the continuous optimum, including when the step ceiling is active.
-/

noncomputable section

open Set

namespace ULA.Convex

/-- Unrounded count for a specified step and error budget. -/
def rootClock (A B c ε h : ℝ) : ℝ := Real.log (A / (ε - B * h)) / (c * h)

/-- Least natural number certified by the two-term bound for a specified step. -/
def rootCount (A B c ε h : ℝ) : ℕ := ⌈rootClock A B c ε h⌉₊

/-- The ceiling is exact, including the possibility of zero iterations. -/
theorem rootCount_le_iff {A B c ε h : ℝ} (hA : 0 < A) (hc : 0 < c) (hh : 0 < h)
    (hBε : B * h < ε) (n : ℕ) :
    rootCount A B c ε h ≤ n ↔ A * Real.exp (-(c * (n : ℝ) * h)) + B * h ≤ ε := by
  have hr : 0 < ε - B * h := sub_pos.mpr hBε
  rw [rootCount, Nat.ceil_le, rootClock, div_le_iff₀ (mul_pos hc hh),
    Real.log_le_iff_le_exp (div_pos hA hr), div_le_iff₀ hr, ← le_sub_iff_add_le,
    Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  rw [show (n : ℝ) * (c * h) = c * (n : ℝ) * h by ring, mul_comm (Real.exp _)]

private theorem root_ratio (a : ℝ) (ha : 0 < a) :
    ∃ x : ℝ, 1 < x ∧ x - 1 - Real.log x = a := by
  let f (x : ℝ) := x - 1 - Real.log x
  let y := 2 * (1 + a)
  have hy : 1 ≤ y := by unfold y; linarith
  have hy₀ := zero_lt_one.trans_le hy
  have hf : ContinuousOn f (Icc 1 y) := by
    have hl : ContinuousOn Real.log (Icc 1 y) :=
      Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt (zero_lt_one.trans_le hx.1)
    exact (continuousOn_id.sub continuousOn_const).sub hl
  have hlo : f 1 < a := by simpa [f] using ha
  have hhi : a ≤ f y := by
    have hlog := Real.log_le_sub_one_of_pos (half_pos hy₀)
    rw [Real.log_div hy₀.ne' (by norm_num)] at hlog
    have h₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    dsimp only [f, y] at *
    linarith
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hy hf (show a ∈ Icc (f 1) (f y) from ⟨hlo.le, hhi⟩)
  exact ⟨x, lt_of_le_of_ne hx.1 (fun heq ↦ hlo.ne ((congrArg f heq).trans he)), he⟩

private theorem root_stationary_step {A B ε : ℝ} (hA : 0 < A)
    (hB : 0 < B) (hε : 0 < ε) (hεA : ε < A) :
    ∃ t : ℝ, 0 < t ∧ t < ε / B ∧ Real.log (A / (ε - B * t)) = B * t / (ε - B * t) := by
  obtain ⟨x, hx, he⟩ := root_ratio _ (Real.log_pos ((one_lt_div hε).mpr hεA))
  have hx₀ := zero_lt_one.trans hx
  let t := (ε - ε / x) / B
  have ht : 0 < t := div_pos (sub_pos.mpr (div_lt_self hε hx)) hB
  have ht' : t < ε / B := (div_lt_div_iff_of_pos_right hB).mpr
    (sub_lt_self _ (div_pos hε hx₀))
  have hb : B * t = ε - ε / x := mul_div_cancel₀ _ hB.ne'
  refine ⟨t, ht, ht', ?_⟩
  rw [hb, sub_sub_cancel, Real.log_div hA.ne' (div_pos hε hx₀).ne',
    Real.log_div hε.ne' hx₀.ne']
  rw [Real.log_div hA.ne' hε.ne'] at he
  rw [show (ε - ε / x) / (ε / x) = x - 1 by field_simp]
  linarith

-- Supporting line for the numerator of the continuous objective.
private theorem root_tangent {A B ε s h : ℝ} (hA : 0 < A) (hs : B * s < ε) (hh : B * h < ε) :
    Real.log (A / (ε - B * s)) + B * (h - s) / (ε - B * s) ≤
      Real.log (A / (ε - B * h)) := by
  have hs' := sub_pos.mpr hs
  have hh' := sub_pos.mpr hh
  have hlog := Real.log_le_sub_one_of_pos (div_pos hh' hs')
  rw [Real.log_div hh'.ne' hs'.ne'] at hlog
  rw [Real.log_div hA.ne' hs'.ne', Real.log_div hA.ne' hh'.ne']
  have hsum : B * (h - s) / (ε - B * s) + (ε - B * h) / (ε - B * s) = 1 := by
    rw [← add_div, show B * (h - s) + (ε - B * h) = ε - B * s by ring, div_self hs'.ne']
  linarith only [hlog, hsum]

-- The tangent at the clipped step suffices also when the ceiling is active.
private theorem root_clock_optimal {A B c H ε t : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (hH : 0 < H)
    (ht : 0 < t) (ht' : B * t < ε)
    (he : Real.log (A / (ε - B * t)) = B * t / (ε - B * t))
    {h : ℝ} (hh : 0 < h) (hle : h ≤ H) (hh' : B * h < ε) :
    rootClock A B c ε (min H t) ≤ rootClock A B c ε h := by
  let s := min H t
  have hs : 0 < s := lt_min hH ht
  have hst : s ≤ t := min_le_right _ _
  have hbs := mul_le_mul_of_nonneg_left hst hB.le
  have hs' := hbs.trans_lt ht'
  have hl : B * s / (ε - B * s) ≤ Real.log (A / (ε - B * s)) := by
    calc
      _ ≤ B * s / (ε - B * t) := div_le_div_of_nonneg_left (mul_pos hB hs).le
        (sub_pos.mpr ht') (sub_le_sub_left hbs _)
      _ = Real.log (A / (ε - B * t)) + B * (s - t) / (ε - B * t) := by rw [he]; ring
      _ ≤ _ := root_tangent hA ht' hs'
  have hsign : 0 ≤ (s - h) * (Real.log (A / (ε - B * s)) - B * s / (ε - B * s)) := by
    rcases le_total H t with hHt | htH
    · exact mul_nonneg (sub_nonneg.mpr (show h ≤ s by simpa [s, min_eq_left hHt] using hle))
        (sub_nonneg.mpr hl)
    · rw [show s = t from min_eq_right htH, he, sub_self, mul_zero]
  apply (div_le_div_iff₀ (mul_pos hc hs) (mul_pos hc hh)).mpr
  have hlin := mul_le_mul_of_nonneg_left (root_tangent hA hs' hh') hs.le
  have hscaled : h * Real.log (A / (ε - B * s)) ≤ s * Real.log (A / (ε - B * h)) := by
    simp only [div_eq_mul_inv] at hsign hlin ⊢
    linarith only [hsign, hlin]
  linarith only [mul_le_mul_of_nonneg_left hscaled hc.le]

/-- Optimizing the two-term error bound over positive fixed steps. The clipped
solution of the scalar equation minimizes the real clock. Its ceiling is
sufficient and every count satisfying the same certificate is at least as large. -/
theorem ula_root_optimal_step (A B c H ε : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (hH : 0 < H) (hε : 0 < ε) (hεA : ε < A) :
    ∃ t : ℝ, 0 < t ∧ t < ε / B ∧ Real.log (A / (ε - B * t)) = B * t / (ε - B * t) ∧
      let s := min H t
      0 < s ∧ B * s < ε ∧
      (∀ h : ℝ, 0 < h → h ≤ H → B * h < ε → rootClock A B c ε s ≤ rootClock A B c ε h) ∧
      (∀ n : ℕ, rootCount A B c ε s ≤ n → A * Real.exp (-(c * (n : ℝ) * s)) + B * s ≤ ε) ∧
      (∀ (h : ℝ) (n : ℕ), 0 < h → h ≤ H → A * Real.exp (-(c * (n : ℝ) * h)) + B * h ≤ ε →
        rootCount A B c ε s ≤ n) := by
  obtain ⟨t, ht, ht', he⟩ := root_stationary_step hA hB hε hεA
  refine ⟨t, ht, ht', he, ?_⟩
  intro s
  have hb : B * t < ε := by simpa only [mul_comm] using (lt_div_iff₀ hB).mp ht'
  have hs : 0 < s := lt_min hH ht
  have hs' := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right H t) hB.le) hb
  have hopt := fun {h : ℝ} ↦ root_clock_optimal hA hB hc hH ht hb he (h := h)
  refine ⟨hs, hs', fun _ ↦ hopt, fun n ↦ (rootCount_le_iff hA hc hs hs' n).mp, ?_⟩
  intro h n hh hle hcert
  have hh' : B * h < ε :=
    lt_of_lt_of_le (lt_add_of_pos_left _ (mul_pos hA (Real.exp_pos _))) hcert
  exact (Nat.ceil_mono (hopt hh hle hh')).trans ((rootCount_le_iff hA hc hh hh' n).mpr hcert)

end ULA.Convex
