import UnadjustedLangevin.Convex.RootOptimalStep

set_option linter.style.header false

/-! # Exact certificate counts at or above the transient prefactor -/

noncomputable section

namespace ULA.Convex

/-- Above the starting prefactor a positive step certifies every iterate. -/
theorem ula_root_large_step (A B c H ε : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (hH : 0 < H) (hε : A < ε) :
    let s := min H ((ε - A) / B)
    0 < s ∧ s ≤ H ∧ B * s < ε ∧ rootCount A B c ε s = 0 ∧
      ∀ n : ℕ, A * Real.exp (-(c * (n : ℝ) * s)) + B * s ≤ ε := by
  intro s
  have hs : 0 < s := lt_min hH (div_pos (sub_pos.mpr hε) hB)
  have hle : s * B ≤ ε - A := (le_div_iff₀ hB).mp (min_le_right _ _)
  have hb : B * s < ε := by linarith
  have h₀ : rootCount A B c ε s ≤ 0 := by
    apply (rootCount_le_iff hA hc hs hb 0).mpr
    simp only [Nat.cast_zero, mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
    linarith
  exact ⟨hs, min_le_left _ _, hb, Nat.eq_zero_of_le_zero h₀,
    fun n ↦ (rootCount_le_iff hA hc hs hb n).mp (h₀.trans (Nat.zero_le _))⟩

/-- At equality the elapsed-time inequality is strict. Taking the first integer
strictly above B/(cA) works even if the step ceiling is arbitrarily small. -/
theorem ula_root_boundary_step (A B c H : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (hH : 0 < H) :
    let N := ⌊B / (c * A)⌋₊ + 1
    let s := min H ((A - B / (c * (N : ℝ))) / B)
    0 < s ∧ s ≤ H ∧ B * s < A ∧ rootCount A B c A s = N ∧
      (∀ n : ℕ, N ≤ n → A * Real.exp (-(c * (n : ℝ) * s)) + B * s ≤ A) ∧
      (∀ (h : ℝ) (n : ℕ), 0 < h → h ≤ H → A * Real.exp (-(c * (n : ℝ) * h)) + B * h ≤ A →
        N ≤ n) := by
  intro N s
  have lower (h : ℝ) (n : ℕ) (hh : 0 < h)
      (he : A * Real.exp (-(c * (n : ℝ) * h)) + B * h ≤ A) : N ≤ n := by
    have hn : n ≠ 0 := by
      rintro rfl
      simp at he
      linarith only [he, mul_pos hB hh]
    have ht : 0 < c * (n : ℝ) * h := by positivity
    have hl := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne')) hA
    apply Nat.succ_le_of_lt
    apply (Nat.floor_lt (by positivity)).mpr
    apply (div_lt_iff₀ (by positivity)).mpr
    apply (mul_lt_mul_iff_left₀ hh).mp
    linarith only [he, hl]
  have hN : 0 < (N : ℝ) := by unfold N; positivity
  have hN' : B / (c * A) < (N : ℝ) := Nat.lt_of_floor_lt (Nat.lt_succ_self _)
  have hsmall : B / (c * (N : ℝ)) < A := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ (by positivity)).mp hN']
  have hs : 0 < s := lt_min hH (div_pos (sub_pos.mpr hsmall) hB)
  have hle : s * B ≤ A - B / (c * (N : ℝ)) := (le_div_iff₀ hB).mp (min_le_right _ _)
  have hm : B / (c * (N : ℝ)) ≤ A - B * s := by linarith only [hle]
  have hb : B * s < A := sub_pos.mp (lt_of_lt_of_le (by positivity) hm)
  have hupper : rootCount A B c A s ≤ N := by
    apply (rootCount_le_iff hA hc hs hb N).mpr
    rw [Real.exp_neg, ← div_eq_mul_inv, ← le_sub_iff_add_le, div_le_iff₀ (Real.exp_pos _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sub_pos.mpr hb).le)
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hm) hs.le]
  have hbest := lower s _ hs ((rootCount_le_iff hA hc hs hb _).mp le_rfl)
  exact ⟨hs, min_le_left _ _, hb, le_antisymm hupper hbest,
    fun n hn ↦ (rootCount_le_iff hA hc hs hb n).mp (hupper.trans hn),
    fun h n hh _ ↦ lower h n hh⟩

end ULA.Convex
