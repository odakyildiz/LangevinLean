import UnadjustedLangevin.Convex.IterationComplexity

set_option linter.style.header false

/-! # Step size and iteration count for smoothing on a ball

There are m ULA updates per unit-time block, B blocks per smoothing period,
and j smoothing periods. We account for all three integer ceilings.
-/

noncomputable section

namespace ULA.Convex

private lemma period_product_le {P w : ℝ} (hP : 1 ≤ P) (hw : 1 ≤ w) :
    let R := P ^ 2 * w
    let B := ⌈16 * R ^ 2⌉₊
    let j := ⌈320 * w⌉₊
    ((B * j : ℕ) : ℝ) ≤ 5457 * P ^ 4 * w ^ 3 := by
  intro R B j
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP) hw
  have hB : (B : ℝ) ≤ 17 * R ^ 2 := by
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ 16 * R ^ 2)).le.trans
    linarith only [one_le_pow₀ hR (n := 2)]
  have hj : (j : ℝ) ≤ 321 * w := by
    apply (Nat.ceil_lt_add_one (by linarith : 0 ≤ 320 * w)).le.trans
    linarith only [hw]
  rw [Nat.cast_mul]
  calc
    _ ≤ 17 * R ^ 2 * (321 * w) := by gcongr
    _ = _ := by unfold R; ring

private lemma period_bias_le {P w ε b : ℝ} (hP : 10000 ≤ P)
    (hw : 1 ≤ w) (hε : 0 < ε) (hb : b ≤ 5457 * P ^ 4 * w ^ 3) :
    b * (P ^ 10 * (ε / (P ^ 18 * w ^ 3))) ≤ ε / 2 := by
  have hP₁ : 1 ≤ P := by linarith
  have hP₀ : 0 < P := by linarith
  have hw₀ : 0 < w := by linarith
  have h4 : 2 * 5457 ≤ P ^ 4 :=
    le_trans (by nlinarith only [hP] : 2 * 5457 ≤ P ^ 2) (pow_le_pow_right₀ hP₁ (by decide))
  calc
    _ ≤ 5457 * P ^ 4 * w ^ 3 * (P ^ 10 * (ε / (P ^ 18 * w ^ 3))) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = (5457 * ε) / P ^ 4 := by field_simp
    _ ≤ ε / 2 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
      linarith only [mul_le_mul_of_nonneg_left h4 hε.le]

private lemma period_count_le {P ε w m b : ℝ} (hP : 10000 ≤ P)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hw : 1 ≤ w) (hw' : w = Real.log (P / ε))
    (hm : m * (ε / (P ^ 18 * w ^ 3)) ≤ 2)
    (hb₀ : 0 ≤ b) (hb : b ≤ 5457 * P ^ 4 * w ^ 3) :
    m * b ≤ P ^ 30 * (1 + Real.log (1 / ε)) ^ 6 / ε := by
  have hP₀ : 0 < P := by linarith
  have hw₀ : 0 < w := by linarith
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε₁)
  have hfrac : w ≤ P * (1 + Real.log (1 / ε)) := by
    rw [hw', div_eq_mul_one_div, Real.log_mul hP₀.ne' (by positivity)]
    nlinarith only [Real.log_le_self hP₀.le, hP, hlog]
  have hm' : m ≤ 2 * (P ^ 18 * w ^ 3) / ε := by
    rw [← mul_div_assoc] at hm
    exact (le_div_iff₀ hε).2 ((div_le_iff₀ (by positivity : 0 < P ^ 18 * w ^ 3)).1 hm)
  have hcoeff : (10914 : ℝ) ≤ P ^ 2 := by nlinarith
  calc
    _ ≤ 2 * (P ^ 18 * w ^ 3) / ε * (5457 * P ^ 4 * w ^ 3) :=
      mul_le_mul hm' hb hb₀ (by positivity)
    _ = 10914 * P ^ 22 * w ^ 6 / ε := by ring
    _ ≤ P ^ 2 * P ^ 22 * (P * (1 + Real.log (1 / ε))) ^ 6 / ε := by gcongr
    _ = _ := by ring

/-- A single step size respects the stability ceiling and the accumulated
quadrature error. The total number of updates is first order in 1/ε up to
logarithms and is polynomial in the scale P. -/
theorem single_exp_count (P ε w : ℝ) (hP : 10000 ≤ P) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hw : 1 ≤ w) (hw' : w = Real.log (P / ε)) :
    let R := P ^ 2 * w
    let h := ε / (P ^ 18 * w ^ 3)
    let m := convexUlaBlockLength h
    let B := ⌈16 * R ^ 2⌉₊
    let j := ⌈320 * w⌉₊
    0 < h ∧ h ≤ 1 / 2 ∧ h * P ≤ 1 / 2 ∧ 0 < m * B ∧
      16 * R ^ 2 ≤ ((m * B : ℕ) : ℝ) * h ∧
      ((B * j : ℕ) : ℝ) * (P ^ 10 * h) ≤ ε / 2 ∧
      (m * B) * j ≤ ⌈P ^ 30 * (1 + Real.log (1 / ε)) ^ 6 / ε⌉₊ := by
  intro R h m B j
  have hP₁ : 1 ≤ P := by linarith
  have hP₀ : 0 < P := by linarith
  have hw₀ : 0 < w := by linarith
  have hh : 0 < h := by unfold h; positivity
  have hstep : h * P ≤ 1 / 2 := by
    unfold h
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    calc
      _ ≤ 1 * P * 2 := by gcongr
      _ ≤ P ^ 2 := by nlinarith only [hP]
      _ ≤ P ^ 18 := pow_le_pow_right₀ hP₁ (by decide)
      _ ≤ 1 * (P ^ 18 * w ^ 3) := by
        rw [one_mul]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw)
  have hhalf : h ≤ 1 / 2 := (le_mul_of_one_le_right hh.le hP₁).trans hstep
  obtain ⟨hm₀, hm₁, hm₂⟩ := convex_ula_block_length_bounds hh (by linarith)
  have hB : 0 < B := Nat.ceil_pos.mpr (by unfold R; positivity)
  have hBj : ((B * j : ℕ) : ℝ) ≤ 5457 * P ^ 4 * w ^ 3 := period_product_le hP₁ hw
  refine ⟨hh, hhalf, hstep, Nat.mul_pos hm₀ hB, ?_,
    period_bias_le hP hw hε hBj, ?_⟩
  · rw [Nat.cast_mul, mul_right_comm]
    exact (Nat.le_ceil _).trans (le_mul_of_one_le_left (by positivity) hm₁)
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.mul_assoc, Nat.cast_mul]
    exact (period_count_le hP hε hε₁ hw hw' hm₂ (by positivity) hBj).trans (Nat.le_ceil _)

/-- The local mixing error is within half the tolerance if the tails are
bounded by exp(-40w) at the chosen scale R. -/
theorem single_exp_mixing_error (P ε w : ℝ) (hP : 10000 ≤ P) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hw : 1 ≤ w) (hw' : w = Real.log (P / ε)) :
    let R := P ^ 2 * w
    let j := ⌈320 * w⌉₊
    let b := Real.exp (-40 * w)
    Real.sqrt (4 * (R ^ 2 * ((7 / 8) ^ j + 16 * b) + b)) ≤ ε / 2 := by
  intro R j b
  have hP₀ : 0 < P := by linarith
  have hw₀ : 0 < w := by linarith
  have hE : Real.exp w = P / ε := by rw [hw', Real.exp_log (by positivity)]
  have hPe : P ≤ Real.exp w := hE.symm ▸ le_div_self hP₀.le hε hε₁
  have hwe : w ≤ Real.exp w := by linarith only [Real.add_one_le_exp w]
  have hR : R ^ 2 ≤ Real.exp (6 * w) := by
    calc
      _ ≤ (Real.exp w ^ 2 * Real.exp w) ^ 2 := by unfold R; gcongr
      _ = Real.exp w ^ 6 := by ring
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hj : (7 / 8 : ℝ) ^ j ≤ Real.exp (-40 * w) := by
    have h : 7 / 8 ≤ Real.exp (-1 / 8) := by linarith only [Real.add_one_le_exp (-1 / 8)]
    apply (pow_le_pow_left₀ (by norm_num) h j).trans
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hj₁ : 320 * w ≤ (j : ℝ) := Nat.le_ceil _
    linarith only [hj₁, hw]
  have hb₁ : Real.exp (-40 * w) ≤ Real.exp (-2 * w) := by
    rw [Real.exp_le_exp]; linarith
  have ht : (7 / 8 : ℝ) ^ j + 16 * b ≤ 17 * Real.exp (-40 * w) :=
    by unfold b; linarith only [hj]
  have hu : R ^ 2 * ((7 / 8 : ℝ) ^ j + 16 * b) ≤ 17 * Real.exp (-2 * w) := by
    calc
      _ ≤ R ^ 2 * (17 * Real.exp (-40 * w)) := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
      _ ≤ Real.exp (6 * w) * (17 * Real.exp (-40 * w)) := by gcongr
      _ = 17 * Real.exp (6 * w + -40 * w) := by rw [Real.exp_add]; ring
      _ ≤ _ := by gcongr; linarith
  have he₂ : Real.exp (-2 * w) = (ε / P) ^ 2 := by
    rw [show -2 * w = -(2 * w) by ring, Real.exp_neg, two_mul, Real.exp_add, hE]
    field_simp
  apply (Real.sqrt_le_left (by positivity)).2
  calc
    _ ≤ 72 * Real.exp (-2 * w) := by linarith only [hu, show b ≤ Real.exp (-2 * w) from hb₁]
    _ = 72 * ε ^ 2 / P ^ 2 := by rw [he₂]; ring
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : 0 < P ^ 2)).2
      have h : (288 : ℝ) ≤ P ^ 2 := by nlinarith only [hP]
      linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ε)]

end ULA.Convex
