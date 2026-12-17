import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

/-! # Scalar conversion of a geometric lower bound to log(1/ε) elapsed time

Choosing the radius proportional to q^j absorbs the spatial error. Both
remaining errors are bounded by √ε times a geometric factor in j. -/

noncomputable section

namespace ULA.Convex

private theorem cold_linear_error {D K M ε h : ℝ} (j : ℕ)
    (hD : 0 < D) (hK : 0 < K) (hM : 1 ≤ M) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hh : h ≤ D * ε) :
    M * ε + (3 * (j : ℝ) + 10) * (K * Real.sqrt h * M ^ 2) ≤
      (1 + 10 * K * Real.sqrt D) * (13/10 : ℝ) ^ j * Real.sqrt ε * M ^ 2 := by
  have hs : Real.sqrt h ≤ Real.sqrt D * Real.sqrt ε := by
    rw [← Real.sqrt_mul hD.le]
    exact Real.sqrt_le_sqrt hh
  have hj := one_add_mul_le_pow (show (-2:ℝ) ≤ 3/10 by norm_num) j
  rw [show (1:ℝ) + 3 / 10 = 13 / 10 by norm_num] at hj
  have hpow : (1 : ℝ) ≤ (13/10) ^ j := one_le_pow₀ (by norm_num)
  have he : ε ≤ Real.sqrt ε := (Real.le_sqrt hε.le hε.le).mpr (by nlinarith)
  have hm : M * ε ≤ (13/10 : ℝ) ^ j * Real.sqrt ε * M ^ 2 := calc
    _ = 1 * ε * M := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul hpow he hε.le (by positivity))
      (by nlinarith : M ≤ M ^ 2) (by linarith) (by positivity)
  have hj' : 3 * (j : ℝ) + 10 ≤ 10 * (13/10) ^ j := by linarith
  have ht := mul_le_mul hj'
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hK.le) (sq_nonneg M))
    (by positivity) (by positivity)
  apply (add_le_add hm ht).trans_eq
  ring

theorem cold_linear_power (p : ℕ) {q A D K J b ε h : ℝ} (j : ℕ)
    (hp : 0 < q) (hq : q ≤ 1) (hA : 1 ≤ A) (hD : 0 < D) (hJ : 0 < J) (hK : 0 < K)
    (hb : 0 < b) (hb₁ : b ≤ 1) (hbK : b ≤ 1 / (16 * K))
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hh : h ≤ D * ε)
    (hl : q ^ j / 8 ≤ K * (b * q ^ j) + (A / (b * q ^ j) ^ p) * ε +
      (3 * (j : ℝ) + 10) * (J * Real.sqrt h * (A / (b * q ^ j) ^ p) ^ 2)) :
    1 ≤ (16 * (1 + 10 * J * Real.sqrt D) * (A / b ^ p) ^ 2) *
      ((13/10) / q ^ (2 * p + 1)) ^ j * Real.sqrt ε := by
  have hbp : b * q ^ j ≤ 1 := (mul_le_of_le_one_right hb.le (pow_le_one₀ hp.le hq)).trans hb₁
  have hM : 1 ≤ A / (b * q ^ j) ^ p :=
    (one_le_div (by positivity)).mpr ((pow_le_one₀ (by positivity) hbp).trans hA)
  have hk : K * (b * q ^ j) ≤ q ^ j / 16 := by
    have hkb := (le_div_iff₀ (by positivity : 0 < 16 * K)).mp hbK
    linarith only [mul_le_mul_of_nonneg_right hkb (pow_nonneg hp.le j)]
  have hmain : q ^ j ≤ 16 * ((1 + 10 * J * Real.sqrt D) * (13/10 : ℝ) ^ j *
      Real.sqrt ε * (A / (b * q ^ j) ^ p) ^ 2) := by
    linarith only [hl, hk, cold_linear_error j hD hJ hM hε hε₁ hh]
  apply (one_le_div (pow_pos hp j)).mpr hmain |>.trans_eq
  rw [div_pow (13/10 : ℝ), mul_pow b, ← pow_mul q, ← pow_mul q]
  ring

private theorem cold_log_power (p : ℕ) {q A D K b ε h : ℝ} (j : ℕ)
    (hp : 0 < q) (hq : q ≤ 1) (hA : 1 ≤ A) (hD : 0 < D) (hK : 0 < K)
    (hb : 0 < b) (hb₁ : b ≤ 1) (hbK : b ≤ 1 / (16 * K))
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hh : h ≤ D * ε)
    (hl : q ^ j / 8 ≤ K * (b * q ^ j) + (A / (b * q ^ j) ^ p) * ε +
      (3 * (j : ℝ) + 10) * (K * Real.sqrt h * (A / (b * q ^ j) ^ p) ^ 2)) :
    1 ≤ (16 * (1 + 10 * K * Real.sqrt D) * (A / b ^ p) ^ 2) *
      (2 / q ^ (2 * p + 1)) ^ j * Real.sqrt ε := by
  apply (cold_linear_power p j hp hq hA hD hK hK hb hb₁ hbK hε hε₁ hh hl).trans
  have hA₀ := zero_lt_one.trans_le hA
  gcongr
  norm_num

private theorem cold_log_absorb {C B ε : ℝ} (j : ℕ) (hC : 0 < C) (hB : 1 < B)
    (hε : 0 < ε) (hsmall : ε ≤ Real.exp (-(2 + 4 * Real.log C)))
    (hpow : 1 ≤ C * B ^ j * Real.sqrt ε) :
    1 + Real.log (1 / ε) ≤ 4 * (j : ℝ) * Real.log B := by
  have hB₀ : 0 < B := by linarith
  have hl := Real.log_le_log hε hsmall
  rw [Real.log_exp] at hl
  have hsq : 1 / ε ≤ (C * B ^ j) ^ 2 := by
    apply (div_le_iff₀ hε).mpr
    have hs := pow_le_pow_left₀ zero_le_one hpow 2
    rw [one_pow, mul_pow, Real.sq_sqrt hε.le] at hs
    exact hs
  have hu := Real.log_le_log (by positivity) hsq
  rw [Real.log_pow, Real.log_mul hC.ne' (by positivity), Real.log_pow, Real.log_div
    one_ne_zero hε.ne', Real.log_one] at hu
  rw [Real.log_div one_ne_zero hε.ne', Real.log_one]
  push_cast at hu
  linarith only [hl, hu]

/-- Uniformly in any admissible fixed step, the assumed geometric test bound
forces at least a constant times (1 + log(1/ε)) elapsed time for small ε. -/
theorem cold_log_lower (p : ℕ) (q A D K t s : ℝ)
    (hp : 0 < q) (hq : q ≤ 1) (hA : 1 ≤ A) (hD : 0 < D) (hK : 0 < K)
    (ht : 0 < t) (hs : 0 < s) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ h : ℝ, 0 < h → h ≤ D * ε → ∀ N j : ℕ, (j : ℝ) * t ≤ (N : ℝ) * h →
      (∀ r : ℝ, 0 < r → r ≤ s → q ^ j / 8 ≤ K * r + (A / r ^ p) * ε +
        (3 * (j : ℝ) + 10) * (K * Real.sqrt h * (A / r ^ p) ^ 2)) →
      c * (1 + Real.log (1 / ε)) ≤ (N : ℝ) * h := by
  let b := min s (min 1 (1 / (16 * K)))
  have hb : 0 < b := by unfold b; positivity
  have hb₁ : b ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hbK : b ≤ 1 / (16 * K) := (min_le_right _ _).trans (min_le_right _ _)
  let B := 2 / q ^ (2 * p + 1)
  let C := 16 * (1 + 10 * K * Real.sqrt D) * (A / b ^ p) ^ 2
  have hB : 1 < B := (one_lt_div (by positivity)).mpr
    ((pow_le_one₀ hp.le hq).trans_lt (by norm_num))
  have hlog := Real.log_pos hB
  have hC : 0 < C := by
    have hA₀ : 0 < A := by linarith
    unfold C
    positivity
  let c := t / (4 * Real.log B)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, min 1 (Real.exp (-(2 + 4 * Real.log C))), hc, by positivity, min_le_left _ _, ?_⟩
  intro ε hε hsε h _ hh N j hn htest
  obtain ⟨hε₁, hsmall⟩ := le_min_iff.mp hsε
  have hr : b * q ^ j ≤ s :=
    (mul_le_of_le_one_right hb.le (pow_le_one₀ hp.le hq)).trans (min_le_left _ _)
  have hpow : 1 ≤ C * B ^ j * Real.sqrt ε :=
    cold_log_power p j hp hq hA hD hK hb hb₁ hbK hε hε₁ hh (htest _ (by positivity) hr)
  have hl := cold_log_absorb j hC hB hε hsmall hpow
  calc
    _ ≤ c * (4 * (j : ℝ) * Real.log B) := mul_le_mul_of_nonneg_left hl hc.le
    _ = (j : ℝ) * t := by unfold c; field_simp
    _ ≤ _ := hn

end ULA.Convex
