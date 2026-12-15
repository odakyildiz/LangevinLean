import UnadjustedLangevin.Convex.ColdJoint
import UnadjustedLangevin.Convex.RootLowerBenchmark

set_option linter.style.header false

/-! # Uniform quarter coefficient from the joint lower bound

With the fixed offset 0.56, a single test of the mean and second moment
suffices for a quarter coefficient over the full range up to 0.01.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

private lemma quarter_log_window {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 0.01) :
    5.6 ≤ 1 + Real.log (1 / ε) ∧ ε * (1 + Real.log (1 / ε)) ≤ 0.0561 := by
  have hm := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 0.01)
    (one_div_le_one_div_of_le he hu)
  refine ⟨by linarith only [hm, root_numerical_log.2.1], ?_⟩
  have hc := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 0.01 / ε)
  rw [Real.log_div (by norm_num) he.ne'] at hc
  have hk := root_numerical_log.2.2
  rw [one_div, Real.log_inv] at hk ⊢
  have hc' := mul_le_mul_of_nonneg_left hc he.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ he.ne'] at hc'
  linarith only [hc', mul_le_mul_of_nonneg_left hk he.le, hu]

private lemma quarter_log_step {h : ℝ} (hh : 0 < h) (hc : h ≤ 0.04) :
    -Real.log (1 - h) ≤ h + 0.55 * h ^ 2 := by
  have ht := (abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (x := h) (by rw [abs_of_pos hh]; linarith only [hc]) 2)).1
  rw [abs_of_pos hh] at ht
  norm_num [Finset.sum_range_succ] at ht
  have hr : h ^ 3 / (1 - h) ≤ 0.05 * h ^ 2 := by
    rw [div_le_iff₀ (by linarith only [hc])]
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg h), sq_nonneg h]
  linarith only [ht, hr]

private lemma quarter_exp : Real.exp 1.125 ≤ 1 / 0.32 := by
  rw [show (1.125 : ℝ) = 1 + 0.125 by norm_num, Real.exp_add]
  exact (mul_le_mul Real.exp_one_lt_d9.le
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
    (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

private lemma quarter_power {ε h : ℝ} {n : ℕ} (he : 0 < ε) (hu : ε ≤ 0.01)
    (hh : 0 < h) (hc : h ≤ 4 * ε)
    (hn : (n : ℝ) < 0.25 * (1 + Real.log (1 / ε)) / ε) :
    0.32 * (ε + 5.6 * (ε - h / 4)) ≤ (1 - h) ^ n := by
  let ℓ := 1 + Real.log (1 / ε)
  have hl : 5.6 ≤ ℓ := (quarter_log_window he hu).1
  have hk : ε * ℓ ≤ 0.0561 := (quarter_log_window he hu).2
  have ha : h ≤ 0.04 := by linarith only [hc, hu]
  have heq : (n : ℝ) * ε ≤ 0.25 * ℓ := ((lt_div_iff₀ he).mp hn).le
  have ht : ℓ * h ^ 2 ≤ 16 * 0.0561 * ε := by
    have ht₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hc 2)
      (show 0 ≤ ℓ by linarith only [hl])
    linarith only [ht₁, mul_le_mul_of_nonneg_right hk he.le]
  have hlog : ε * ((n : ℝ) * Real.log (1 - h)) ≥ -ℓ * h / 4 - 0.125 * ε := by
    have ht₁ := mul_le_mul_of_nonneg_left (quarter_log_step hh ha)
      (show 0 ≤ (n : ℝ) * ε by positivity)
    have ht₂ := mul_le_mul_of_nonneg_right heq
      (show 0 ≤ h + 0.55 * h ^ 2 by positivity)
    linarith only [ht₁, ht₂, ht, he]
  have hpow : 0 < (1 - h) ^ n := pow_pos (by linarith only [ha]) _
  have hexp := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (Real.log ((1 - h) ^ n) - Real.log ε + 1.125)) he.le
  rw [Real.exp_add, Real.exp_sub, Real.exp_log hpow, Real.exp_log he, ← mul_assoc,
    mul_div_cancel₀ _ he.ne', Real.log_pow] at hexp
  have hlow := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ ε - h / 4 by linarith only [hc])
  have hhigh := mul_le_mul_of_nonneg_left quarter_exp hpow.le
  unfold ℓ at hlow hlog
  rw [one_div, Real.log_inv] at hlow hlog
  linarith only [hlow, hlog, hexp, hhigh]

private lemma quarter_obstruction {ε h q : ℝ} (he : 0 < ε) (hu : ε ≤ 0.01)
    (hh : 0 < h) (hc : h ≤ 4 * ε) (hq : 0 ≤ q) (hm : q ≤ ε)
    (hl : 0.32 * (ε + 5.6 * (ε - h / 4)) ≤ q)
    (hj : (1 - h / 2) * q ^ 2 + (1 - q ^ 2) ≤
      (1 - h / 2) * (1 + ε ^ 2 + 2 * 0.56 * (0 - q) +
        2 * ε * Real.sqrt (1 + 0.56 ^ 2))) : False := by
  have hw : Real.sqrt (1 + 0.56 ^ 2) ≤ 1.15 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq : q ^ 2 ≤ 0.0001 :=
    (pow_le_pow_left₀ hq (hm.trans hu) 2).trans (by norm_num)
  let p := ε ^ 2 - 2 * 0.56 * q + 2 * ε * Real.sqrt (1 + 0.56 ^ 2)
  have hp : h * (1 - q ^ 2) ≤ (2 - h) * p := by
    unfold p
    linarith only [hj]
  have hp' : 0 ≤ p := nonneg_of_mul_nonneg_right
    ((mul_nonneg hh.le (by linarith only [hsq])).trans hp)
    (by linarith only [hc, hu])
  have hstep := hp.trans (mul_le_mul_of_nonneg_right
    (show 2 - h ≤ 2 by linarith only [hh]) hp')
  unfold p at hstep
  linarith only [hstep, hl, he, hc, mul_le_mul_of_nonneg_left hu he.le,
    mul_le_mul_of_nonneg_left hw he.le, mul_le_mul_of_nonneg_left hsq hh.le]

local notation "E" => EuclideanSpace ℝ (Fin 1)

/-- The general joint test gives a uniform coefficient of one quarter
for unit scale and displacement throughout the interval up to 0.01. -/
theorem unit_flat_quarter (c x : E) (hx : ‖x - c‖ = 1) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 0.01 →
      0.25 * (1 + Real.log (1 / ε)) / ε ≤
        (coldUlaOptimalCount (displacedFlatPotential 1 c) x ε : ℝ) := by
  intro ε he hu
  obtain ⟨hc, hd, hl, hz, hm, hg⟩ := displaced_flat_data (α := 1) ⟨zero_lt_one, le_rfl⟩ c
  let n := coldUlaOptimalCount (displacedFlatPotential 1 c) x ε
  obtain ⟨h, hh, hacc⟩ := (coldUlaOptimalCount_isLeast 1 _ 1 (by norm_num)
    hc hd hl hz x he).1
  obtain ⟨hR, hm'⟩ := unit_flat_scale c
  have hw := (convex_ula_cold_window _ 1 (by norm_num) hc hd hl hz c hm x).2.2.2.2
  simp only [finrank_euclideanSpace_fin, Nat.cast_one, NNReal.coe_one, hR] at hw
  have hcap : h ≤ 4 * ε := by
    have hhb := (hw ε he (hu.trans (by norm_num [coldWindow, coldStepSlope])) h hh n hacc).1
    norm_num [coldStepSlope] at hhb ⊢
    exact hhb
  have hstep : h * ((1 : ℝ≥0) : ℝ) ≤ 1 := by norm_num; linarith only [hcap, hu]
  have hcrit : gradient (displacedFlatPotential 1 c) c = 0 := by simp [hg]
  have hres : ∀ z, ‖gradient (displacedFlatPotential 1 c) z - ((1 : ℝ≥0) : ℝ) • (z - c)‖ ≤
      0 * ‖z - c‖ := by simp [hg]
  have hmean := convex_ula_cold_mean _ 1 (by norm_num) hc hd hl hz c hcrit x 0 le_rfl
    hres hh hstep he n (hacc n le_rfl)
  have hj := convex_ula_cold_joint _ 1 (by norm_num) hc hd hl hz c hcrit x 0 le_rfl
    hres hh hstep he n (hacc n le_rfl) 0.56 (by norm_num)
  simp only [finrank_euclideanSpace_fin, Nat.cast_one, NNReal.coe_one, hR, hm', hx,
    mul_one, one_mul, zero_mul, mul_zero, add_zero, one_pow, div_one] at hmean hj
  by_contra! hn
  exact quarter_obstruction he hu hh hcap
    (pow_nonneg (by linarith only [hcap, hu]) n) hmean (quarter_power he hu hh hcap hn) hj

end ULA.Convex
