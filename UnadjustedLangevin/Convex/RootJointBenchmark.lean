import UnadjustedLangevin.Convex.ColdJoint
import UnadjustedLangevin.Convex.RootLowerBenchmark
import UnadjustedLangevin.Convex.RootGaussianCheck

set_option linter.style.header false

/-! # A sharp benchmark lower bound from the general joint test

The proof uses the general moment inequality with an offset of 394/919
and an affine lower bound on a scalar power. It uses no Gaussian formula
for either the cold iterate or its transport distance.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

private lemma unit_joint_obstruction {h q : ℝ} (hh : 0 < h) (hc : h ≤ 0.04)
    (hq : 0 ≤ q) (hu : q ≤ 0.01) (hl : 0.02614 - 0.609 * h ≤ q)
    (hj : (1 - h / 2) * q ^ 2 + (1 - q ^ 2) ≤
      (1 - h / 2) * (1 + 0.01 ^ 2 + 2 * (394 / 919) * (0 - q) +
        2 * 0.01 * Real.sqrt (1 + (394 / 919) ^ 2))) : False := by
  have hw : Real.sqrt (1 + (394 / 919) ^ 2) ≤ 1000 / 919 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs : h * (1 - q ^ 2) ≥ (2 - h) * (0.518 * h - 0.00033) := by
    have hsq := pow_le_pow_left₀ hq hu 2
    linarith only [sq_nonneg (h - 0.035), hc, mul_le_mul_of_nonneg_left hsq hh.le]
  have h₂ : 0 < 2 - h := by linarith only [hc]
  have hsep : 0.394 * q + 0.919 * (0.259 * h - 0.000215) ≤ 0.01 := by
    apply (mul_le_mul_iff_left₀ h₂).mp
    linarith only [hj, hs, mul_le_mul_of_nonneg_left hw h₂.le]
  linarith only [hl, hc, hsep]

local notation "E" => EuclideanSpace ℝ (Fin 1)

/-- The general lower estimates, combined in a single transport inequality,
force at least 150 evaluations at unit displacement and tolerance 0.01. -/
theorem unit_flat_joint_count (c x : E) (hx : ‖x - c‖ = 1) :
    150 ≤ coldUlaOptimalCount (displacedFlatPotential 1 c) x 0.01 := by
  obtain ⟨hc, hd, hl, hz, hm, hg⟩ := displaced_flat_data (α := 1) ⟨zero_lt_one, le_rfl⟩ c
  have he : (0 : ℝ) < 0.01 := by norm_num
  have hleast := coldUlaOptimalCount_isLeast 1 _ 1 (by norm_num) hc hd hl hz x he
  by_contra! hlt
  obtain ⟨h, hh, hacc⟩ := hleast.1
  have hgood : ∀ n ≥ 149, wasserstein2
      ((ulaLawStep (displacedFlatPotential 1 c) h)^[n] (Measure.dirac x))
      (gibbsMeasure (displacedFlatPotential 1 c)) ≤ ENNReal.ofReal 0.01 :=
    fun n hn ↦ hacc n (by omega)
  obtain ⟨hR, hm'⟩ := unit_flat_scale c
  have hw := (convex_ula_cold_window _ 1 (by norm_num) hc hd hl hz c hm x).2.2.2.2
  simp only [finrank_euclideanSpace_fin, Nat.cast_one, NNReal.coe_one, hR] at hw
  have hcap : h ≤ 0.04 := by
    have hhb := (hw 0.01 he (by norm_num [coldWindow, coldStepSlope]) h hh 149 hgood).1
    norm_num [coldStepSlope] at hhb ⊢
    exact hhb
  have hstep : h * ((1 : ℝ≥0) : ℝ) ≤ 1 := by norm_num; linarith only [hcap]
  have hcrit : gradient (displacedFlatPotential 1 c) c = 0 := by simp [hg]
  have hres : ∀ z, ‖gradient (displacedFlatPotential 1 c) z - ((1 : ℝ≥0) : ℝ) • (z - c)‖ ≤
      0 * ‖z - c‖ := by simp [hg]
  have hmean := convex_ula_cold_mean _ 1 (by norm_num) hc hd hl hz c hcrit x 0 le_rfl
    hres hh hstep he 149 (hgood 149 le_rfl)
  have hj := convex_ula_cold_joint _ 1 (by norm_num) hc hd hl hz c hcrit x 0 le_rfl
    hres hh hstep he 149 (hgood 149 le_rfl) (394 / 919) (by norm_num)
  simp only [finrank_euclideanSpace_fin, Nat.cast_one, NNReal.coe_one, hR, hm', hx,
    mul_one, one_mul, zero_mul, mul_zero, add_zero, one_pow, div_one] at hmean hj
  exact unit_joint_obstruction hh hcap
    (pow_nonneg (by linarith only [hcap]) 149) hmean (gaussian_mean_lower hh hcap) hj

end ULA.Convex
