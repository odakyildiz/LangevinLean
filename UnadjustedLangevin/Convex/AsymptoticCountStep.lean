import UnadjustedLangevin.Convex.ColdTheorem

set_option linter.style.header false

/-! # The size of every near-minimizing step under A1 -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ULA.Convex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Every successful step within a fixed factor K of the optimal count
is of order ε. No asymptotic bias or mixing rate is assumed. -/
theorem A1.ula_step_window {U : E → ℝ} (hu : A1 U) (x : E) (K : ℝ) (hK : 0 < K) :
    ∃ c D ε₀ : ℝ, 0 < c ∧ 0 < D ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ h : ℝ, 0 < h → ∀ N : ℕ,
      (∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        ENNReal.ofReal ε) →
      (N : ℝ) ≤ K * (coldUlaOptimalCount U x ε : ℝ) → c * ε ≤ h ∧ h ≤ D * ε := by
  obtain ⟨_, B, e, _, hB, he, he₁, hbound⟩ := (hu.ula_bounds x).2.2
  obtain ⟨hc, hd, ⟨L, hL, hl⟩, hz⟩ := hu
  obtain ⟨ht, et, htime, het, _, ht'⟩ := convex_gibbs_ula_cold_time U L hL hc hd hl hz x
  obtain ⟨hs', hs₀, hstep⟩ := convex_gibbs_ula_cold_step_limit U L hL hc hd hl hz x
  refine ⟨ht / (K * B), hs', min e et, by positivity, hs₀, by positivity, ?_⟩
  intro ε hε hε₀ h hh N hacc hupp
  obtain ⟨hεe, hεt⟩ := le_min_iff.mp hε₀
  refine ⟨?_, hstep ε hε (hεe.trans he₁) h hh N hacc⟩
  have hlog : 0 < 1 + Real.log (1 / ε) := add_pos_of_pos_of_nonneg zero_lt_one
    (Real.log_nonneg ((one_le_div hε).mpr (hεe.trans he₁)))
  have hhi := hupp.trans (mul_le_mul_of_nonneg_left (hbound ε hε hεe).2 hK.le)
  have hlo := ht' ε hε hεt h hh N hacc
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < K * B)]
  apply (mul_le_mul_iff_right₀ hlog).mp
  rw [← mul_div_assoc, le_div_iff₀ hε] at hhi
  linarith only [mul_le_mul_of_nonneg_right hhi hh.le, mul_le_mul_of_nonneg_right hlo hε.le]

end ULA.Convex
