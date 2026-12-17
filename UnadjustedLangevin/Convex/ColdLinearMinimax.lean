import UnadjustedLangevin.Convex.ColdLinear
import UnadjustedLangevin.Convex.ColdLinearLower

set_option linter.style.header false

/-! # Complementary lower bounds within one class

The translated linear-tail example and the Gaussian slow-variance example
both belong to the same class. Their lower bounds therefore constrain the
same least worst-case budget, even when each target can use its own step. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace ULA.Convex

/-- A linear-tail travel time and a Gaussian relaxation time are simultaneous
obstructions to the smallest worst-case budget in dimension d = k + 2. -/
theorem cold_minimax_joint_count (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ N : ℕ, IsLeast (coldMinimaxBudgets (k + 2) ε) N ∧
      max ((2 * coldMinimaxScale) ^ (k + 2) * Real.sqrt ((k : ℝ) + 2) / (32 * ε))
        ((4 : ℝ) ^ (k + 2) * Real.sqrt ((k : ℝ) + 2) * Real.log ((2 : ℝ) ^ (k + 2) / ε) /
          (160 * ε)) ≤ (N : ℝ) ∧
      (N : ℝ) ≤ 2 * (10000 : ℝ) ^ (111 * (k + 2)) * (1 + Real.log (1 / ε)) / ε := by
  obtain ⟨N, hleast, hgauss, hup⟩ := cold_minimax_count k hε hε₁
  obtain ⟨U, hadm, hb, hmean, hgrad, hm⟩ := coldLinear_data k
  have hlinear := cold_linear_count k U hadm hb hmean hgrad hm hε hε₁ (hleast.1 U hadm)
  exact ⟨N, hleast, max_le hlinear hgauss, hup⟩

end ULA.Convex
