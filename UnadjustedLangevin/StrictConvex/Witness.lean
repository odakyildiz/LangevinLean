import UnadjustedLangevin.StrictConvex.WitnessTarget
import UnadjustedLangevin.StrictConvex.WitnessBlock
import UnadjustedLangevin.StrictConvex.Smoothing

set_option linter.style.header false

/-! # A lower bound outside strong convexity

With one flat direction the Gaussian block occupies only d−1 dimensions.
For d ≥ 2 its radius is at least √d / 2. Both the target and the
constants are fixed before the requested tolerance is chosen.
-/

noncomputable section

open Set ULA.Convex
open scoped ENNReal

namespace ULA.StrictConvex.Witness

/-- A lower bound in the full dimension, from the exact mode. -/
theorem count_lower (k : ℕ) {ε : ℝ} (he : 0 < ε)
    (he' : ε ≤ Real.sqrt ((k : ℝ) + 2) / 32) :
    let b := Real.sqrt ((k : ℝ) + 2)
    b / ε * Real.log (b / ε) / 128 ≤ (coldUlaOptimalCount (potential k) 0 ε : ℝ) := by
  intro b
  change ε ≤ b / 32 at he'
  let a := Real.sqrt ((k : ℝ) + 1)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hba : b ≤ 2 * a := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow, show a ^ 2 = (k : ℝ) + 1 from Real.sq_sqrt (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have he₁ : ε ≤ a / 16 := by linarith
  have hu : 2 ≤ a / ε := (le_div_iff₀ he).mpr (by linarith)
  have ht : b / ε ≤ 2 * (a / ε) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hba he.le
  have hl : Real.log (b / ε) ≤ 2 * Real.log (a / ε) := by
    have h := Real.log_le_log (by positivity : 0 < b / ε)
      (ht.trans (show 2 * (a / ε) ≤ (a / ε) ^ 2 by nlinarith only [hu]))
    rw [Real.log_pow] at h
    exact_mod_cast h
  refine le_trans ?_ (gaussian_block_lower k (potential k) (strict k).convexOn
    (differentiable k) (lipschitz k) (partition k) projected_gradient (projected_moment k) he he₁)
  have hn := Real.log_nonneg (show 1 ≤ a / ε by linarith)
  change _ ≤ a / ε * Real.log (a / ε) / 32
  linarith only [mul_le_mul_of_nonneg_right ht hn,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ b / ε by positivity)]

/-- The quantitative class admits sharp lower witnesses even if all strongly
convex potentials and all displaced starts are excluded. -/
theorem data (k : ℕ) :
    let U := potential k
    StrictConvexOn ℝ univ U ∧ Differentiable ℝ U ∧ LipschitzWith 1 (gradient U) ∧
    gibbsPartition U ≠ ⊤ ∧ IsMinOn U univ 0 ∧ LongSecants U (1 / 2) 4 ∧
    (¬ ∃ m : ℝ, 0 < m ∧ StrongConvexOn univ m U) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ Real.sqrt ((k : ℝ) + 2) / 32 →
      let b := Real.sqrt ((k : ℝ) + 2)
      b / ε * Real.log (b / ε) / 128 ≤ (coldUlaOptimalCount U 0 ε : ℝ) :=
  ⟨strict k, differentiable k, lipschitz k, partition k, min_zero k, far,
    not_strong k, fun _ ↦ count_lower k⟩

end ULA.StrictConvex.Witness
