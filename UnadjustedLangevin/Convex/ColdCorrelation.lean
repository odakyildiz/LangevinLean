import UnadjustedLangevin.Convex.ColdTest

set_option linter.style.header false

/-! # A lower bound from approximate symmetry

Write vᵢ for the squared L² norm of the test after i blocks. Approximate
symmetry and a squared difference give a lower recurrence for vᵢ₊₁ − q vᵢ.
Only the first two smoothed norms need separate estimates. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private lemma cold_recurrence (v : ℕ → ℝ) {q e : ℝ}
    (hq : 0 < q) (hq' : q ≤ 1 / 2) (he : 0 ≤ e)
    (h₀ : ∀ i, 0 ≤ v i) (h₁ : q * v 1 ≤ 1 / 8) (h₂ : 1 / 4 - 4 * e ≤ v 2)
    (hstep : ∀ i, 2 * q * v (i + 1) ≤ v (i + 2) + q ^ 2 * v i + 2 * q * e)
    (j : ℕ) : q ^ j / 8 - 4 * e ≤ v (j + 2) := by
  suffices hs : q ^ j / 8 - 4 * e ≤ v (j + 2) - q * v (j + 1) from
    hs.trans (sub_le_self _ (mul_nonneg hq.le (h₀ _)))
  induction j with
  | zero => norm_num; linarith
  | succ j ih =>
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left ih hq.le, hstep (j+1),
      mul_le_mul_of_nonneg_right hq' he, he]

omit [Fintype ι] in
theorem coldPair_sq_bound (μ : Measure E) [IsProbabilityMeasure μ]
    (f : E → ℝ) {R : ℝ} (hf : ∀ z, ‖f z‖ ≤ R) : coldPair μ f f ≤ R ^ 2 := by
  unfold coldPair
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := R ^ 2) (Eventually.of_forall fun z ↦ by
    rw [← sq, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf z) 2)).trans (by simp)

/-- The correlation at an even time has a geometric lower bound, up to a
linear accumulation of the one-block error. No spectral theorem is needed. -/
theorem cold_correlation (μ : Measure E) [IsProbabilityMeasure μ]
    (U : E → ℝ) (L : ℝ≥0) (hconv : ConvexOn ℝ univ U)
    (hU : Differentiable ℝ U) (hLip : LipschitzWith L (gradient U))
    {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (m : ℕ) (B : ℝ≥0) {e : ℝ} (he : 0 ≤ e)
    (hs : ∀ n : ℕ, ∀ f g : E → ℝ, ColdTest B f → ColdTest B g →
      coldPair μ f (shiftTest U h g (m*n)) ≤ coldPair μ g (shiftTest U h f (m*n)) + n * e)
    {q R : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 2) (hR : q * R ^ 2 ≤ 1 / 8)
    (F g : E → ℝ) (hF : ColdTest B F) (hg : ColdTest B g) (hg₁ : ∀ z, ‖g z‖ ≤ 1)
    (hsmooth : ∀ z, ‖shiftTest U h F m z‖ ≤ R)
    (hloc : 1 / 2 - 2 * e ≤ coldPair μ F (shiftTest U h g (m*2)))
    (j : ℕ) :
    q ^ j / 8 ≤ coldPair μ F (shiftTest U h F (m*(2*(j+2)))) + (j + 6 : ℝ) * e := by
  let T (i : ℕ) := shiftTest U h F (m*i)
  let v (i : ℕ) := coldPair μ (T i) (T i)
  have hT (i : ℕ) : ColdTest B (T i) := hF.run U L hconv hU hLip hh hstep _
  have ht (i : ℕ) : shiftTest U h (T i) (m*1) = T (i+1) := by
    unfold T
    rw [← shiftTest_add, Nat.mul_add]
  have h₀ (i : ℕ) : 0 ≤ v i := integral_nonneg fun _ ↦ mul_self_nonneg _
  have h₁ : q * v 1 ≤ 1 / 8 := by
    apply le_trans _ hR
    apply mul_le_mul_of_nonneg_left _ hq.le
    unfold v T
    rw [Nat.mul_one]
    exact coldPair_sq_bound μ _ hsmooth
  have h₂ : 1 / 4 - 4 * e ≤ v 2 := by
    have h := hs 2 F g hF hg
    have hy := coldPair_young μ hg (hT 2) (1 / 2)
    have hb := coldPair_sq_bound μ g hg₁
    change 1 / 4 - 4 * e ≤ coldPair μ (T 2) (T 2)
    change _ ≤ coldPair μ g (T 2) + _ at h
    norm_num at h
    linarith only [hloc, h, hy, hb]
  have hrec (i : ℕ) :
      2 * q * v (i + 1) ≤ v (i + 2) + q ^ 2 * v i + 2 * q * e := by
    have h := hs 1 (T (i+1)) (T i) (hT _) (hT _)
    rw [ht, ht, Nat.cast_one, one_mul] at h
    have hy := coldPair_young μ (hT i) (hT (i+2)) q
    unfold v
    nlinarith only [hy, mul_le_mul_of_nonneg_left h hq.le]
  have hv := cold_recurrence v hq hq' he h₀ h₁ h₂ hrec j
  have ht' := hs (j+2) (T (j+2)) F (hT _) hF
  have hcomp : shiftTest U h (T (j+2)) (m*(j+2)) = shiftTest U h F (m*(2*(j+2))) := by
    unfold T
    rw [← shiftTest_add, two_mul, Nat.mul_add m (j+2)]
  rw [hcomp] at ht'
  change v (j+2) ≤ _ at ht'
  push_cast at ht'
  linarith only [hv, ht']

end ULA.Convex
