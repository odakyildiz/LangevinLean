import UnadjustedLangevin.Convex.ShiftMean

set_option linter.style.header false

/-! # Bounded Lipschitz observables along the original ULA chain -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

open ProbabilityTheory

def ColdTest (B : ℝ≥0) (f : E → ℝ) : Prop :=
  LipschitzWith B f ∧ ∀ z, ‖f z‖ ≤ (B : ℝ)

theorem ColdTest.integrable {B : ℝ≥0} {f : E → ℝ} (hf : ColdTest B f)
    (μ : Measure E) [IsProbabilityMeasure μ] : Integrable f μ :=
  Integrable.of_bound hf.1.continuous.aestronglyMeasurable _ (Eventually.of_forall hf.2)

theorem ColdTest.product {B : ℝ≥0} {f g : E → ℝ} (hf : ColdTest B f) (hg : ColdTest B g)
    (μ : Measure E) [IsProbabilityMeasure μ] : Integrable (fun z ↦ f z * g z) μ := by
  refine Integrable.of_bound (hf.1.continuous.mul hg.1.continuous).aestronglyMeasurable
    ((B : ℝ) * B) (Eventually.of_forall fun z ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (hf.2 z) (hg.2 z) (norm_nonneg _) B.coe_nonneg

theorem ColdTest.one {B : ℝ≥0} (hB : 1 ≤ (B : ℝ)) :
    ColdTest B (fun _ : E ↦ 1) :=
  ⟨LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp only [dist_self]; positivity, fun z ↦ by simpa⟩

theorem ColdTest.run (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    {B : ℝ≥0} {f : E → ℝ} (hf : ColdTest B f) (n : ℕ) : ColdTest B (shiftTest U h f n) := by
  refine ⟨?_, shiftTest_bound U h hf.2 n⟩
  induction n with
  | zero => exact hf.1
  | succ n ih =>
    let g := shiftTest U h f n
    have hi (x : E) : Integrable (fun ξ ↦ g (malaProposal U h x ξ)) (stdGaussian E) := by
      have hm := (malaProposal_measurable U h L hLip).comp
        (show Measurable (fun ξ : E ↦ (x, ξ)) from measurable_const.prodMk measurable_id)
      exact Integrable.of_bound (ih.continuous.measurable.comp hm).aestronglyMeasurable
        B (Eventually.of_forall fun ξ ↦ shiftTest_bound U h hf.2 n _)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, shiftTest, ← integral_sub (hi x) (hi y)]
    apply le_trans (norm_integral_le_of_norm_le_const (C := (B : ℝ) * dist x y) ?_) (by simp)
    refine Eventually.of_forall fun ξ ↦ ?_
    rw [← dist_eq_norm]
    apply (ih.dist_le_mul _ _).trans
    apply mul_le_mul_of_nonneg_left _ B.coe_nonneg
    rw [dist_eq_norm, dist_eq_norm]
    exact convex_proposal_nonexpansive U L hconv hU hLip hh.le (by linarith) x y ξ

theorem shiftTest_dirac (U : E → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
    (h : ℝ) {B : ℝ≥0} {f : E → ℝ} (hf : ColdTest B f) (n : ℕ) (x : E) :
    shiftTest U h f n x = ∫ z, f z ∂(ulaLawStep U h)^[n] (Measure.dirac x) := by
  rw [shiftTest_law U L hLip h hf.1.continuous.measurable hf.2, integral_dirac]

theorem shiftTest_add (U : E → ℝ) (h : ℝ) (f : E → ℝ) (n k : ℕ) :
    shiftTest U h f (n + k) = shiftTest U h (shiftTest U h f n) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, shiftTest, ih]; rfl

theorem shiftTest_one (U : E → ℝ) (h : ℝ) (n : ℕ) :
    shiftTest U h (fun _ ↦ 1) n = (fun _ ↦ 1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [shiftTest, ih]

def coldPair (μ : Measure E) (f g : E → ℝ) := ∫ z, f z * g z ∂μ

omit [Fintype ι] in
theorem coldPair_comm (μ : Measure E) (f g : E → ℝ) : coldPair μ f g = coldPair μ g f := by
  simp only [coldPair, mul_comm]

theorem coldPair_young (μ : Measure E) [IsProbabilityMeasure μ] {B : ℝ≥0} {f g : E → ℝ}
    (hf : ColdTest B f) (hg : ColdTest B g) (q : ℝ) :
    2 * q * coldPair μ f g ≤ coldPair μ g g + q ^ 2 * coldPair μ f f := by
  unfold coldPair
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hg.product hg μ)
    ((hf.product hf μ).const_mul _)]
  exact integral_mono ((hf.product hg μ).const_mul _)
    ((hg.product hg μ).add ((hf.product hf μ).const_mul _)) fun z ↦ by
      nlinarith only [sq_nonneg (q * f z - g z)]

/-- The error in moving n ULA steps to the other side of the pairing grows
at most linearly in n. Nonexpansivity preserves the two test bounds. -/
theorem coldPair_transfer (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (μ : Measure E) (B : ℝ≥0) (e : ℝ)
    (hs : ∀ f g : E → ℝ, ColdTest B f → ColdTest B g →
      coldPair μ f (shiftTest U h g 1) ≤ coldPair μ g (shiftTest U h f 1) + e)
    (n : ℕ) (f g : E → ℝ) (hf : ColdTest B f) (hg : ColdTest B g) :
    coldPair μ f (shiftTest U h g n) ≤ coldPair μ g (shiftTest U h f n) + n * e := by
  induction n generalizing f with
  | zero => simp [shiftTest, coldPair_comm μ f g]
  | succ n ih =>
    have h₁ := hs f (shiftTest U h g n) hf (hg.run U L hconv hU hLip hh hstep n)
    rw [← shiftTest_add, coldPair_comm μ (shiftTest U h g n)] at h₁
    have h₂ := ih _ (hf.run U L hconv hU hLip hh hstep 1)
    rw [← shiftTest_add, Nat.add_comm 1 n] at h₂
    push_cast
    linarith only [h₁, h₂]

end ULA.Convex
