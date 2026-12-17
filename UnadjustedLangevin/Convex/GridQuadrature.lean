import UnadjustedLangevin.Convex.WeightedDefect
import UnadjustedLangevin.BrownianSegmentsGlobal
import UnadjustedLangevin.Convex.Harris
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique

set_option linter.style.header false

/-! # Stationary quadrature from reversible finite grids -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory NNReal Topology

namespace ULA.Convex

local instance gridLpFourNormExponent : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

section MartingaleGrid

variable {Ω H : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] (P : Measure Ω) [IsFiniteMeasure P]

/-- Deterministic weights preserve the conditional centering of a discrete
martingale sum, and their squares control its fourth moment. -/
theorem lpFour_norm_weighted_martingale_sum_le
    (past : ℕ → MeasurableSpace Ω) (hPast : ∀ j, past j ≤ mΩ)
    (D : ℕ → Lp H 4 P) (a : ℕ → ℝ) (n : ℕ)
    (hAdapted : ∀ j < n, ∀ i < j, AEStronglyMeasurable[past j] (D i) P)
    (hCentered : ∀ j < n, P[D j | past j] =ᵐ[P] 0)
    {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ i < n, ‖D i‖ ≤ B) :
    ‖∑ i ∈ Finset.range n, a i • D i‖ ≤ 2 * B * Real.sqrt (∑ i ∈ Finset.range n, a i ^ 2) := by
  let W (i : ℕ) := a i • D i
  have hAdaptedW (j : ℕ) (hj : j < n) :
      AEStronglyMeasurable[past j] (fun ω ↦ ∑ i ∈ Finset.range j, W i ω) P := by
    have hSum (s : Finset ℕ) (hs : s ⊆ Finset.range j) :
        AEStronglyMeasurable[past j] (fun ω ↦ ∑ i ∈ s, W i ω) P := by
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact stronglyMeasurable_const.aestronglyMeasurable
      | @insert i s hi ih =>
        rw [show (fun ω ↦ ∑ l ∈ insert i s, W l ω) =
            (W i : Ω → H) + (fun ω ↦ ∑ l ∈ s, W l ω) by
          funext ω
          simp [Finset.sum_insert hi]]
        refine AEStronglyMeasurable.add ?_ (ih (fun l hl ↦ hs (Finset.mem_insert_of_mem hl)))
        have hi' := Finset.mem_range.mp (hs (Finset.mem_insert_self i s))
        exact ((hAdapted j hj i hi').const_smul (a i)).congr (Lp.coeFn_smul (a i) (D i)).symm
    exact hSum _ Subset.rfl
  have hCenteredW (j : ℕ) (hj : j < n) : P[W j | past j] =ᵐ[P] 0 := by
    refine (condExp_congr_ae (Lp.coeFn_smul (a j) (D j))).trans ?_
    refine (condExp_smul (a j) (D j : Ω → H) (past j)).trans ?_
    filter_upwards [hCentered j hj] with ω hω
    simp [hω]
  have hMart := lpFour_norm_sum_sq_le_of_condExp P past hPast W n hAdaptedW hCenteredW
  have hSum : (∑ i ∈ Finset.range n, ‖W i‖ ^ 2) ≤
      (∑ i ∈ Finset.range n, a i ^ 2) * B ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [show W i = a i • D i from rfl, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hBound i (Finset.mem_range.mp hi)) 2) (sq_nonneg _)
  have hSq : ‖∑ i ∈ Finset.range n, W i‖ ^ 2 ≤
      (2 * B * Real.sqrt (∑ i ∈ Finset.range n, a i ^ 2)) ^ 2 := by
    have hNonneg : 0 ≤ ∑ i ∈ Finset.range n, a i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    calc
      _ ≤ 4 * ((∑ i ∈ Finset.range n, a i ^ 2) * B ^ 2) :=
        hMart.trans (mul_le_mul_of_nonneg_left hSum (by norm_num))
      _ = _ := by rw [mul_pow, Real.sq_sqrt hNonneg]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hSq

/-- A finite observable grid has a common prediction from each state in
both time directions. The fields record the filtration properties needed
to apply the two martingale bounds. -/
structure ReversibleObservableGrid (f : ℕ → Lp H 4 P) (n : ℕ) where
  prediction : ℕ → Lp H 4 P
  forwardPast : ℕ → MeasurableSpace Ω
  reversePast : ℕ → MeasurableSpace Ω
  forwardPast_le : ∀ j, forwardPast j ≤ mΩ
  reversePast_le : ∀ j, reversePast j ≤ mΩ
  forward_adapted : ∀ j < n, ∀ i ≤ j, AEStronglyMeasurable[forwardPast j] (f i) P
  reverse_adapted : ∀ j < n, ∀ i ≤ j, AEStronglyMeasurable[reversePast j] (f (n - i)) P
  forward_prediction_adapted : ∀ j < n, ∀ i ≤ j,
    AEStronglyMeasurable[forwardPast j] (prediction i) P
  reverse_prediction_adapted : ∀ j < n, ∀ i ≤ j,
    AEStronglyMeasurable[reversePast j] (prediction (n - i)) P
  forward_predicts : ∀ j < n, P[f (j + 1) | forwardPast j] =ᵐ[P] prediction j
  reverse_predicts : ∀ j < n, P[f (n - 1 - j) | reversePast j] =ᵐ[P] prediction (n - j)

private theorem lpFour_prediction_error_le
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (x y p : Lp H 4 P)
    (hAdapted : AEStronglyMeasurable[m] x P) (hPredicts : P[y | m] =ᵐ[P] p) :
    ‖p - x‖ ≤ ‖y - x‖ := by
  have hInt (z : Lp H 4 P) : Integrable z P := (Lp.memLp z).integrable (by norm_num)
  have hx : P[x | m] =ᵐ[P] x := condExp_of_aestronglyMeasurable' hm hAdapted (hInt x)
  have hEq : P[(y - x : Lp H 4 P) | m] =ᵐ[P] (p - x : Lp H 4 P) := by
    refine (condExp_congr_ae (Lp.coeFn_sub y x)).trans ((condExp_sub (hInt y) (hInt x) m).trans ?_)
    exact (hPredicts.sub hx).trans (Lp.coeFn_sub p x).symm
  rw [Lp.norm_def, Lp.norm_def, ← eLpNorm_congr_ae hEq]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (y - x))
    (eLpNorm_condExp_le_eLpNorm (m := m) (y - x : Lp H 4 P) (by norm_num))

private theorem lpFour_residual_condExp_zero
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (y p : Lp H 4 P)
    (hAdapted : AEStronglyMeasurable[m] p P) (hPredicts : P[y | m] =ᵐ[P] p) :
    P[(y - p : Lp H 4 P) | m] =ᵐ[P] 0 := by
  have hi (z : Lp H 4 P) : Integrable z P := (Lp.memLp z).integrable (by norm_num)
  have hp : P[p | m] =ᵐ[P] p := condExp_of_aestronglyMeasurable' hm hAdapted (hi p)
  refine (condExp_congr_ae (Lp.coeFn_sub y p)).trans ((condExp_sub (hi y) (hi p) m).trans ?_)
  filter_upwards [hPredicts, hp] with ω hω hpω
  simp [hω, hpω]

/-- On the reversible grid, weighted observable increments satisfy the
square-summable weight bound plus a variation term. -/
theorem ReversibleObservableGrid.norm_weighted_increment_le
    {f : ℕ → Lp H 4 P} {n : ℕ} (grid : ReversibleObservableGrid P f n)
    (hn : 0 < n) (a : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hStep : ∀ i < n, ‖f (i + 1) - f i‖ ≤ B) :
    ‖∑ i ∈ Finset.range n, a i • (f (i + 1) - f i)‖ ≤
      4 * B * Real.sqrt (∑ i ∈ Finset.range n, a i ^ 2) +
        (|a n| + |a 0| + ∑ i ∈ Finset.range n, |a i - a (i + 1)|) * B / 2 := by
  let p := grid.prediction
  let F (i : ℕ) := f (i + 1) - p i
  let G (i : ℕ) := f (n - 1 - i) - p (n - i)
  have hPred (i : ℕ) (hi : i ≤ n) : ‖p i - f i‖ ≤ B := by
    rcases lt_or_eq_of_le hi with h | hEq
    · exact (lpFour_prediction_error_le P (grid.forwardPast_le i) (f i) (f (i + 1)) (p i)
        (grid.forward_adapted i h i le_rfl) (grid.forward_predicts i h)).trans (hStep i h)
    · subst i
      have he := lpFour_prediction_error_le P (grid.reversePast_le 0) (f (n - 0))
        (f (n - 1 - 0)) (p (n - 0)) (grid.reverse_adapted 0 hn 0 le_rfl)
        (grid.reverse_predicts 0 hn)
      simp only [Nat.sub_zero] at he
      have hLast := hStep (n - 1) (by omega)
      rw [show (n - 1) + 1 = n by omega, norm_sub_rev] at hLast
      exact he.trans hLast
  have hF (i : ℕ) (hi : i < n) : ‖F i‖ ≤ 2 * B := by
    dsimp [F]
    rw [show f (i + 1) - p i = (f (i + 1) - f i) - (p i - f i) by abel]
    exact (norm_sub_le _ _).trans (by linarith [hStep i hi, hPred i hi.le])
  have hG (i : ℕ) (hi : i < n) : ‖G i‖ ≤ 2 * B := by
    dsimp [G]
    rw [show f (n - 1 - i) - p (n - i) =
      (f (n - 1 - i) - f (n - i)) - (p (n - i) - f (n - i)) by abel]
    have h := hStep (n - 1 - i) (by omega)
    rw [show (n - 1 - i) + 1 = n - i by omega, norm_sub_rev] at h
    exact (norm_sub_le _ _).trans (by linarith [h, hPred (n - i) (by omega)])
  have hForward := lpFour_norm_weighted_martingale_sum_le P grid.forwardPast grid.forwardPast_le
    F a n (by
      intro j hj i hi
      exact ((grid.forward_adapted j hj (i + 1) (by omega)).sub
        (grid.forward_prediction_adapted j hj i hi.le)).congr (Lp.coeFn_sub _ _).symm)
    (fun j hj ↦ lpFour_residual_condExp_zero P (grid.forwardPast_le j) _ _
      (grid.forward_prediction_adapted j hj j le_rfl) (grid.forward_predicts j hj))
    (show 0 ≤ 2 * B by positivity) hF
  have hReverse := lpFour_norm_weighted_martingale_sum_le P grid.reversePast grid.reversePast_le
    G (fun i ↦ a (n - 1 - i)) n (by
      intro j hj i hi
      have he := grid.reverse_adapted j hj (i + 1) (by omega)
      rw [show n - (i + 1) = n - 1 - i by omega] at he
      exact (he.sub (grid.reverse_prediction_adapted j hj i hi.le)).congr (Lp.coeFn_sub _ _).symm)
    (fun j hj ↦ lpFour_residual_condExp_zero P (grid.reversePast_le j) _ _
      (grid.reverse_prediction_adapted j hj j le_rfl) (grid.reverse_predicts j hj))
    (show 0 ≤ 2 * B by positivity) hG
  have hReverseSum : (∑ i ∈ Finset.range n, a (n - 1 - i) • G i) =
      ∑ i ∈ Finset.range n, a i • (f i - p (i + 1)) := by
    rw [← Finset.sum_range_reflect (fun i ↦ a i • (f i - p (i + 1))) n]
    exact Finset.sum_congr rfl fun i hi ↦ by
      have h := Finset.mem_range.mp hi
      simp only [G, show n - 1 - i + 1 = n - i by omega]
  rw [hReverseSum, Finset.sum_range_reflect (fun i ↦ a i ^ 2)] at hReverse
  exact (norm_weighted_reversible_grid_le a f p n hPred).trans (by
    dsimp [F] at hForward
    linarith)

end MartingaleGrid

section StatePredictions

variable {Ω E H : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] (P : Measure Ω)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem aestronglyMeasurable_comp_state {m : MeasurableSpace Ω}
    {X : Ω → E} {p : E → H} (hX : AEStronglyMeasurable[m] X P) (hp : Measurable p) :
    AEStronglyMeasurable[m] (p ∘ X) P :=
  (hp.comp hX.stronglyMeasurable_mk.measurable).stronglyMeasurable.aestronglyMeasurable.congr
    (hX.ae_eq_mk.fun_comp p).symm

/-- A stationary finite state process with a common conditional prediction
in both time directions constructs the `L⁴` reversible observable grid.
The common prediction inherits its fourth moment from conditional expectation. -/
theorem reversibleObservableGrid_of_state_predictions
    (S : ℕ → Ω → E) (g p : E → H) (hg : Measurable g) (hp : Measurable p)
    (f : ℕ → Lp H 4 P) (n : ℕ) (hn : 0 < n) (π : Measure E)
    (hS : ∀ i ≤ n, AEMeasurable (S i) P)
    (hLaw : ∀ i ≤ n, P.map (S i) = π)
    (hObs : ∀ i ≤ n, (f i : Ω → H) =ᵐ[P] g ∘ S i)
    (mF mR : ℕ → MeasurableSpace Ω) (hmF : ∀ j, mF j ≤ mΩ) (hmR : ∀ j, mR j ≤ mΩ)
    (hForward : ∀ j < n, ∀ i ≤ j, AEStronglyMeasurable[mF j] (S i) P)
    (hReverse : ∀ j < n, ∀ i ≤ j, AEStronglyMeasurable[mR j] (S (n - i)) P)
    (hFPredict : ∀ j < n, P[g ∘ S (j + 1) | mF j] =ᵐ[P] p ∘ S j)
    (hRPredict : ∀ j < n, P[g ∘ S (n - 1 - j) | mR j] =ᵐ[P] p ∘ S (n - j)) :
    Nonempty (ReversibleObservableGrid P f n) := by
  have hPMem : MemLp p 4 π := by
    rw [← hLaw 0 (Nat.zero_le n)]
    apply (memLp_map_measure_iff hp.aestronglyMeasurable (hS 0 (Nat.zero_le n))).mpr
    have hObsOne := (Lp.memLp (f 1)).ae_eq (hObs 1 hn)
    exact (hObsOne.condExp (m := mF 0) (by norm_num)).ae_eq (hFPredict 0 hn)
  have hPredMem (i : ℕ) (hi : i ≤ n) : MemLp (p ∘ S i) 4 P := by
    have h := hPMem
    rw [← hLaw i hi] at h
    exact h.comp_of_map (hS i hi)
  let pred (i : ℕ) : Lp H 4 P := if hi : i ≤ n then (hPredMem i hi).toLp (p ∘ S i) else 0
  have hPred (i : ℕ) (hi : i ≤ n) : (pred i : Ω → H) =ᵐ[P] p ∘ S i := by
    simpa only [pred, dite_eq_left hi] using (hPredMem i hi).coeFn_toLp
  refine ⟨⟨pred, mF, mR, hmF, hmR, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j hj i hi
    exact (aestronglyMeasurable_comp_state P (hForward j hj i hi) hg).congr
      (hObs i (hi.trans hj.le)).symm
  · intro j hj i hi
    exact (aestronglyMeasurable_comp_state P (hReverse j hj i hi) hg).congr
      (hObs (n - i) (by omega)).symm
  · intro j hj i hi
    exact (aestronglyMeasurable_comp_state P (hForward j hj i hi) hp).congr
      (hPred i (hi.trans hj.le)).symm
  · intro j hj i hi
    exact (aestronglyMeasurable_comp_state P (hReverse j hj i hi) hp).congr
      (hPred (n - i) (by omega)).symm
  · intro j hj
    exact (condExp_congr_ae (hObs (j + 1) hj)).trans ((hFPredict j hj).trans (hPred j hj.le).symm)
  · intro j hj
    exact (condExp_congr_ae (hObs (n - 1 - j) (by omega))).trans
      ((hRPredict j hj).trans (hPred (n - j) (by omega)).symm)

end StatePredictions

section Mesh

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem sum_range_mul_blocks (f : ℕ → E) (k n : ℕ) :
    (∑ i ∈ Finset.range (k * n), f i) =
      ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range n, f (j * n + i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- A left sum of differences from the beginning of a window is a
triangularly weighted sum of the adjacent increments. -/
theorem sum_triangular_smul_increment (f : ℕ → E) (n : ℕ) :
    (∑ i ∈ Finset.range n, ((n : ℝ) - 1 - i) • (f (i + 1) - f i)) =
      ∑ i ∈ Finset.range n, (f i - f 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hTerm (i : ℕ) : ((↑(n + 1) : ℝ) - 1 - i) • (f (i + 1) - f i) =
        ((n : ℝ) - 1 - i) • (f (i + 1) - f i) + (f (i + 1) - f i) := by
      rw [Nat.cast_add, Nat.cast_one,
        show (n : ℝ) + 1 - 1 - i = (n : ℝ) - 1 - i + 1 by ring, add_smul, one_smul]
    simp only [hTerm, Finset.sum_add_distrib, ih, Finset.sum_range_sub]
    simp only [show (n : ℝ) - 1 - n = -1 by ring, neg_smul, one_smul, neg_add_cancel, add_zero]

/-- The fine-mesh weight in each coarse window vanishes on its last edge. -/
def periodicTriangleWeight (h δ : ℝ) (n i : ℕ) : ℝ := h - ((i % n : ℕ) + 1 : ℕ) * δ

private theorem periodicTriangleWeight_on_block (h δ : ℝ) (n j i : ℕ) (hi : i < n) :
    periodicTriangleWeight h δ n (j * n + i) = h - ((i : ℝ) + 1) * δ := by
  simp [periodicTriangleWeight, Nat.add_mod, Nat.mod_eq_of_lt hi]

/-- The repeated triangular weights express the left Riemann quadrature
error over each coarse window as a single weighted sum of adjacent changes. -/
theorem periodicTriangleWeight_sum_eq (f : ℝ → E) (h δ : ℝ) (k n : ℕ)
    (hδ : (n : ℝ) * δ = h) :
    (∑ i ∈ Finset.range (k * n), periodicTriangleWeight h δ n i •
        (f (((i + 1 : ℕ) : ℝ) * δ) - f ((i : ℝ) * δ))) =
      ∑ j ∈ Finset.range k, δ • ∑ i ∈ Finset.range n,
        (f ((j : ℝ) * h + (i : ℝ) * δ) - f ((j : ℝ) * h)) := by
  rw [sum_range_mul_blocks]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let g : ℕ → E := fun i ↦ f ((j : ℝ) * h + (i : ℝ) * δ)
  have hGrid (i : ℕ) : (((j * n + i : ℕ) : ℝ) * δ) = (j : ℝ) * h + (i : ℝ) * δ := by
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [add_mul, mul_assoc, hδ]
  rw [show (∑ i ∈ Finset.range n, periodicTriangleWeight h δ n (j * n + i) •
      (f (((j * n + i + 1 : ℕ) : ℝ) * δ) - f (((j * n + i : ℕ) : ℝ) * δ))) =
      ∑ i ∈ Finset.range n, δ • (((n : ℝ) - 1 - i) • (g (i + 1) - g i)) by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hFactor : h - ((i : ℝ) + 1) * δ = δ * ((n : ℝ) - 1 - i) := by rw [← hδ]; ring
    rw [periodicTriangleWeight_on_block h δ n j i (Finset.mem_range.mp hi),
      Nat.add_assoc, hGrid, hGrid, smul_smul, hFactor]]
  rw [← Finset.smul_sum, sum_triangular_smul_increment]
  simp only [g, Nat.cast_zero, zero_mul, add_zero]

private theorem periodicTriangleWeight_nonneg_le (h δ : ℝ) (n : ℕ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hScale : (n : ℝ) * δ = h) (i : ℕ) :
    0 ≤ periodicTriangleWeight h δ n i ∧ periodicTriangleWeight h δ n i ≤ h := by
  have hi : ((i % n + 1 : ℕ) : ℝ) ≤ n := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt i hn)
  unfold periodicTriangleWeight
  constructor
  · exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hi hδ).trans_eq hScale)
  · exact sub_le_self _ (by positivity)

/-- The squared periodic triangle weights are bounded by the number of fine
intervals times the squared coarse step. -/
theorem periodicTriangleWeight_sum_sq_le (h δ : ℝ) (k n : ℕ) (hn : 0 < n)
    (hδ : 0 ≤ δ) (hScale : (n : ℝ) * δ = h) :
    (∑ i ∈ Finset.range (k * n), periodicTriangleWeight h δ n i ^ 2) ≤ (k * n : ℕ) * h ^ 2 := by
  have hEach (i : ℕ) := periodicTriangleWeight_nonneg_le h δ n hn hδ hScale i
  calc
    _ ≤ ∑ _i ∈ Finset.range (k * n), h ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hEach i).1 (hEach i).2 2
    _ = _ := by simp [nsmul_eq_mul]

/-- Each periodic triangle contributes at most two coarse steps to the
total variation, including the jump between windows. -/
theorem periodicTriangleWeight_variation_le (h δ : ℝ) (k n : ℕ) (hn : 0 < n)
    (hδ : 0 ≤ δ) (hScale : (n : ℝ) * δ = h) :
    (∑ i ∈ Finset.range (k * n), |periodicTriangleWeight h δ n i -
      periodicTriangleWeight h δ n (i + 1)|) ≤ (k : ℝ) * (2 * h) := by
  let a := periodicTriangleWeight h δ n
  have ha (i : ℕ) := periodicTriangleWeight_nonneg_le h δ n hn hδ hScale i
  have hEach (j : ℕ) : (∑ i ∈ Finset.range n, |a (j * n + i) - a (j * n + i + 1)|) ≤ 2 * h := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Finset.sum_range_succ]
    have hInner (i : ℕ) (hi : i < m) : |a (j * (m + 1) + i) - a (j * (m + 1) + i + 1)| = δ := by
      rw [Nat.add_assoc, show a (j * (m + 1) + i) = _ from
          periodicTriangleWeight_on_block h δ (m + 1) j i (by omega),
        show a (j * (m + 1) + (i + 1)) = _ from
          periodicTriangleWeight_on_block h δ (m + 1) j (i + 1) (by omega)]
      rw [show h - ((i : ℝ) + 1) * δ - (h - (((i + 1 : ℕ) : ℝ) + 1) * δ) = δ by push_cast; ring,
        abs_of_nonneg hδ]
    have hLast : |a (j * (m + 1) + m) - a (j * (m + 1) + m + 1)| ≤ h := abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (ha _).1).trans (ha _).2, (sub_le_self _ (ha _).1).trans (ha _).2⟩
    calc
      _ ≤ (∑ _i ∈ Finset.range m, δ) + h :=
        add_le_add (Finset.sum_le_sum fun i hi ↦ (hInner i (Finset.mem_range.mp hi)).le) hLast
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast at hScale
        linarith
  change (∑ i ∈ Finset.range (k * n), |a i - a (i + 1)|) ≤ _
  rw [sum_range_mul_blocks]
  exact (Finset.sum_le_sum (fun j _ ↦ hEach j)).trans_eq (by simp [nsmul_eq_mul])

variable [CompleteSpace E]

/-- Left sums on the uniform subdivision of a compact interval converge
in norm to the Bochner interval integral. -/
theorem tendsto_uniform_left_sum (f : ℝ → E) (hf : Continuous f) (a : ℝ)
    {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun n : ℕ ↦ (h / ((n + 1 : ℕ) : ℝ)) • ∑ i ∈ Finset.range (n + 1),
      f (a + (i : ℝ) * (h / ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 (∫ s in a..a + h, f s)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hC : UniformContinuousOn f (Icc a (a + h)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨η, hη, hUniform⟩ :=
    Metric.uniformContinuousOn_iff.mp hC (ε / (2 * (1 + h))) (by positivity)
  have hMesh : Tendsto (fun n : ℕ ↦ h / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_div_atTop_nhds_zero_nat h)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hMesh η hη
  refine ⟨N, fun n hn ↦ ?_⟩
  let δ : ℝ := h / ((n + 1 : ℕ) : ℝ)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hSmall : δ < η := by
    have he := hN n hn
    change dist δ 0 < η at he
    rwa [dist_zero_right, Real.norm_of_nonneg hδ] at he
  have hScale : ((n + 1 : ℕ) : ℝ) * δ = h := by
    dsimp [δ]
    exact mul_div_cancel₀ h (show (((n + 1 : ℕ) : ℝ)) ≠ 0 by positivity)
  let p (i : ℕ) := a + (i : ℝ) * δ
  have hLength (i : ℕ) : p (i + 1) - p i = δ := by dsimp [p]; push_cast; ring
  have hp (i : ℕ) (hi : i ≤ n + 1) : p i ∈ Icc a (a + h) := by
    have hi' : (i : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hi
    refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
    change a + (i : ℝ) * δ ≤ a + h
    linarith [(mul_le_mul_of_nonneg_right hi' hδ).trans_eq hScale]
  have hIntegral : (∑ i ∈ Finset.range (n + 1), ∫ s in p i..p (i + 1), f s) =
      ∫ s in a..a + h, f s := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := p) (n := n + 1)
      (fun i _ ↦ hf.intervalIntegrable (p i) (p (i + 1)))
    simpa only [p, Nat.cast_zero, zero_mul, add_zero, hScale] using h
  have hErr (i : ℕ) (hi : i < n + 1) :
      ‖δ • f (p i) - ∫ s in p i..p (i + 1), f s‖ ≤ ε / (2 * (1 + h)) * δ := by
    rw [← hLength i, ← intervalIntegral.integral_const,
      ← intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _)]
    have hle : p i ≤ p (i + 1) := by linarith [hLength i]
    refine
      (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * (1 + h))) ?_).trans_eq ?_
    · rw [Set.uIoc_of_le hle]
      intro s hs
      have hps := hp i hi.le
      have hpn := hp (i + 1) hi
      have hs' : s ∈ Icc a (a + h) := ⟨hps.1.trans hs.1.le, hs.2.trans hpn.2⟩
      have hDist : dist (p i) s < η := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
        linarith [hs.2, hLength i]
      exact (dist_eq_norm (f (p i)) (f s) ▸ hUniform _ hps _ hs' hDist).le
    · rw [hLength, abs_of_nonneg hδ]
  rw [dist_eq_norm, ← hIntegral]
  change ‖(δ • ∑ i ∈ Finset.range (n + 1), f (p i)) -
    ∑ i ∈ Finset.range (n + 1), ∫ s in p i..p (i + 1), f s‖ < ε
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), ‖δ • f (p i) - ∫ s in p i..p (i + 1), f s‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (n + 1), ε / (2 * (1 + h)) * δ :=
      Finset.sum_le_sum (fun i hi ↦ hErr i (Finset.mem_range.mp hi))
    _ = ε / (2 * (1 + h)) * h := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [mul_left_comm, hScale]
    _ < ε := by
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity : 0 < 2 * (1 + h))).mpr
      nlinarith [mul_nonneg hε.le hh]

end Mesh

section ContinuousQuadrature

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] (P : Measure Ω) [IsFiniteMeasure P]

/-- The finite reversible-grid estimates pass to the actual integral over
each coarse window. The prediction-bias contribution vanishes with the
fine mesh, and the retained quadrature error is first order in `h`. -/
theorem lpFour_quadrature_le_of_reversible_grids
    (f : ℝ → Lp H 4 P) (hf : Continuous f) (k : ℕ) {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hGrid : ∀ n : ℕ, 0 < n → Nonempty (ReversibleObservableGrid P
      (fun i : ℕ ↦ f ((i : ℝ) * (h / (n : ℝ)))) (k * n)))
    (hIncrements : ∀ n : ℕ, 0 < n → ∀ i < k * n,
      ‖f (((i + 1 : ℕ) : ℝ) * (h / (n : ℝ))) - f ((i : ℝ) * (h / (n : ℝ)))‖ ≤
        C * Real.sqrt (h / (n : ℝ))) :
    ‖∑ j ∈ Finset.range k, ∫ s in 0..h, f ((j : ℝ) * h + s) - f ((j : ℝ) * h)‖ ≤
      4 * C * h * Real.sqrt ((k : ℝ) * h) := by
  by_cases hk : k = 0
  · simp [hk]
  let δ (m : ℕ) : ℝ := h / ((m + 1 : ℕ) : ℝ)
  let Q (m : ℕ) := ∑ j ∈ Finset.range k, δ m • ∑ i ∈ Finset.range (m + 1),
    (f ((j : ℝ) * h + (i : ℝ) * δ m) - f ((j : ℝ) * h))
  have hQLimit : Tendsto Q atTop
      (𝓝 (∑ j ∈ Finset.range k, ∫ s in 0..h, f ((j : ℝ) * h + s) - f ((j : ℝ) * h))) := by
    dsimp [Q]
    apply tendsto_finsetSum
    intro j _
    have hContinuous : Continuous (fun s : ℝ ↦ f ((j : ℝ) * h + s) - f ((j : ℝ) * h)) := by fun_prop
    simpa only [δ, zero_add] using tendsto_uniform_left_sum _ hContinuous 0 hh.le
  have hFinite (m : ℕ) : ‖Q m‖ ≤ 4 * C * h * Real.sqrt ((k : ℝ) * h) +
      ((k : ℝ) + 1) * h * C * Real.sqrt (δ m) := by
    let n := m + 1
    have hn : 0 < n := Nat.succ_pos _
    have hδ : 0 ≤ δ m := by dsimp [δ]; positivity
    have hScale : (n : ℝ) * δ m = h := by
      dsimp [n, δ]
      exact mul_div_cancel₀ h (by positivity)
    let a := periodicTriangleWeight h (δ m) n
    obtain ⟨grid⟩ := hGrid n hn
    have hRaw := grid.norm_weighted_increment_le P (Nat.mul_pos (Nat.pos_of_ne_zero hk) hn)
      a (show 0 ≤ C * Real.sqrt (δ m) by positivity) (hIncrements n hn)
    change ‖∑ i ∈ Finset.range (k * n), periodicTriangleWeight h (δ m) n i •
      (f (((i + 1 : ℕ) : ℝ) * δ m) - f ((i : ℝ) * δ m))‖ ≤ _ at hRaw
    rw [periodicTriangleWeight_sum_eq f h (δ m) k n hScale] at hRaw
    change ‖Q m‖ ≤ _ at hRaw
    have hSquare : Real.sqrt (δ m) * Real.sqrt (∑ i ∈ Finset.range (k * n), a i ^ 2) ≤
        h * Real.sqrt ((k : ℝ) * h) := calc
      _ ≤ Real.sqrt (δ m) * Real.sqrt ((k * n : ℕ) * h ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (periodicTriangleWeight_sum_sq_le h (δ m) k n hn hδ hScale)) (Real.sqrt_nonneg _)
      _ = _ := by
        have hProduct : δ m * ((k * n : ℕ) * h ^ 2) = h ^ 2 * ((k : ℝ) * h) := by
          rw [Nat.cast_mul]
          calc
            _ = h^2 * ((k : ℝ) * ((n : ℝ) * δ m)) := by ring
            _ = _ := by rw [hScale]
        rw [← Real.sqrt_mul hδ, hProduct, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh.le]
    have hVar : |a (k * n)| + |a 0| + ∑ i ∈ Finset.range (k * n), |a i - a (i + 1)| ≤
        h + h + (k : ℝ) * (2 * h) := by
      have hEach (i : ℕ) := periodicTriangleWeight_nonneg_le h (δ m) n hn hδ hScale i
      rw [abs_of_nonneg (hEach (k * n)).1, abs_of_nonneg (hEach 0).1]
      exact add_le_add (add_le_add (hEach (k * n)).2 (hEach 0).2)
        (periodicTriangleWeight_variation_le h (δ m) k n hn hδ hScale)
    refine hRaw.trans ?_
    have h₁ := mul_le_mul_of_nonneg_left hSquare (show 0 ≤ 4 * C by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hVar (show 0 ≤ C * Real.sqrt (δ m) / 2 by positivity)
    linarith
  have hδLimit : Tendsto δ atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_div_atTop_nhds_zero_nat h)
  have hSqrt : Tendsto (fun m ↦ Real.sqrt (δ m)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hδLimit
    change Tendsto (fun m ↦ Real.sqrt (δ m)) atTop (𝓝 (Real.sqrt 0)) at h
    rwa [Real.sqrt_zero] at h
  have hBoundLimit : Tendsto
      (fun m ↦ 4 * C * h * Real.sqrt ((k : ℝ) * h) + ((k : ℝ) + 1) * h * C * Real.sqrt (δ m)) atTop
      (𝓝 (4 * C * h * Real.sqrt ((k : ℝ) * h))) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (hSqrt.const_mul (((k : ℝ) + 1) * h * C))
  exact le_of_tendsto_of_tendsto hQLimit.norm hBoundLimit (Eventually.of_forall hFinite)

end ContinuousQuadrature

section ActualGridMoments

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
  (P : Measure Ω) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- A standard Gaussian random variable on the given probability space has
a fourth-moment representative with the norm of the standard Gaussian law. -/
theorem exists_lpFour_of_stdGaussian (W : Lp H 2 P) (hLaw : P.map W = stdGaussian H) :
    ∃ Z : Lp H 4 P, (Z : Ω → H) =ᵐ[P] W ∧
      ‖Z‖ = (eLpNorm (id : H → H) 4 (stdGaussian H)).toReal := by
  have hMeas : AEMeasurable W P := (Lp.aestronglyMeasurable W).aemeasurable
  have hGaussian : HasLaw (W : Ω → H) (stdGaussian H) P := ⟨hMeas, hLaw⟩
  have hMem : MemLp (W : Ω → H) 4 P :=
    hGaussian.memLp (IsGaussian.memLp_id (stdGaussian H) 4 (by norm_num))
  refine ⟨hMem.toLp W, MemLp.coeFn_toLp hMem, ?_⟩
  rw [Lp.norm_toLp]
  change (eLpNorm (id ∘ (W : Ω → H)) 4 P).toReal = _
  rw [← eLpNorm_map_measure (g := id) (by fun_prop) hMeas, hLaw]

omit [CompleteSpace H] in
/-- The fourth-moment drift norm depends only on the current law. -/
theorem lpFourDrift_norm_of_law (g : H → H) {L : ℝ≥0} (hLip : LipschitzWith L g)
    (X : Lp H 4 P) (π : Measure H) (hLaw : P.map X = π) :
    ‖lpFourDrift P g hLip X‖ = (eLpNorm g 4 π).toReal := by
  have hMeas : AEMeasurable X P := (Lp.aestronglyMeasurable X).aemeasurable
  have hg : AEStronglyMeasurable g (P.map X) := hLip.continuous.measurable.aestronglyMeasurable
  rw [Lp.norm_def, eLpNorm_congr_ae (lpFourDrift_coe P g hLip X)]
  change (eLpNorm (g ∘ (X : Ω → H)) 4 P).toReal = _
  rw [← eLpNorm_map_measure hg hMeas, hLaw]

end ActualGridMoments

section BrownianGrid

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P]

open ULA.Hilbert in
/-- The normalization of the actual Brownian innovations and the integral
solution's segment equations lift to `L⁴` on the same probability space. -/
theorem brownian_lpFour_grid_of_lpTwo
    (U : EuclideanSpace ℝ ι → ℝ) {L : ℝ≥0} (hLip : LipschitzWith L (gradient U))
    (initial : Lp (EuclideanSpace ℝ ι) 2 P)
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsPreBrownianReal (B i) P)
    (Y : ℝ → Lp (EuclideanSpace ℝ ι) 2 P) (hY : Continuous Y)
    (X : ℝ → Lp (EuclideanSpace ℝ ι) 4 P) (hX : Continuous X)
    {T h : ℝ} (hT : 0 ≤ T) (hh : 0 < h)
    (hYe : ∀ t ∈ Icc 0 T, Y t - initial =
      -(∫ s in 0..t, lpDrift P (gradient U) hLip (Y s)) + brownianLangevinNoise P B hB 0 t)
    (hMatch : ∀ t ∈ Icc 0 T, (X t : Ω → EuclideanSpace ℝ ι) =ᵐ[P] Y t)
    (hScalar : iIndepFun (fun p : ℕ × ι ↦ fun ω ↦ brownianEulerNoise P B hB h p.1 ω p.2) P)
    (hInitial : IndepFun initial (fun ω j ↦ brownianEulerNoise P B hB h j ω) P) :
    ∃ W : ℕ → Lp (EuclideanSpace ℝ ι) 4 P,
      IndepFun (X 0) (fun ω j ↦ W j ω) P ∧ iIndepFun (fun j ω ↦ W j ω) P ∧
      (∀ j, P.map (W j) = stdGaussian (EuclideanSpace ℝ ι)) ∧
      (∀ j, ‖W j‖ = (eLpNorm (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 4
        (stdGaussian (EuclideanSpace ℝ ι))).toReal) ∧
      (∀ j : ℕ, (((j + 1 : ℕ) : ℝ) * h) ≤ T → X (((j + 1 : ℕ) : ℝ) * h) = X ((j : ℝ) * h) -
        (∫ s in 0..h, lpFourDrift P (gradient U) hLip (X ((j : ℝ) * h + s))) +
          Real.sqrt (2 * h) • W j) := by
  let W₂ := brownianEulerNoise P B hB h
  obtain ⟨hInd, hLaw⟩ := brownianEulerNoise_vectorGaussian P B hB h hh hScalar
  have hNoise (j : ℕ) := exists_lpFour_of_stdGaussian P (W₂ j) (hLaw j)
  choose W hW hNorm using hNoise
  have hY0 : Y 0 = initial := by
    have he := hYe 0 ⟨le_rfl, hT⟩
    exact sub_eq_zero.mp (by simpa using he)
  have hInit : (X 0 : Ω → EuclideanSpace ℝ ι) =ᵐ[P] initial := by
    simpa only [hY0] using hMatch 0 ⟨le_rfl, hT⟩
  have hPath : (fun ω j ↦ W₂ j ω) =ᵐ[P] fun ω j ↦ W j ω := by
    filter_upwards [ae_all_iff.mpr (fun j ↦ (hW j).symm)] with ω hω
    exact funext hω
  refine ⟨W, hInitial.congr hInit.symm hPath, hInd.congr (fun j ↦ (hW j).symm),
    fun j ↦ (Measure.map_congr (hW j)).trans (hLaw j), hNorm, ?_⟩
  intro j hj
  let a : ℝ := (j : ℝ) * h
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hEnd : (((j + 1 : ℕ) : ℝ) * h) = a + h := by dsimp [a]; push_cast; ring
  have haj : a + h ≤ T := hEnd ▸ hj
  have hShift := lp_brownian_integral_shift P U L hLip initial B hB Y hY T hYe a h ha hh.le haj
    h ⟨hh.le, le_rfl⟩
  have hSeg : Y (a + h) = Y a -
      (∫ s in 0..h, lpDrift P (gradient U) hLip (Y (a + s))) + Real.sqrt (2 * h) • W₂ j := by
    rw [show brownianLangevinNoise P B hB a h = Real.sqrt (2 * h) • W₂ j from
      brownianEulerNoise_endpoint P B hB h hh j] at hShift
    calc
      Y (a + h) = Y a + (Y (a + h) - Y a) := by abel
      _ = _ := by rw [hShift]; abel
  have hWscale : ((Real.sqrt (2 * h) • W j : Lp (EuclideanSpace ℝ ι) 4 P) :
      Ω → EuclideanSpace ℝ ι) =ᵐ[P] (Real.sqrt (2 * h) • W₂ j : Lp (EuclideanSpace ℝ ι) 2 P) := by
    filter_upwards [Lp.coeFn_smul (Real.sqrt (2 * h)) (W j),
      Lp.coeFn_smul (Real.sqrt (2 * h)) (W₂ j), hW j] with ω hl hr hω
    rw [hl, hr, Pi.smul_apply, Pi.smul_apply, hω]
  rw [hEnd]
  have hLift := lpFour_integral_segment_eq_of_lpTwo P (gradient U) hLip
    (fun t ↦ X (a + t)) (fun t ↦ Y (a + t)) (by fun_prop) hh.le
    (Real.sqrt (2 * h) • W j) (Real.sqrt (2 * h) • W₂ j)
    (fun t ht ↦ hMatch (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    hWscale (by simpa only [add_zero] using hSeg)
  simpa only [add_zero] using hLift

/-- The drift increment constant uses the fourth moment of the stationary
score and the fourth moment of a standard Gaussian in the same space. -/
def stationaryBrownianDriftConstant (U : EuclideanSpace ℝ ι → ℝ) (L : ℝ≥0)
    (π : Measure (EuclideanSpace ℝ ι)) : ℝ :=
  (L : ℝ) * ((eLpNorm (gradient U) 4 π).toReal + Real.sqrt 2 *
    (eLpNorm (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 4
      (stdGaussian (EuclideanSpace ℝ ι))).toReal)

theorem stationaryBrownianDriftConstant_nonneg (U : EuclideanSpace ℝ ι → ℝ) (L : ℝ≥0)
    (π : Measure (EuclideanSpace ℝ ι)) : 0 ≤ stationaryBrownianDriftConstant U L π := by
  unfold stationaryBrownianDriftConstant
  positivity

open ULA.Hilbert in
/-- A stationary Brownian solution lifted to `L⁴` has order-square-root
increments of its Lipschitz drift on each actual Gaussian grid. -/
theorem stationary_brownian_lpFour_drift_grid_increment_le
    (U : EuclideanSpace ℝ ι → ℝ) {L : ℝ≥0} (hLip : LipschitzWith L (gradient U))
    (initial : Lp (EuclideanSpace ℝ ι) 2 P)
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsPreBrownianReal (B i) P)
    (Y : ℝ → Lp (EuclideanSpace ℝ ι) 2 P) (hY : Continuous Y)
    (X : ℝ → Lp (EuclideanSpace ℝ ι) 4 P) (hX : Continuous X)
    {T : ℝ} (hT : 0 ≤ T) (π : Measure (EuclideanSpace ℝ ι))
    (hYe : ∀ t ∈ Icc 0 T, Y t - initial =
      -(∫ s in 0..t, lpDrift P (gradient U) hLip (Y s)) + brownianLangevinNoise P B hB 0 t)
    (hMatch : ∀ t ∈ Icc 0 T, (X t : Ω → EuclideanSpace ℝ ι) =ᵐ[P] Y t)
    (hStationary : ∀ t ∈ Icc 0 T, P.map (Y t) = π)
    (hScalar : ∀ h, 0 < h → iIndepFun
      (fun p : ℕ × ι ↦ fun ω ↦ brownianEulerNoise P B hB h p.1 ω p.2) P)
    (hInitial : ∀ h, 0 < h → IndepFun initial (fun ω j ↦ brownianEulerNoise P B hB h j ω) P) :
    ∀ h, 0 < h → h ≤ 1 → ∀ j : ℕ, (((j + 1 : ℕ) : ℝ) * h) ≤ T →
      ‖lpFourDrift P (gradient U) hLip (X (((j + 1 : ℕ) : ℝ) * h)) -
        lpFourDrift P (gradient U) hLip (X ((j : ℝ) * h))‖ ≤
        stationaryBrownianDriftConstant U L π * Real.sqrt h := by
  let S := (eLpNorm (gradient U) 4 π).toReal
  let G := (eLpNorm (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 4
    (stdGaussian (EuclideanSpace ℝ ι))).toReal
  let g := lpFourDrift P (gradient U) hLip
  intro h hh hSmall j hj
  obtain ⟨W, _, _, _, hNorm, hStep⟩ := brownian_lpFour_grid_of_lpTwo P U hLip initial B hB
    Y hY X hX hT hh hYe hMatch (hScalar h hh) (hInitial h hh)
  let a := (j : ℝ) * h
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hEnd : (((j + 1 : ℕ) : ℝ) * h) = a + h := by dsimp [a]; push_cast; ring
  rw [hEnd] at hj ⊢
  have hScore (t : ℝ) (ht : t ∈ Icc 0 T) : ‖g (X t)‖ = S :=
    lpFourDrift_norm_of_law P (gradient U) hLip (X t) π
      ((Measure.map_congr (hMatch t ht)).trans (hStationary t ht))
  have hInt : ‖∫ s in 0..h, g (X (a + s))‖ ≤ S * h := by
    have hPoint (s : ℝ) (hs : s ∈ uIoc 0 h) : ‖g (X (a + s))‖ ≤ S := by
      rw [Set.uIoc_of_le hh.le] at hs
      exact (hScore _ ⟨by linarith [hs.1], by linarith [hs.2]⟩).le
    simpa only [sub_zero, abs_of_nonneg hh.le] using
      intervalIntegral.norm_integral_le_of_norm_le_const hPoint
  have hXStep : X (a + h) - X a = -(∫ s in 0..h, g (X (a + s))) + Real.sqrt (2 * h) • W j := by
    have he := hStep j (hEnd.symm ▸ hj)
    rw [hEnd] at he
    change X (a + h) = X a - (∫ s in 0..h, g (X (a + s))) + Real.sqrt (2 * h) • W j at he
    rw [he]
    abel
  have hSqrt : h ≤ Real.sqrt h := Real.le_sqrt_of_sq_le (by nlinarith)
  have hIncrement : ‖X (a + h) - X a‖ ≤ (S + Real.sqrt 2 * G) * Real.sqrt h := by
    rw [hXStep]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hNorm,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    change ‖∫ s in 0..h, g (X (a + s))‖ + Real.sqrt 2 * Real.sqrt h * G ≤ _
    nlinarith [hInt, mul_le_mul_of_nonneg_left hSqrt (show 0 ≤ S by positivity)]
  have hNormDrift := (lpFourDrift_lipschitz P (gradient U) hLip).dist_le_mul (X (a + h)) (X a)
  rw [dist_eq_norm, dist_eq_norm] at hNormDrift
  change _ ≤ ((L : ℝ) * (S + Real.sqrt 2 * G)) * Real.sqrt h
  exact hNormDrift.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hIncrement L.coe_nonneg)

end BrownianGrid

section HarrisEndpoint

variable {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]

/-- A squared radial moment bound controls the `L²` norm of the symmetric
synchronous-coupling weight. -/
theorem harris_weight_eLpNorm_le_of_squared_moment (μ : Measure H) [IsProbabilityMeasure μ]
    (center : H) (a β M : ℝ) (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (hMoment : (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - center) ^ 2) ∂μ) ≤ ENNReal.ofReal M) :
    eLpNorm (fun x ↦ 1 + β * harrisLyapunov a (x - center)) 2 μ ≤
      ENNReal.ofReal (1 + β * Real.sqrt M) := by
  let V : H → ℝ := fun x ↦ harrisLyapunov a (x - center)
  have hVCont : Continuous V := by dsimp [V, harrisLyapunov, harrisRadius]; fun_prop
  have hVMeas : AEStronglyMeasurable V μ := hVCont.measurable.aestronglyMeasurable
  have hV₀ (x : H) : 0 ≤ V x := Real.exp_nonneg _
  have hVBound : eLpNorm V 2 μ ≤ ENNReal.ofReal (Real.sqrt M) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hVMeas,
      ENNReal.toReal_ofNat, Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg hM (show 0 ≤ (1 / 2 : ℝ) by norm_num)]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    have hEq (x : H) : ‖V x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (V x ^ 2) := by
      rw [← ofReal_norm, Real.norm_of_nonneg (hV₀ x), ENNReal.rpow_two, ENNReal.ofReal_pow (hV₀ x)]
    simpa only [hEq] using hMoment
  change eLpNorm ((fun _ : H ↦ (1 : ℝ)) + β • V) 2 μ ≤ _
  refine (eLpNorm_add_le (p := 2) (by norm_num)).trans ?_
  rw [eLpNorm_const_smul, eLpNorm_const 1 (by norm_num) (NeZero.ne μ), measure_univ,
    ENNReal.one_rpow, mul_one]
  simp only [← ofReal_norm, Real.norm_of_nonneg hβ, norm_one, ENNReal.ofReal_one]
  change 1 + ENNReal.ofReal β * eLpNorm V 2 μ ≤ _
  rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul hβ, ENNReal.ofReal_one]
  exact add_le_add le_rfl (mul_le_mul_right hVBound _)

variable [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
  {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Fourth-moment quadrature on actual reversible grids and the two radial
moments imply the weighted cost of a stationary ULA block coupling. -/
theorem convex_ula_weighted_harris_block_defect_of_reversible_grids
    (U : H → ℝ) (L : ℝ≥0) (hConvex : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U))
    (X : ℝ → Lp H 4 P) (hX : Continuous X) (W : ℕ → Lp H 4 P) (k : ℕ)
    {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C) (hStep : (L : ℝ) * h ≤ 2) (hTime : (k : ℝ) * h ≤ 2)
    (hDiffusion : ∀ j < k, X (((j + 1 : ℕ) : ℝ) * h) = X ((j : ℝ) * h) -
      (∫ s in 0..h, lpFourDrift P (gradient U) hLip (X ((j : ℝ) * h + s))) + Real.sqrt (2 * h) • W j)
    (hIndependent : IndepFun (X 0) (fun ω j ↦ W j ω) P)
    (hInnovations : iIndepFun (fun j ω ↦ W j ω) P)
    (hGaussian : ∀ j, P.map (W j) = stdGaussian H)
    (π : Measure H) [IsProbabilityMeasure π]
    (hInitial : P.map (X 0) = π) (hStationary : P.map (X ((k : ℝ) * h)) = π)
    (hGrid : ∀ j ≤ k, ∀ n : ℕ, 0 < n → Nonempty (ReversibleObservableGrid P
      (fun i : ℕ ↦ lpFourDrift P (gradient U) hLip (X ((i : ℝ) * (h / (n : ℝ))))) (j * n)))
    (hIncrements : ∀ n : ℕ, 0 < n → ∀ i < k * n,
      ‖lpFourDrift P (gradient U) hLip (X (((i + 1 : ℕ) : ℝ) * (h / (n : ℝ)))) -
        lpFourDrift P (gradient U) hLip (X ((i : ℝ) * (h / (n : ℝ))))‖ ≤ C * Real.sqrt (h / (n : ℝ)))
    (center : H) (a β M : ℝ) (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (hTargetMoment : (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - center) ^ 2) ∂π) ≤ ENNReal.ofReal M)
    (hEulerMoment : (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - center) ^ 2)
      ∂((ulaLawStep U h)^[k] π)) ≤ ENNReal.ofReal M) :
    ∃ γ : Coupling ((ulaLawStep U h)^[k] π) π,
      (∫⁻ p : H × H, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 *
        (((1 + β * harrisLyapunov a (p.1 - center)) + (1 + β * harrisLyapunov a (p.2 - center))) / 2))
          ∂γ.joint) ≤ ENNReal.ofReal ((((1 + 2 * (L : ℝ)) * (4 * C * Real.sqrt 2)) * h) ^ 2 * (1 + β * Real.sqrt M)) := by
  let Y (j : ℕ) (s : ℝ) := X ((j : ℝ) * h + s)
  have hCONT (j : ℕ) (_ : j < k) : Continuous (Y j) := hX.comp (continuous_const.add continuous_id)
  have hEQ (j : ℕ) (hj : j < k) : Y (j + 1) 0 = Y j 0 -
      (∫ s in 0..h, lpFourDrift P (gradient U) hLip (Y j s)) + Real.sqrt (2 * h) • W j := by
    simpa only [Y, add_zero] using hDiffusion j hj
  have hQ (j : ℕ) (hj : j ≤ k) : ‖∑ i ∈ Finset.range j, ∫ s in 0..h,
      lpFourDrift P (gradient U) hLip (Y i s) - lpFourDrift P (gradient U) hLip (Y i 0)‖ ≤
      (4 * C * Real.sqrt 2) * h := by
    have hf := (lpFourDrift_lipschitz P (gradient U) hLip).continuous.comp hX
    have hq := lpFour_quadrature_le_of_reversible_grids P
      (fun t ↦ lpFourDrift P (gradient U) hLip (X t)) hf j hh hC (hGrid j hj)
      (fun n hn i hi ↦ hIncrements n hn i (hi.trans_le (Nat.mul_le_mul_right n hj)))
    refine (by simpa only [Y, add_zero] using hq : _ ≤ _).trans ?_
    have hT : (j : ℝ) * h ≤ 2 := (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh.le).trans hTime
    calc
      _ ≤ 4 * C * h * Real.sqrt 2 :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hT) (by positivity)
      _ = _ := by ring
  let w : H → ℝ := fun x ↦ 1 + β * harrisLyapunov a (x - center)
  have hw : Measurable w := by dsimp [w, harrisLyapunov, harrisRadius]; fun_prop
  have hj : P.map (Y 0 0) = π := by simpa only [Y, Nat.cast_zero, zero_mul, add_zero] using hInitial
  have hk : P.map (Y k 0) = π := by simpa only [Y, add_zero] using hStationary
  have hInd : IndepFun (Y 0 0) (fun ω j ↦ W j ω) P :=
    by simpa only [Y, Nat.cast_zero, zero_mul, add_zero] using hIndependent
  have := ulaLawStep_iterate_isProbability U L hLip h π k
  exact convex_ula_weighted_block_defect_of_fourth_quadrature P U L hConvex hU hLip Y W k hh.le
    (by positivity) (by positivity) hStep hTime hCONT hEQ hQ hInd hInnovations hGaussian
    π hj hk w hw (harris_weight_eLpNorm_le_of_squared_moment π center a β M hβ hM hTargetMoment)
    (harris_weight_eLpNorm_le_of_squared_moment _ center a β M hβ hM hEulerMoment)

end HarrisEndpoint

end ULA.Convex
