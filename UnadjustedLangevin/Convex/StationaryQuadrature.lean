import UnadjustedLangevin.Convex.Comparison
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

set_option linter.style.header false

/-!
# Stationary quadrature and the convex Euler comparison

For a stationary reversible diffusion, the integrated forward and backward
Itô formulas have the same drift term. Subtracting them leaves a difference
of weighted martingale increments. This file takes those integrated formulas,
orthogonality and the Itô moment bounds as inputs. It proves orthogonality
from conditional centering when a filtration is available, derives the
quadrature bound, and propagates it through the coupled Euler grid.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace ULA.Convex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The squared weight of a step's integrated martingale increment. -/
theorem stationary_quadrature_weight_integral (h : ℝ) :
    (∫ s in 0..h, (h - s) ^ 2) = h ^ 3 / 3 := by
  have heq : (fun s : ℝ ↦ (h - s) ^ 2) = fun s ↦ h ^ 2 - 2 * h * s + s ^ 2 := by
    ext s
    ring
  rw [heq, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
    integral_pow, sub_zero]
  · ring
  · exact intervalIntegrable_const
  · exact (continuous_const.mul continuous_id).intervalIntegrable 0 h
  · exact (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 h
  · exact (continuous_id.pow 2).intervalIntegrable 0 h

/-- Integrated Itô formulas and noise moments on a reversible grid.
The noise variables should be read in `L²`, where their inner products
represent expected pairings. The forward and backward terms need not be
orthogonal to one another. The forward weight `h - s` and the reverse weight
`s` have the same squared integral. -/
structure ReversibleQuadrature (increment : ℕ → H) (h varianceRate : ℝ) (k : ℕ) where
  drift : ℕ → H
  forward : ℕ → H
  backward : ℕ → H
  forward_eq : ∀ j < k, increment j = drift j + forward j
  backward_eq : ∀ j < k, -increment j = drift j + backward j
  forward_orthogonal : ∀ i j, i < j → j < k → inner ℝ (forward i) (forward j) = 0
  backward_orthogonal : ∀ i j, i < j → j < k → inner ℝ (backward i) (backward j) = 0
  forward_moment : ∀ j < k, ‖forward j‖ ^ 2 ≤ varianceRate * (∫ s in 0..h, (h - s) ^ 2)
  backward_moment : ∀ j < k, ‖backward j‖ ^ 2 ≤ varianceRate * (∫ s in 0..h, (h - s) ^ 2)

/-- An earlier adapted increment pairs to zero with a later increment
whose conditional expectation at the intervening boundary is zero.
The same fact applies in the backward filtration. -/
theorem lp_quadrature_inner_eq_zero_of_condExpL2 [CompleteSpace H] {Ω : Type*}
    [m : MeasurableSpace Ω] {mPast : MeasurableSpace Ω} {P : @Measure Ω m}
    (hPast : mPast ≤ m) (earlier later : Lp H 2 P)
    (hAdapted : AEStronglyMeasurable[mPast] earlier P)
    (hCentered : (condExpL2 H ℝ (μ := P) hPast later).1 = 0) :
    inner ℝ earlier later = 0 := by
  have hProjection := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) (μ := P) hPast later earlier hAdapted
  rw [hCentered, inner_zero_left] at hProjection
  rw [real_inner_comm later earlier, ← hProjection]

private theorem norm_sum_range_sq_of_orthogonal (F : ℕ → H) (k : ℕ)
    (hOrthogonal : ∀ i j, i < j → j < k → inner ℝ (F i) (F j) = 0) :
    ‖∑ j ∈ Finset.range k, F j‖ ^ 2 = ∑ j ∈ Finset.range k, ‖F j‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, norm_add_sq_real,
      ih (fun i j hij hj ↦ hOrthogonal i j hij (Nat.lt_succ_of_lt hj)), sum_inner]
    have hZero : (∑ j ∈ Finset.range k, inner ℝ (F j) (F k)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact hOrthogonal j k (Finset.mem_range.mp hj) (Nat.lt_succ_self k)
    rw [hZero]
    ring

/-- Drift cancellation, orthogonality, and the triangular weight yield the
bound for any prefix of the frozen-gradient quadrature. -/
theorem ReversibleQuadrature.norm_sum_le {increment : ℕ → H} {h varianceRate : ℝ} {k : ℕ}
    (data : ReversibleQuadrature increment h varianceRate k) (j : ℕ) (hj : j ≤ k) :
    ‖∑ i ∈ Finset.range j, increment i‖ ≤
      Real.sqrt (varianceRate * (j : ℝ) * h ^ 3 / 3) := by
  have hIdentity (i : ℕ) (hi : i ∈ Finset.range j) :
      increment i = (1 / 2 : ℝ) • (data.forward i - data.backward i) := by
    have hik := (Finset.mem_range.mp hi).trans_le hj
    calc
      increment i = (1 / 2 : ℝ) • (increment i - -increment i) := by
        rw [sub_neg_eq_add, ← two_smul ℝ, smul_smul]
        norm_num
      _ = (1 / 2 : ℝ) • (data.forward i - data.backward i) := by
        have hCancel : increment i - -increment i = data.forward i - data.backward i := by
          calc
            _ = (data.drift i + data.forward i) - (data.drift i + data.backward i) :=
              congrArg₂ (· - ·) (data.forward_eq i hik) (data.backward_eq i hik)
            _ = _ := add_sub_add_left_eq_sub _ _ _
        rw [hCancel]
  have hSum : (∑ i ∈ Finset.range j, increment i) =
      (1 / 2 : ℝ) • ((∑ i ∈ Finset.range j, data.forward i) -
        ∑ i ∈ Finset.range j, data.backward i) := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl hIdentity
  have hNoise (F : ℕ → H)
      (hOrthogonal : ∀ i ℓ, i < ℓ → ℓ < k → inner ℝ (F i) (F ℓ) = 0)
      (hMoment : ∀ i < k, ‖F i‖ ^ 2 ≤ varianceRate * (∫ s in 0..h, (h - s) ^ 2)) :
      ‖∑ i ∈ Finset.range j, F i‖ ≤ Real.sqrt (varianceRate * (j : ℝ) * h ^ 3 / 3) := by
    apply Real.le_sqrt_of_sq_le
    rw [norm_sum_range_sq_of_orthogonal F j
      (fun i ℓ hi hℓ ↦ hOrthogonal i ℓ hi (hℓ.trans_le hj))]
    calc
      _ ≤ ∑ _i ∈ Finset.range j, varianceRate * (∫ s in 0..h, (h - s) ^ 2) :=
        Finset.sum_le_sum (fun i hi ↦ hMoment i ((Finset.mem_range.mp hi).trans_le hj))
      _ = _ := by
        rw [stationary_quadrature_weight_integral, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        ring
  rw [hSum, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hTriangle := norm_sub_le (∑ i ∈ Finset.range j, data.forward i)
    (∑ i ∈ Finset.range j, data.backward i)
  linarith [hNoise data.forward data.forward_orthogonal data.forward_moment,
    hNoise data.backward data.backward_orthogonal data.backward_moment]

/-- The unregularized convex gradient step is nonexpansive in the lifted
Hilbert space. -/
theorem lp_convex_gradient_step_nonexpansive [CompleteSpace H] {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (U : H → ℝ) (L : ℝ≥0) (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 ≤ h)
    (hStep : (L : ℝ) * h ≤ 2) (X Y : Lp H 2 P) :
    ‖(X - h • lpDrift P (gradient U) hLip X) -
      (Y - h • lpDrift P (gradient U) hLip Y)‖ ≤ ‖X - Y‖ := by
  let G := lpDrift P (gradient U) hLip X - lpDrift P (gradient U) hLip Y
  have hDifference : (X - h • lpDrift P (gradient U) hLip X) -
      (Y - h • lpDrift P (gradient U) hLip Y) = X - Y - h • G := by
    dsimp [G]
    rw [smul_sub]
    abel
  rw [hDifference]
  apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg (X - Y))
  have hCoco := lp_convex_gradient_cocoercive P U L hconv hU hLip X Y
  change ‖G‖ ^ 2 ≤ (L : ℝ) * inner ℝ G (X - Y) at hCoco
  have hMono : 0 ≤ inner ℝ G (X - Y) := by
    by_cases hL : (L : ℝ) = 0
    · have hG : G = 0 := by
        apply norm_eq_zero.mp
        rw [hL, zero_mul] at hCoco
        nlinarith
      simp [hG]
    · exact nonneg_of_mul_nonneg_right ((sq_nonneg ‖G‖).trans hCoco)
        (lt_of_le_of_ne L.coe_nonneg (Ne.symm hL))
  rw [← pow_two, ← pow_two, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hh, mul_pow, real_inner_smul_right, real_inner_comm G (X - Y)]
  have hScale := mul_le_mul_of_nonneg_left hCoco (sq_nonneg h)
  have hStepScale := mul_le_mul_of_nonneg_right hStep (mul_nonneg hh hMono)
  nlinarith

/-- A uniform bound for accumulated quadrature errors controls the endpoint of
a nonexpansive Euler recursion. The argument works in any real normed space. -/
theorem convex_quadrature_grid_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E) {L : ℝ≥0} (hLip : LipschitzWith L g)
    (X Y R : ℕ → E) (k : ℕ) {h budget : ℝ} (hh : 0 ≤ h)
    (hNonexpansive : ∀ x y, ‖(x - h • g x) - (y - h • g y)‖ ≤ ‖x - y‖)
    (hInitial : X 0 = Y 0) (hRZero : R 0 = 0)
    (hBudget : ∀ j ≤ k, ‖R j‖ ≤ budget)
    (hStep : ∀ j < k, X (j + 1) - Y (j + 1) =
      (X j - h • g (X j)) - (Y j - h • g (Y j)) + (R (j + 1) - R j)) :
    ‖X k - Y k‖ ≤ (1 + (L : ℝ) * (k * h)) * budget := by
  let D (j : ℕ) := X j - Y j - R j
  have hStepBound (j : ℕ) (hj : j < k) :
      ‖D (j + 1)‖ ≤ ‖D j‖ + h * (L : ℝ) * budget := by
    let z := Y j + R j
    have hEq : D (j + 1) = ((X j - h • g (X j)) - (z - h • g z)) -
        h • (g z - g (Y j)) := by
      dsimp [D]
      rw [hStep j hj, smul_sub]
      conv_rhs => rw [show z = Y j + R j from rfl]
      abel
    have hZ : X j - z = D j := by dsimp [z, D]; abel
    have hShift : z - Y j = R j := by dsimp [z]; abel
    have hGrad : ‖g z - g (Y j)‖ ≤ (L : ℝ) * budget := by
      have h := hLip.dist_le_mul z (Y j)
      rw [dist_eq_norm, dist_eq_norm, hShift] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hBudget j hj.le) L.coe_nonneg)
    calc
      ‖D (j + 1)‖ ≤ ‖(X j - h • g (X j)) - (z - h • g z)‖ +
          ‖h • (g z - g (Y j))‖ := by rw [hEq]; exact norm_sub_le _ _
      _ ≤ ‖D j‖ + h * (L : ℝ) * budget := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh, mul_assoc]
        exact add_le_add (by simpa only [hZ] using hNonexpansive (X j) z)
          (mul_le_mul_of_nonneg_left hGrad hh)
  have hBound (j : ℕ) (hj : j ≤ k) : ‖D j‖ ≤ (j : ℝ) * (h * (L : ℝ) * budget) := by
    induction j with
    | zero => simp [D, hInitial, hRZero]
    | succ j ih =>
      have hjk : j < k := lt_of_lt_of_le (Nat.lt_succ_self j) hj
      have h := (hStepBound j hjk).trans (add_le_add (ih hjk.le) le_rfl)
      push_cast
      linarith
  have hSplit : X k - Y k = D k + R k := by dsimp [D]; abel
  rw [hSplit]
  calc
    ‖D k + R k‖ ≤ ‖D k‖ + ‖R k‖ := norm_add_le _ _
    _ ≤ (k : ℝ) * (h * (L : ℝ) * budget) + budget :=
      add_le_add (hBound k le_rfl) (hBudget k le_rfl)
    _ = _ := by ring

section Grid

variable [CompleteSpace H] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P]

/-- Endpoint coupling estimate for the fixed block started together. The
only stochastic quadrature input is `ReversibleQuadrature`, containing the
integrated forward and backward formulas and their weighted Itô bounds. -/
theorem lp_convex_stationary_quadrature_euler_le
    (U : H → ℝ) (L : ℝ≥0) (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U))
    (X : ℕ → Lp H 2 P) (Y : ℕ → ℝ → Lp H 2 P) (noise : ℕ → Lp H 2 P) (k : ℕ)
    {h varianceRate : ℝ} (hh : 0 ≤ h) (hVariance : 0 ≤ varianceRate)
    (hStep : (L : ℝ) * h ≤ 2) (hInitial : X 0 = Y 0 0)
    (hYContinuous : ∀ j < k, Continuous (Y j))
    (hEuler : ∀ j < k,
      X (j + 1) = X j - h • lpDrift P (gradient U) hLip (X j) + noise j)
    (hDiffusion : ∀ j < k, Y (j + 1) 0 = Y j 0 -
      (∫ s in 0..h, lpDrift P (gradient U) hLip (Y j s)) + noise j)
    (data : ReversibleQuadrature (fun j ↦ ∫ s in 0..h,
      lpDrift P (gradient U) hLip (Y j s) - lpDrift P (gradient U) hLip (Y j 0)) h varianceRate k) :
    ‖X k - Y k 0‖ ≤ (1 + (L : ℝ) * (k * h)) *
      (h * Real.sqrt (varianceRate * (k * h) / 3)) := by
  let g := lpDrift P (gradient U) hLip
  let increment (j : ℕ) := ∫ s in 0..h, g (Y j s) - g (Y j 0)
  let R (j : ℕ) := ∑ i ∈ Finset.range j, increment i
  have hBudget (j : ℕ) (hj : j ≤ k) :
      ‖R j‖ ≤ h * Real.sqrt (varianceRate * (k * h) / 3) := by
    have hCast : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hj
    have hScale : 0 ≤ varianceRate * h ^ 3 / 3 := by positivity
    calc
      ‖R j‖ ≤ Real.sqrt (varianceRate * (j : ℝ) * h ^ 3 / 3) := data.norm_sum_le j hj
      _ ≤ Real.sqrt (varianceRate * (k : ℝ) * h ^ 3 / 3) := by
        apply Real.sqrt_le_sqrt
        nlinarith [mul_le_mul_of_nonneg_right hCast hScale]
      _ = h * Real.sqrt (varianceRate * (k * h) / 3) := by
        have hFactor : varianceRate * (k : ℝ) * h ^ 3 / 3 =
            h ^ 2 * (varianceRate * (k * h) / 3) := by ring
        rw [hFactor, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh]
  refine convex_quadrature_grid_error_le g (lpDrift_lipschitz P (gradient U) hLip)
    X (fun j ↦ Y j 0) R k hh
    (lp_convex_gradient_step_nonexpansive P U L hconv hU hLip hh hStep) hInitial
    (by simp [R]) hBudget ?_
  intro j hj
  have hIntegral : increment j = (∫ s in 0..h, g (Y j s)) - h • g (Y j 0) := by
    have hIntegrable : IntervalIntegrable (fun s ↦ g (Y j s)) volume 0 h :=
      ((lpDrift_lipschitz P (gradient U) hLip).continuous.comp
        (hYContinuous j hj)).intervalIntegrable 0 h
    dsimp [increment]
    rw [intervalIntegral.integral_sub hIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero]
  have hR : R (j + 1) - R j = increment j := by
    simp [R, Finset.sum_range_succ]
  rw [hEuler j hj, hDiffusion j hj, hR, hIntegral]
  dsimp [g]
  abel

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- If the reference grid endpoint has law `π`, the fixed-block `L²`
comparison gives the corresponding Wasserstein bound with the same constant. -/
theorem wasserstein2_convex_stationary_quadrature_le
    (U : H → ℝ) (L : ℝ≥0) (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U))
    (X : ℕ → Lp H 2 P) (Y : ℕ → ℝ → Lp H 2 P) (noise : ℕ → Lp H 2 P) (k : ℕ)
    {h varianceRate : ℝ} (hh : 0 ≤ h) (hVariance : 0 ≤ varianceRate)
    (hStep : (L : ℝ) * h ≤ 2) (hInitial : X 0 = Y 0 0)
    (hYContinuous : ∀ j < k, Continuous (Y j))
    (hEuler : ∀ j < k,
      X (j + 1) = X j - h • lpDrift P (gradient U) hLip (X j) + noise j)
    (hDiffusion : ∀ j < k, Y (j + 1) 0 = Y j 0 -
      (∫ s in 0..h, lpDrift P (gradient U) hLip (Y j s)) + noise j)
    (data : ReversibleQuadrature (fun j ↦ ∫ s in 0..h,
      lpDrift P (gradient U) hLip (Y j s) - lpDrift P (gradient U) hLip (Y j 0)) h varianceRate k)
    (π : Measure H) [IsProbabilityMeasure π] (hStationary : P.map (Y k 0) = π) :
    wasserstein2Real (P.map (X k)) π ≤ (1 + (L : ℝ) * (k * h)) *
      (h * Real.sqrt (varianceRate * (k * h) / 3)) := by
  rw [← hStationary]
  exact (wasserstein2_le_Lp_cost_real P (X k) (Y k 0)).trans
    (lp_convex_stationary_quadrature_euler_le P U L hconv hU hLip X Y noise k
      hh hVariance hStep hInitial hYContinuous hEuler hDiffusion data)

end Grid

end ULA.Convex
