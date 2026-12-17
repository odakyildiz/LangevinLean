import UnadjustedLangevin.Convex.GridQuadrature
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Pi

set_option linter.style.header false

/-! # Explicit fourth-moment bound for the stationary drift increments -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace ULA.Convex

private theorem eLpNorm_four_toReal_le_of_lintegral
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] (μ : Measure Ω)
    (f : Ω → H) (hf : AEStronglyMeasurable f μ) {A : ℝ} (hA : 0 ≤ A)
    (h : (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 4) ∂μ) ≤ ENNReal.ofReal A) :
    (eLpNorm f 4 μ).toReal ≤ A ^ (1 / 4 : ℝ) := by
  have hBound : eLpNorm f 4 μ ≤ ENNReal.ofReal (A ^ (1 / 4 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf,
      ENNReal.toReal_ofNat,
      ← ENNReal.ofReal_rpow_of_nonneg hA (show 0 ≤ (1 / 4 : ℝ) by norm_num)]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    have hEq (x : Ω) : ‖f x‖ₑ ^ (4 : ℝ) = ENNReal.ofReal (‖f x‖ ^ 4) := by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.rpow_natCast _ 4
    simpa only [hEq] using h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

section Score

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- The fourth-moment norm of the score is controlled by an exponential
radial moment about a critical point. -/
theorem convex_score_eLpNorm_four_le_of_radial (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (μ : Measure H) (center : H)
    (hCrit : gradient U center = 0) (b M : ℝ) (hb : 0 < b) (hM : 0 ≤ M)
    (hm : (∫⁻ x, ENNReal.ofReal (harrisLyapunov b (x - center)) ∂μ) ≤ ENNReal.ofReal M) :
    (eLpNorm (gradient U) 4 μ).toReal ≤ ((L : ℝ) / b) * ((24 * M) ^ (1 / 4 : ℝ)) := by
  let B := (L : ℝ) / b
  let K := B ^ 4 * 24
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hPoint (x : H) : ‖gradient U x‖ ^ 4 ≤ K * harrisLyapunov b (x - center) := by
    have hLipx := hLip.dist_le_mul x center
    rw [hCrit, dist_zero_right, dist_eq_norm] at hLipx
    have hLen : ‖gradient U x‖ ≤ B * (b * harrisRadius (x - center)) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hb.ne']
      exact hLipx.trans (mul_le_mul_of_nonneg_left (norm_le_harrisRadius _) L.coe_nonneg)
    have hScale := pow_le_pow_left₀ (norm_nonneg _) hLen 4
    rw [mul_pow] at hScale
    have hExp := Real.pow_div_factorial_le_exp (b * harrisRadius (x - center))
      (mul_nonneg hb.le (zero_le_one.trans (one_le_harrisRadius _))) 4
    norm_num [Nat.factorial] at hExp
    have hPower := (div_le_iff₀ (by norm_num : (0 : ℝ) < 24)).mp hExp
    exact hScale.trans (by
      dsimp [K, harrisLyapunov]
      rw [mul_assoc, mul_comm (24 : ℝ)]
      exact mul_le_mul_of_nonneg_left hPower (by positivity))
  have hMoment : (∫⁻ x, ENNReal.ofReal (‖gradient U x‖ ^ 4) ∂μ) ≤
      ENNReal.ofReal (K * M) := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal K * ENNReal.ofReal (harrisLyapunov b (x - center)) ∂μ := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal (‖gradient U x‖ ^ 4) ≤
          ENNReal.ofReal K * ENNReal.ofReal (harrisLyapunov b (x - center))
        rw [← ENNReal.ofReal_mul hK]
        exact ENNReal.ofReal_le_ofReal (hPoint x)
      _ = ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal (harrisLyapunov b (x - center)) ∂μ := by
        rw [lintegral_const_mul _ (by unfold harrisLyapunov harrisRadius; fun_prop)]
      _ ≤ _ := (mul_le_mul_right hm _).trans_eq ((ENNReal.ofReal_mul hK).symm)
  refine (eLpNorm_four_toReal_le_of_lintegral μ (gradient U) (A := K * M)
    hLip.continuous.aestronglyMeasurable (by positivity) hMoment).trans_eq ?_
  change (B ^ 4 * 24 * M) ^ (1 / 4 : ℝ) = B * ((24 * M) ^ (1 / 4 : ℝ))
  rw [mul_assoc, Real.mul_rpow (by positivity : 0 ≤ B ^ 4) (by positivity),
    ← Real.rpow_natCast_mul hB 4]
  norm_num

end Score

private theorem scalar_stdGaussian_fourth_moment :
    (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1) = 3 := by
  let F (t : ℝ) := Real.exp (t ^ 2 / 2)
  have hF (t : ℝ) : HasDerivAt F (t * F t) t := by
    convert (((hasDerivAt_id t).pow 2).div_const 2).exp using 1
    · simp [F, id]
    · simp [F, id]; ring
  have h₁ : deriv F = fun t ↦ t * F t := funext fun t ↦ (hF t).deriv
  have h₂ : deriv (fun t ↦ t * F t) = fun t ↦ (1 + t ^ 2) * F t := by
    ext t
    have h : HasDerivAt (fun u ↦ u * F u) _ t := (hasDerivAt_id t).mul (hF t)
    rw [h.deriv]
    dsimp
    ring
  have h₃ : deriv (fun t ↦ (1 + t ^ 2) * F t) = fun t ↦ (3 * t + t ^ 3) * F t := by
    ext t
    have h : HasDerivAt (fun u ↦ (1 + u ^ 2) * F u) _ t :=
      (((hasDerivAt_id t).pow 2).const_add 1).mul (hF t)
    rw [h.deriv]
    dsimp
    ring
  have h₄ : deriv (fun t ↦ (3 * t + t ^ 3) * F t) =
      fun t ↦ (3 + 6 * t ^ 2 + t ^ 4) * F t := by
    ext t
    have h : HasDerivAt (fun u ↦ (3 * u + u ^ 3) * F u) _ t :=
      (((hasDerivAt_id t).const_mul 3).add ((hasDerivAt_id t).pow 3)).mul (hF t)
    rw [h.deriv]
    dsimp
    ring
  calc
    _ = iteratedDeriv 4 (mgf (fun x : ℝ ↦ x) (gaussianReal 0 1)) 0 :=
      (iteratedDeriv_mgf_zero (by simp) 4).symm
    _ = iteratedDeriv 4 F 0 := by simp [mgf_fun_id_gaussianReal, F]
    _ = 3 := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h₁,
        h₂, h₃, h₄]
      norm_num [F]

section Euclidean

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The fourth-moment norm of a standard Gaussian is bounded by the
scalar fourth-moment norm times the square root of the dimension. -/
theorem stdGaussian_eLpNorm_four_le :
    (eLpNorm (id : E → E) 4 (stdGaussian E)).toReal ≤
      (3 * (Fintype.card ι : ℝ) ^ 2) ^ (1 / 4 : ℝ) := by
  classical
  let Q := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
  let d := Fintype.card ι
  have hScalar : (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂gaussianReal 0 1) = 3 := by
    have hInt : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) := by
      have hLp : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) :=
        IsGaussian.memLp_id _ _ (by norm_num)
      have hAbs (x : ℝ) : |x| ^ 4 = x ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
      simpa only [id_eq, Real.norm_eq_abs, hAbs]
        using hLp.integrable_norm_pow' (p := 4)
    rw [← ofReal_integral_eq_lintegral_ofReal hInt
      (Filter.Eventually.of_forall (fun x : ℝ ↦ by positivity : ∀ x : ℝ, 0 ≤ x ^ 4)),
      scalar_stdGaussian_fourth_moment]
    norm_num
  have hCoeff (i : ι) : (∫⁻ z : ι → ℝ, ENNReal.ofReal (z i ^ 4) ∂Q) = 3 := by
    have hMap := (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).map_eq
    calc
      _ = ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂(Q.map (fun z ↦ z i)) := by
        rw [lintegral_map (by fun_prop) (by fun_prop)]
      _ = _ := by rw [hMap, hScalar]
  refine eLpNorm_four_toReal_le_of_lintegral (stdGaussian E) id
    continuous_id.aestronglyMeasurable (by positivity) ?_
  rw [← map_pi_eq_stdGaussian, lintegral_map (by fun_prop) (by fun_prop)]
  calc
    _ ≤ ∫⁻ z : ι → ℝ, (d : ℝ≥0∞) * ∑ i, ENNReal.ofReal (z i ^ 4) ∂Q := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal (‖WithLp.toLp 2 z‖ ^ 4) ≤
        (d : ℝ≥0∞) * ∑ i, ENNReal.ofReal (z i ^ 4)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
      apply ENNReal.ofReal_le_ofReal
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, EuclideanSpace.real_norm_sq_eq]
      simpa only [d, Finset.card_univ, WithLp.ofLp_toLp, pow_mul] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : ι ↦ z i ^ 2))
    _ = (d : ℝ≥0∞) * ∑ i, ∫⁻ z : ι → ℝ, ENNReal.ofReal (z i ^ 4) ∂Q := by
      rw [lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ (fun _ _ ↦ by fun_prop)]
    _ = _ := by
      simp only [hCoeff, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, d]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
        ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      norm_num
      ring

/-- A dimension-dependent bound on the drift-increment constant using the
radial exponential moment at exponent \(\,b\). -/
def convexUlaDriftGridCap (d : ℕ) (L : ℝ≥0) (b M : ℝ) : ℝ :=
  (L : ℝ) * (((L : ℝ) / b) * ((24 * M) ^ (1 / 4 : ℝ)) +
    Real.sqrt 2 * ((3 * (d : ℝ) ^ 2) ^ (1 / 4 : ℝ)))

/-- An exponential Gibbs radius moment gives a numerical ceiling on the
stationary drift-increment constant. -/
theorem stationaryBrownianDriftConstant_le_of_radial (U : E → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (center : E) (hCrit : gradient U center = 0)
    (b M : ℝ) (hb : 0 < b) (hM : 0 ≤ M)
    (hm : (∫⁻ x, ENNReal.ofReal (harrisLyapunov b (x - center)) ∂gibbsMeasure U) ≤
      ENNReal.ofReal M) :
    stationaryBrownianDriftConstant U L (gibbsMeasure U) ≤
      convexUlaDriftGridCap (Fintype.card ι) L b M := by
  unfold stationaryBrownianDriftConstant convexUlaDriftGridCap
  gcongr
  · exact convex_score_eLpNorm_four_le_of_radial U L hLip _ center hCrit b M hb hM hm
  · exact stdGaussian_eLpNorm_four_le

end Euclidean

end ULA.Convex
