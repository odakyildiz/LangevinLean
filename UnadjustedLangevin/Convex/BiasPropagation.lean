import UnadjustedLangevin.Convex.Synchronous
import UnadjustedLangevin.Convex.Invariant
import UnadjustedLangevin.Convex.FirstOrder

set_option linter.style.header false

/-! # Propagating weighted coupling costs through actual ULA blocks -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ULA.Convex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- The checked synchronous distance estimate propagates a given initial
weighted root-mean-square cost into an ordinary Wasserstein bound. -/
theorem convex_ula_wasserstein_propagate_weighted
    (U : H → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U)) (h : ℝ)
    (j n : ℕ) (w : H → ℝ) (hw : Measurable w)
    {q r E : ℝ} (hq : 0 ≤ q) (hr : Real.sqrt q ≤ r) (hE : 0 ≤ E)
    (hSecant : ∀ x y : H, (∫⁻ ξ, ENNReal.ofReal
      (‖synchronousPosition U h x ξ n - synchronousPosition U h y ξ n‖ ^ 2)
        ∂synchronousGaussian) ≤
        ENNReal.ofReal (q ^ j * (‖x - y‖ ^ 2 * ((w x + w y) / 2))))
    (μ ν : Measure H) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (γ : Coupling μ ν)
    (hCost : (∫⁻ p : H × H, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 * ((w p.1 + w p.2) / 2))
      ∂γ.joint) ≤ ENNReal.ofReal (E ^ 2)) :
    wasserstein2 ((ulaLawStep U h)^[n] μ) ((ulaLawStep U h)^[n] ν) ≤
      ENNReal.ofReal (E * r ^ j) := by
  have hΦ := synchronousPosition_measurable U L hLip h n
  have hEstimate := wasserstein2_le_weighted_synchronous_endpoint synchronousGaussian γ
    (fun p ↦ synchronousPosition U h p.1 p.2 n) hΦ w hw (ENNReal.ofReal (q ^ j)) (by
      intro x y
      rw [← ENNReal.ofReal_mul (pow_nonneg hq j)]
      exact hSecant x y)
  rw [synchronousPosition_map U L hLip h n, synchronousPosition_map U L hLip h n] at hEstimate
  apply hEstimate.trans
  have hPowerBase : ENNReal.ofReal (q ^ j) *
      (∫⁻ p : H × H, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 * ((w p.1 + w p.2) / 2)) ∂γ.joint) ≤
      ENNReal.ofReal (q ^ j) * ENNReal.ofReal (E ^ 2) := by gcongr
  refine (ENNReal.rpow_le_rpow hPowerBase (by norm_num)).trans ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg hq j),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (pow_nonneg hq j) (sq_nonneg E)) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hSqrt (k : ℕ) : Real.sqrt (q ^ k) = Real.sqrt q ^ k := by
    induction k with
    | zero => simp
    | succ k hk => rw [pow_succ, Real.sqrt_mul (pow_nonneg hq k), hk, pow_succ]
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (pow_nonneg hq j), Real.sqrt_sq hE, hSqrt, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg q) hr j) hE

omit [CompleteSpace H] in
/-- Product coupling converts the two position moments into an explicit
weighted root-mean-square bound at the start of the synchronous evolution. -/
theorem convex_ula_product_coupling_weighted_cost
    (μ ν : Measure H) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (x₀ : H) (a β M₁ M₂ : ℝ) (ha : 0 < a) (hβ : 0 ≤ β) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hμ : (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2) ∂μ) ≤ ENNReal.ofReal M₁)
    (hν : (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2) ∂ν) ≤ ENNReal.ofReal M₂) :
    ∃ γ : Coupling μ ν,
      (∫⁻ z : H × H, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 *
        (((1 + β * harrisLyapunov a (z.1 - x₀)) + (1 + β * harrisLyapunov a (z.2 - x₀))) / 2))
        ∂γ.joint) ≤ ENNReal.ofReal
          (Real.sqrt (4 * (1 + β) / a ^ 2 * (M₁ + M₂)) ^ 2) := by
  let γ : Coupling μ ν :=
    ⟨μ.prod ν, by simp [Measure.map_fst_prod], by simp [Measure.map_snd_prod]⟩
  refine ⟨γ, (lintegral_harris_weighted_secant_cost_le γ a β ha hβ x₀).trans ?_⟩
  have hC : 0 ≤ 4 * (1 + β) / a ^ 2 := by positivity
  rw [Real.sq_sqrt (by positivity), ENNReal.ofReal_mul hC,
    ENNReal.ofReal_add hM₁ hM₂]
  gcongr

set_option maxHeartbeats 900000 in
-- The expanded transport, moment, and iteration expressions require extra elaboration fuel.
/-- Geometric propagation of an order-step weighted defect gives invariant
bias, convergence from any start with finite radial moment, and uniqueness among laws whose moment
is bounded by the uniform radial estimate. -/
theorem convex_ula_last_iterate_of_contracted_weighted_defect
    (U : H → ℝ) (L : ℝ≥0) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (π ν : Measure H)
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    {h a β q r D M : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hStep : (L : ℝ) * h ≤ 2)
    (ha : 0 < a) (hβ : 0 ≤ β) (hq : 0 ≤ q) (hrq : Real.sqrt q ≤ r)
    (hr : 0 < r) (hr₁ : r < 1) (hD : 0 ≤ D) (hM : 0 ≤ M) (x₀ : H)
    (hInv : ulaLawStep U h ν = ν)
    (hπ : (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2) ∂π) ≤ ENNReal.ofReal M)
    (hν : (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2) ∂ν) ≤ ENNReal.ofReal M)
    (hSecant : ∀ (j : ℕ) (x y : H), (∫⁻ ξ, ENNReal.ofReal
      (‖synchronousPosition U h x ξ (convexUlaBlockLength h * j) -
        synchronousPosition U h y ξ (convexUlaBlockLength h * j)‖ ^ 2) ∂synchronousGaussian) ≤
      ENNReal.ofReal (q ^ j * (‖x - y‖ ^ 2 *
        (((1 + β * harrisLyapunov a (x - x₀)) + (1 + β * harrisLyapunov a (y - x₀))) / 2))))
    (hDefect : ∃ γ : Coupling ((ulaLawStep U h)^[convexUlaBlockLength h] π) π,
      (∫⁻ z : H × H, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 *
        (((1 + β * harrisLyapunov a (z.1 - x₀)) + (1 + β * harrisLyapunov a (z.2 - x₀))) / 2))
        ∂γ.joint) ≤ ENNReal.ofReal ((D * h) ^ 2)) :
    wasserstein2 ν π ≤ ENNReal.ofReal (D * h / (1 - r)) ∧
    (∀ x : H, ∀ n : ℕ, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) π ≤
      ENNReal.ofReal ((Real.sqrt (4 * (1 + β) / a ^ 2 * (1 + M)) *
        Real.exp (a - Real.log r)) * Real.exp (a * ‖x - x₀‖) *
        Real.exp ((Real.log r / 2) * n * h) + D * h / (1 - r))) ∧
    (∀ μ : ProbabilityMeasure H, ulaLawStep U h (μ : Measure H) = (μ : Measure H) →
      (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2) ∂(μ : Measure H)) ≤ ENNReal.ofReal M →
      (μ : Measure H) = ν) ∧
    (∀ (μ : ProbabilityMeasure H) (M' : ℝ), 0 ≤ M' →
      (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2) ∂(μ : Measure H)) ≤ ENNReal.ofReal M' →
      ∀ n : ℕ, wasserstein2 ((ulaLawStep U h)^[n] (μ : Measure H)) π ≤
        ENNReal.ofReal (Real.sqrt (4 * (1 + β) / a ^ 2 * (M' + M)) *
          Real.exp (-Real.log r) * Real.exp ((Real.log r / 2) * n * h) + D * h / (1 - r))) := by
  let m := convexUlaBlockLength h
  let S := ulaLawStep U h
  let V (x : H) := harrisLyapunov a (x - x₀)
  let w (x : H) := 1 + β * V x
  have hw : Measurable w := by dsimp [w, V, harrisLyapunov, harrisRadius]; fun_prop
  let C := 4 * (1 + β) / a ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hνFixed (n : ℕ) : S^[n] ν = ν := Function.iterate_fixed hInv n
  have hMix (μ : Measure H) [IsProbabilityMeasure μ] {M' : ℝ} (hM' : 0 ≤ M')
      (hμ : (∫⁻ x, ENNReal.ofReal (V x ^ 2) ∂μ) ≤ ENNReal.ofReal M') (j : ℕ) :
      wasserstein2 (S^[m * j] μ) ν ≤ ENNReal.ofReal (Real.sqrt (C * (M' + M)) * r ^ j) := by
    obtain ⟨γ, hγ⟩ := convex_ula_product_coupling_weighted_cost μ ν x₀ a β M' M
      ha hβ hM' hM hμ hν
    have he := convex_ula_wasserstein_propagate_weighted U L hLip h j (m * j) w hw
      hq hrq (Real.sqrt_nonneg (C * (M' + M))) (hSecant j) μ ν γ hγ
    change wasserstein2 (S^[m * j] μ) (S^[m * j] ν) ≤ _ at he
    rw [hνFixed] at he
    exact he
  have hCauchy : Tendsto (fun j : ℕ ↦ wasserstein2 (S^[m * j] π) ν) atTop (𝓝 0) := by
    have hLim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr₁).const_mul
      (Real.sqrt (C * (M + M)))
    have hUpper := (ENNReal.continuous_ofReal.tendsto _).comp hLim
    change Tendsto (fun j : ℕ ↦ ENNReal.ofReal (Real.sqrt (C * (M + M)) * r ^ j))
      atTop (𝓝 (ENNReal.ofReal (Real.sqrt (C * (M + M)) * 0))) at hUpper
    rw [mul_zero, ENNReal.ofReal_zero] at hUpper
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
      (fun _ ↦ bot_le) (fun j ↦ hMix π hM hπ j)
  obtain ⟨γ, hγ⟩ := hDefect
  have hπm : IsProbabilityMeasure (S^[m] π) := ulaLawStep_iterate_isProbability U L hLip h π m
  have hGap (j : ℕ) :
      wasserstein2 (S^[m * (j + 1)] π) (S^[m * j] π) ≤ ENNReal.ofReal (D * h * r ^ j) := by
    have he := convex_ula_wasserstein_propagate_weighted U L hLip h j (m * j) w hw
      hq hrq (mul_nonneg hD hh.le) (hSecant j) (S^[m] π) π γ hγ
    rw [Nat.mul_succ, Function.iterate_add_apply]
    exact he
  have hbias : wasserstein2 ν π ≤ ENNReal.ofReal (D * h / (1 - r)) :=
    convex_ula_first_order_stationary_bias U L hLip hh.le hD hr.le hr₁ π ν m hGap hCauchy
  have hLast (μ : Measure H) [IsProbabilityMeasure μ] {M' : ℝ} (hM' : 0 ≤ M')
      (hμ : (∫⁻ x, ENNReal.ofReal (V x ^ 2) ∂μ) ≤ ENNReal.ofReal M') (n : ℕ) :
      wasserstein2 (S^[n] μ) π ≤ ENNReal.ofReal (Real.sqrt (C * (M' + M)) *
        Real.exp (-Real.log r) * Real.exp ((Real.log r / 2) * n * h) + D * h / (1 - r)) := by
    have hm := convex_ula_block_length_bounds hh hh₁
    have hlog : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr hr₁)
    let A := Real.sqrt (C * (M' + M))
    have hMixExp (j : ℕ) : wasserstein2 (S^[m * j] μ) ν ≤ ENNReal.ofReal (A *
        Real.exp (-(-Real.log r * (j : ℝ)))) := by
      rw [neg_mul, neg_neg, Real.exp_mul, Real.exp_log hr, Real.rpow_natCast]
      exact hMix μ hM' hμ j
    have hTransient := convex_ula_geometric_of_block_mixing U L hconv hU hLip hh hStep
      (Real.sqrt_nonneg _) hlog μ ν hInv m n hm.1 hm.2.2 hMixExp
    have := ulaLawStep_iterate_isProbability U L hLip h μ n
    apply (WassersteinMixing.wasserstein2_triangle (S^[n] μ) ν π).trans
    refine (add_le_add hTransient hbias).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      show -(-Real.log r / 2) * (n : ℝ) * h = (Real.log r / 2) * (n : ℝ) * h by ring]
  refine ⟨hbias, ?_, ?_, ?_⟩
  · intro x n
    let μ := Measure.dirac x
    have hμ : (∫⁻ z, ENNReal.ofReal (V z ^ 2) ∂μ) ≤ ENNReal.ofReal (V x ^ 2) := by
      rw [lintegral_dirac]
    have hCoeff : Real.sqrt (C * (V x ^ 2 + M)) ≤
        Real.sqrt (C * (1 + M)) * Real.exp a * Real.exp (a * ‖x - x₀‖) := by
      have hV : 1 ≤ V x := by
        dsimp [V, harrisLyapunov]
        exact Real.one_le_exp (by unfold harrisRadius; positivity)
      have hRad : harrisRadius (x - x₀) ≤ 1 + ‖x - x₀‖ := by
        unfold harrisRadius
        exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg (x - x₀)]⟩
      have hVup : V x ≤ Real.exp a * Real.exp (a * ‖x - x₀‖) := by
        dsimp [V, harrisLyapunov]
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hRad ha.le])
      calc
        _ ≤ Real.sqrt (C * (1 + M) * V x ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hC
          have hVV : 1 ≤ V x ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hVV hM]
        _ = Real.sqrt (C * (1 + M)) * V x := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (zero_le_one.trans hV)]
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hVup (Real.sqrt_nonneg _)
    apply (hLast μ (sq_nonneg (V x)) hμ n).trans
    apply ENNReal.ofReal_le_ofReal
    apply add_le_add _ le_rfl
    calc
      _ ≤ (Real.sqrt (C * (1 + M)) * Real.exp a * Real.exp (a * ‖x - x₀‖)) *
            Real.exp (-Real.log r) * Real.exp ((Real.log r / 2) * n * h) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (Real.exp_nonneg _))
          (Real.exp_nonneg _)
      _ = _ := by
        dsimp [C]
        rw [Real.exp_sub, Real.exp_neg]
        ring
  · intro μ hμFixed hμ
    have hDistZero : wasserstein2 (μ : Measure H) ν = 0 := by
      apply le_antisymm _ bot_le
      have hLim := (ENNReal.continuous_ofReal.tendsto _).comp
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr₁).const_mul (Real.sqrt (C * (M + M))))
      change Tendsto (fun j : ℕ ↦ ENNReal.ofReal (Real.sqrt (C * (M + M)) * r ^ j))
        atTop (𝓝 (ENNReal.ofReal (Real.sqrt (C * (M + M)) * 0))) at hLim
      rw [mul_zero, ENNReal.ofReal_zero] at hLim
      apply ge_of_tendsto' hLim
      intro j
      have hμFixS : S (μ : Measure H) = μ := hμFixed
      have hdist := hMix (μ : Measure H) hM hμ j
      rw [Function.iterate_fixed hμFixS] at hdist
      exact hdist
    let νP : ProbabilityMeasure H := ⟨ν, inferInstance⟩
    exact congrArg (fun p : ProbabilityMeasure H ↦ (p : Measure H))
      (eq_of_wasserstein2_eq_zero μ νP hDistZero)
  · intro μ M' hM' hμ n
    exact hLast μ hM' hμ n

end ULA.Convex
