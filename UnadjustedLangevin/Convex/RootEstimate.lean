import UnadjustedLangevin.Convex.QuantitativeBounds
import UnadjustedLangevin.Convex.RootSecond

set_option linter.style.header false

/-! # Separate bias and transient constants for the weighted contraction

The block factor is the exact square root of the squared-distance factor.
Keeping the actual upper bound on the block duration improves the decay rate.
The starting distance affects the transient only.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

variable {ι : Type*} [Fintype ι] [Nonempty ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A stationary bias coefficient B and a separate transient prefactor A. -/
def RootBounds (U : E → ℝ) (x₀ : E) (a c A B cBias hmax : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ hmax → ∃ πh : ProbabilityMeasure E,
    ulaLawStep U h (πh : Measure E) = (πh : Measure E) ∧
    (∀ ν : ProbabilityMeasure E, ulaLawStep U h (ν : Measure E) = (ν : Measure E) → ν = πh) ∧
    wasserstein2 (πh : Measure E) (gibbsMeasure U) ≠ ⊤ ∧
    cBias * h ≤ wasserstein2Real (πh : Measure E) (gibbsMeasure U) ∧
    wasserstein2Real (πh : Measure E) (gibbsMeasure U) ≤ B * h ∧
    (∀ (x : E) (n : ℕ),
      wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≠ ⊤ ∧
      wasserstein2Real ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        A * Real.exp (a * ‖x - x₀‖) * Real.exp (-(c * (n : ℝ) * h)) + B * h)

/-- Decay over blocks of duration at most 1+hmax. -/
def rootDecay (q hmax : ℝ) : ℝ := -Real.log (Real.sqrt q) / (1 + hmax)

/-- Sum of the propagated stationary block errors. -/
def rootBias (L : ℝ≥0) (G β q M : ℝ) : ℝ :=
  convexUlaBlockError L G β M / (1 - Real.sqrt q)

/-- Starting prefactor before including the initial distance. -/
def rootStart (a β q M : ℝ) : ℝ :=
  Real.sqrt (4 * (1 + β) / a ^ 2 * (1 + M)) * Real.exp (a - Real.log (Real.sqrt q))

/-- The tangent-line bound on the second moment gives a stronger bias lower bound. -/
def rootLower (d : ℕ) (L : ℝ≥0) (a M : ℝ) : ℝ :=
  let S := (2 + 2 * Real.exp (-4) * M) / a ^ 2
  (d : ℝ) ^ 2 / (4 * (L : ℝ) * S * Real.sqrt S)

theorem rootLower_eq (d : ℕ) (L : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    rootLower d L a (Real.exp 4) = (d : ℝ) ^ 2 * a ^ 3 / (32 * (L : ℝ)) := by
  have hs : (2 + 2 * Real.exp (-4) * Real.exp 4) / a ^ 2 = (2 / a) ^ 2 := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, div_pow]
    norm_num
  dsimp only [rootLower]
  rw [hs, Real.sqrt_sq (by positivity)]
  by_cases hl : (L : ℝ) = 0
  · simp [hl]
  field_simp
  ring

private theorem root_clock {h hmax q : ℝ} (hh : 0 < h) (hle : h ≤ hmax)
    (hq : 0 < q) (hq₁ : q < 1) (n : ℕ) :
    Real.sqrt q ^ (n / convexUlaBlockLength h) ≤
      Real.exp (-Real.log (Real.sqrt q)) *
        Real.exp (-(rootDecay q hmax * (n : ℝ) * h)) := by
  let m := convexUlaBlockLength h
  let j := n / m
  have hm : 0 < m := Nat.ceil_pos.mpr (one_div_pos.mpr hh)
  have hH : 0 < 1 + hmax := by linarith
  have hr : 0 < Real.sqrt q := by positivity
  have hr₁ : Real.sqrt q < 1 := by simpa using Real.sqrt_lt_sqrt hq.le hq₁
  have hT : (m : ℝ) * h ≤ 1 + hmax := by
    have := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (one_div_pos.mpr hh).le).le hh.le
    rw [add_mul, div_mul_cancel₀ 1 hh.ne', one_mul] at this
    exact this.trans (by linarith)
  have hN : (n : ℝ) * h ≤ (1 + hmax) * ((j : ℝ) + 1) := by
    have hlt : (n : ℝ) ≤ (m : ℝ) * ((j : ℝ) + 1) := by
      exact_mod_cast (Nat.lt_mul_div_succ n hm).le
    calc
      _ ≤ ((m : ℝ) * ((j : ℝ) + 1)) * h := by gcongr
      _ = ((m : ℝ) * h) * ((j : ℝ) + 1) := by ring
      _ ≤ _ := by gcongr
  have hc : 0 < rootDecay q hmax := div_pos (neg_pos.mpr (Real.log_neg hr hr₁)) hH
  have hscale : rootDecay q hmax * (1 + hmax) = -Real.log (Real.sqrt q) :=
    div_mul_cancel₀ _ hH.ne'
  have hbound := mul_le_mul_of_nonneg_left hN hc.le
  rw [← mul_assoc (rootDecay q hmax) (1 + hmax), hscale] at hbound
  change Real.sqrt q ^ j ≤ _
  rw [← Real.exp_add, ← Real.rpow_natCast, Real.rpow_def_of_pos hr]
  apply Real.exp_le_exp.mpr
  linarith only [hbound]

omit [Nonempty ι] in
private theorem root_point_mixing (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h hmax a β q M : ℝ}
    (hh : 0 < h) (hle : h ≤ hmax) (hStep : (L : ℝ) * h ≤ 2)
    (ha : 0 < a) (hβ : 0 ≤ β) (hq : 0 < q) (hq₁ : q < 1) (hM : 0 ≤ M)
    (x₀ : E) (ν : Measure E) [IsProbabilityMeasure ν]
    (hInv : ulaLawStep U h ν = ν)
    (hν : (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2) ∂ν) ≤ ENNReal.ofReal M)
    (hSecant : ∀ (j : ℕ) (x y : E),
      (∫⁻ w, ENNReal.ofReal (‖synchronousPosition U h x w (convexUlaBlockLength h * j) -
          synchronousPosition U h y w (convexUlaBlockLength h * j)‖ ^ 2) ∂synchronousGaussian) ≤
        ENNReal.ofReal (q ^ j * (‖x - y‖ ^ 2 *
          (((1 + β * harrisLyapunov a (x - x₀)) + (1 + β * harrisLyapunov a (y - x₀))) / 2))))
    (x : E) (n : ℕ) :
    wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) ν ≤
      ENNReal.ofReal (rootStart a β q M * Real.exp (a * ‖x - x₀‖) *
        Real.exp (-(rootDecay q hmax * (n : ℝ) * h))) := by
  let V (x : E) := harrisLyapunov a (x - x₀)
  let w (x : E) := 1 + β * V x
  have hw : Measurable w := by dsimp [w, V, harrisLyapunov, harrisRadius]; fun_prop
  let C := 4 * (1 + β) / a ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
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
  let m := convexUlaBlockLength h
  let j := n / m
  let k := n % m
  have hDiv : k + m * j = n := Nat.mod_add_div _ _
  obtain ⟨γ, hγ⟩ := convex_ula_product_coupling_weighted_cost μ ν x₀ a β _ _
    ha hβ (sq_nonneg _) hM hμ hν
  have he := convex_ula_wasserstein_propagate_weighted U L hLip h j (m * j) w hw
    hq.le le_rfl (Real.sqrt_nonneg (C * (V x ^ 2 + M))) (hSecant j) μ ν γ hγ
  have := ulaLawStep_iterate_isProbability U L hLip h μ (m * j)
  rw [Function.iterate_fixed hInv] at he
  calc
    _ = wasserstein2 ((ulaLawStep U h)^[k] ((ulaLawStep U h)^[m * j] μ))
        ((ulaLawStep U h)^[k] ν) := by
      rw [Function.iterate_fixed hInv, ← Function.iterate_add_apply, hDiv]
    _ ≤ wasserstein2 ((ulaLawStep U h)^[m * j] μ) ν :=
      convex_ulaLawStep_iterate_wasserstein2_le U L hconv hU hLip hh.le hStep _ _ k
    _ ≤ _ := by
      apply he.trans
      apply ENNReal.ofReal_le_ofReal
      apply (mul_le_mul hCoeff (root_clock hh hle hq hq₁ n) (by positivity)
        (by positivity)).trans_eq
      dsimp only [rootStart, C]
      rw [Real.exp_sub, Real.exp_neg]
      ring

/-- The sharp geometric series and the exact block duration bound give
separate stationary and transient constants from weighted synchronous data. -/
theorem ula_root_estimates
    (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (x₀ : E) (G a β q M hmax : ℝ)
    (hG : stationaryBrownianDriftConstant U L (gibbsMeasure U) ≤ G) (hcrit : gradient U x₀ = 0)
    (ha : 0 < a) (hβ : 0 ≤ β) (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hM : 0 ≤ M)
    (hhmax : hmax ≤ 1 / 2) (hhmaxL : hmax * (L : ℝ) ≤ 1)
    (hπRadial : (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2) ∂gibbsMeasure U)
      ≤ ENNReal.ofReal M)
    (hEulerRadial : ∀ h, 0 < h → h ≤ hmax → ∀ n,
      (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2)
        ∂((ulaLawStep U h)^[n] (gibbsMeasure U))) ≤ ENNReal.ofReal M)
    (hInvariantRadial : ∀ h, 0 < h → h ≤ hmax →
      ∀ ν : ProbabilityMeasure E, ulaLawStep U h (ν : Measure E) = (ν : Measure E) →
      (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2) ∂(ν : Measure E)) ≤ ENNReal.ofReal M)
    (hExists : ∀ h, 0 < h → h ≤ hmax → ∃ ν : ProbabilityMeasure E,
      ulaLawStep U h (ν : Measure E) = (ν : Measure E))
    (hSecant : ∀ h, 0 < h → h ≤ hmax → ∀ (j : ℕ) (x y : E),
      (∫⁻ w, ENNReal.ofReal (‖synchronousPosition U h x w (convexUlaBlockLength h * j) -
          synchronousPosition U h y w (convexUlaBlockLength h * j)‖ ^ 2) ∂synchronousGaussian) ≤
        ENNReal.ofReal (q ^ j * (‖x - y‖ ^ 2 *
          (((1 + β * harrisLyapunov a (x - x₀)) + (1 + β * harrisLyapunov a (y - x₀))) / 2))))
    (hqpos : 0 < q) (hhpos : 0 < hmax) :
    0 < rootDecay q hmax ∧ 0 < rootStart a β q M ∧ 0 < rootBias L G β q M ∧
    0 < rootLower (Module.finrank ℝ E) L a M ∧
    RootBounds U x₀ a (rootDecay q hmax) (rootStart a β q M) (rootBias L G β q M)
      (rootLower (Module.finrank ℝ E) L a M) hmax := by
  let π := gibbsMeasure U
  have : IsProbabilityMeasure π :=
    isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  let r := Real.sqrt q
  have hr₀ : 0 < r := by unfold r; positivity
  have hr₁ : r < 1 := by simpa [r] using Real.sqrt_lt_sqrt hq₀ hq₁
  have hc : 0 < rootDecay q hmax :=
    div_pos (neg_pos.mpr (Real.log_neg hr₀ hr₁)) (by positivity)
  have hA : 0 < rootStart a β q M := by unfold rootStart; positivity
  let D₀ := (1 + 2 * (L : ℝ)) * (4 * stationaryBrownianDriftConstant U L π * Real.sqrt 2)
  have hD₀ : 0 ≤ D₀ := by
    dsimp only [D₀]
    have := stationaryBrownianDriftConstant_nonneg U L π
    positivity
  let R := 1 + β * Real.sqrt M
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hG₀ : 0 ≤ G := (stationaryBrownianDriftConstant_nonneg U L π).trans hG
  let D := convexUlaBlockError L G β M
  have hD : 0 ≤ D := by dsimp [D, convexUlaBlockError]; positivity
  have hDle : D₀ * Real.sqrt R ≤ D := by
    dsimp only [D₀, D, convexUlaBlockError]
    gcongr
  let S := (2 + 2 * Real.exp (-4) * M) / a ^ 2
  have hS : 0 < S := by dsimp [S]; positivity
  have hdim : 0 < (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  let cBias := rootLower (Module.finrank ℝ E) L a M
  have hCb : 0 < cBias := by
    change 0 < (Module.finrank ℝ E : ℝ) ^ 2 / (4 * (L : ℝ) * S * Real.sqrt S)
    positivity
  have hB : 0 ≤ rootBias L G β q M := div_nonneg hD (sub_nonneg.mpr hr₁.le)
  suffices hb : RootBounds U x₀ a (rootDecay q hmax) (rootStart a β q M)
      (rootBias L G β q M) cBias hmax by
    -- Strict positivity follows from the lower bias at the permitted ceiling.
    obtain ⟨_, _, _, _, lo, up, _⟩ := hb hmax hhpos le_rfl
    have hpos := lt_of_lt_of_le (mul_pos hCb hhpos) (lo.trans up)
    exact ⟨hc, hA, pos_of_mul_pos_left hpos hhpos.le, hCb, hb⟩
  intro h hh hle
  have hOne : h ≤ 1 := hle.trans (hhmax.trans (by norm_num))
  have hStep : (L : ℝ) * h ≤ 2 := by
    rw [mul_comm]
    exact ((mul_le_mul_of_nonneg_right hle L.coe_nonneg).trans hhmaxL).trans (by norm_num)
  let m := convexUlaBlockLength h
  have hmTime : (m : ℝ) * h ≤ 2 := (convex_ula_block_length_bounds hh hOne).2.2
  obtain ⟨ν, hInv⟩ := hExists h hh hle
  have hνRadial := hInvariantRadial h hh hle ν hInv
  obtain ⟨defect, hDefect⟩ :=
    convex_ula_gibbs_weighted_block_defect U L hU hconv hLip hZ m hh hOne hStep hmTime
      x₀ a β M hβ hM hπRadial (hEulerRadial h hh hle m)
  have hDefectLe : (D₀ * h) ^ 2 * R ≤ (D * h) ^ 2 := by
    calc
      _ = (D₀ * Real.sqrt R * h) ^ 2 := by
        symm
        calc
          _ = (D₀ * h) ^ 2 * (Real.sqrt R) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hR]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hDle hh.le) _
  obtain ⟨hBias, _, hUnique, _⟩ :=
    convex_ula_last_iterate_of_contracted_weighted_defect U L hconv hU hLip π (ν : Measure E)
      hh hOne hStep ha hβ hq₀ le_rfl hr₀ hr₁ hD hM x₀ hInv hπRadial hνRadial
      (hSecant h hh hle) ⟨defect, hDefect.trans (ENNReal.ofReal_le_ofReal hDefectLe)⟩
  have hπS := root_second_moment π x₀ a M ha hM hπRadial
  have hνS := root_second_moment (ν : Measure E) x₀ a M ha hM hνRadial
  have hνRadial₂ := hνRadial
  simp_rw [harrisLyapunov_sq] at hνRadial₂
  obtain ⟨hνL2, _⟩ := centered_sq_moment_le_of_radial_lyapunov (ν : Measure E)
    x₀ (2 * a) M (by positivity) hM hνRadial₂
  have hLower := convex_ula_invariant_wasserstein2Real_lower U L hL hconv hU hLip hZ
    x₀ hcrit h hh (ν : Measure E) hInv hνL2 S hS hνS hπS
  have hBias' : wasserstein2 (ν : Measure E) π ≤ ENNReal.ofReal (rootBias L G β q M * h) := by
    rw [mul_div_right_comm] at hBias
    exact hBias
  refine ⟨ν, hInv, ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBias', hLower,
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hB hh.le) hBias', ?_⟩
  · intro μ hμ
    exact ProbabilityMeasure.toMeasure_injective (hUnique μ hμ (hInvariantRadial h hh hle μ hμ))
  · intro x n
    have htrans := root_point_mixing U L hconv hU hLip hh hle hStep ha hβ hqpos hq₁ hM
      x₀ (ν : Measure E) hInv hνRadial (hSecant h hh hle) x n
    have := ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac x) n
    have htotal := (WassersteinMixing.wasserstein2_triangle
      ((ulaLawStep U h)^[n] (Measure.dirac x)) (ν : Measure E) π).trans (add_le_add htrans hBias')
    rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hB hh.le)] at htotal
    exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top htotal,
      ENNReal.toReal_le_of_le_ofReal (by positivity) htotal⟩

end ULA.Convex
