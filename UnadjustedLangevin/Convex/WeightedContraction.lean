import UnadjustedLangevin.Convex.AveragedCurvature
import UnadjustedLangevin.Convex.Tangent

set_option linter.style.header false

/-!
# Mean-square contraction of the tangent Euler recursion

An averaged curvature lower bound can be used along any portion of the block
whose state marginals dominate a positive multiple of volume on the curvature ball.
-/

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

variable {Ω H : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- A compact lower bound for the state law yields an averaged bound for the
directional derivative of the gradient. -/
theorem convex_gradient_fderiv_expectation_lower (P : Measure Ω) [IsProbabilityMeasure P]
    (U : H → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (X : Ω → H) (hX : Measurable X)
    (u c : H) (R η κ : ℝ) (hκ : 0 ≤ κ)
    (hCurvature : η * ‖u‖ ^ 2 ≤ ∫ x in closedBall c R, ⟪u, fderiv ℝ (gradient U) x u⟫)
    (hDensity : ENNReal.ofReal κ • volume.restrict (closedBall c R) ≤ P.map X) :
    κ * η * ‖u‖ ^ 2 ≤ ∫ ω, ⟪u, fderiv ℝ (gradient U) (X ω) u⟫ ∂P := by
  let Q (x : H) := ⟪u, fderiv ℝ (gradient U) x u⟫
  have hQmeas : Measurable Q := (innerSL ℝ u).continuous.measurable.comp
    (measurable_fderiv_apply_const ℝ (gradient U) u)
  have hQnonneg (x : H) : 0 ≤ Q x :=
    convex_gradient_fderiv_inner_nonneg U L hL hconv hU hLip x u
  have hQupper (x : H) : Q x ≤ (L : ℝ) * ‖u‖ ^ 2 :=
    convex_gradient_fderiv_inner_le U L hLip x u
  have : IsProbabilityMeasure (P.map X) := by
    constructor
    rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]
  have hQintegrable : Integrable Q (P.map X) :=
    Integrable.of_bound hQmeas.aestronglyMeasurable _ (Filter.Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hQnonneg x)] using hQupper x)
  have hmono := integral_mono_measure hDensity (Filter.Eventually.of_forall hQnonneg) hQintegrable
  rw [integral_smul_measure, ENNReal.toReal_ofReal hκ, smul_eq_mul,
    integral_map hX.aemeasurable hQmeas.aestronglyMeasurable] at hmono
  calc
    _ = κ * (η * ‖u‖ ^ 2) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hCurvature hκ
    _ ≤ _ := hmono

/-- Lower bounds on the state laws throughout a positive portion of an Euler
block imply strict mean-square contraction in the initial tangent direction. -/
theorem convex_tangent_euler_mean_sq_contract (P : Measure Ω) [IsProbabilityMeasure P]
    (U : H → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 ≤ h) (hhL : h * L ≤ 1)
    (m : ℕ) (hmTime : (m : ℝ) * h ≤ 2) (I : Finset ℕ) (hI : I ⊆ Finset.range m)
    (hITime : (1 : ℝ) / 3 ≤ h * I.card)
    (X v : ℕ → Ω → H) (hX : ∀ i, Measurable (X i)) (hv : Measurable (v m))
    (u c : H) (R η κ : ℝ) (hη : 0 ≤ η) (hκ : 0 ≤ κ)
    (hCurvature : η * ‖u‖ ^ 2 ≤ ∫ x in closedBall c R, ⟪u, fderiv ℝ (gradient U) x u⟫)
    (hDensity : ∀ i ∈ I, ENNReal.ofReal κ • volume.restrict (closedBall c R) ≤ P.map (X i))
    (hInitial : ∀ᵐ ω ∂P, v 0 ω = u)
    (hStep : ∀ᵐ ω ∂P, ∀ i < m,
      v (i + 1) ω = v i ω - h • fderiv ℝ (gradient U) (X i ω) (v i ω)) :
    (∀ᵐ ω ∂P, ‖v m ω‖ ^ 2 ≤ ‖u‖ ^ 2) ∧
    (∫ ω, ‖v m ω‖ ^ 2 ∂P) ≤ (1 - (κ * η / (3 * (2 + 8 * (L : ℝ) ^ 2)))) * ‖u‖ ^ 2 := by
  let Q (x : H) := ⟪u, fderiv ℝ (gradient U) x u⟫
  have hQmeas : Measurable Q := (innerSL ℝ u).continuous.measurable.comp
    (measurable_fderiv_apply_const ℝ (gradient U) u)
  have hQnonneg (x : H) : 0 ≤ Q x :=
    convex_gradient_fderiv_inner_nonneg U L hL hconv hU hLip x u
  have hQupper (x : H) : Q x ≤ (L : ℝ) * ‖u‖ ^ 2 :=
    convex_gradient_fderiv_inner_le U L hLip x u
  have hpoint : ∀ᵐ ω ∂P, ‖v m ω‖ ^ 2 ≤ ‖u‖ ^ 2 ∧ h * (∑ i ∈ I, Q (X i ω)) ≤
      (2 + 8 * (L : ℝ) ^ 2) * (‖u‖ ^ 2 - ‖v m ω‖ ^ 2) := by
    filter_upwards [hInitial, hStep] with ω h0 hstep
    let A (i : ℕ) := fderiv ℝ (gradient U) (X i ω)
    have hcurv := tangent_euler_initial_curvature_le (fun i ↦ (A i).toLinearMap)
      (fun i ↦ v i ω) hh L.coe_nonneg hhL m hstep
      (fun i _ x ↦ convex_gradient_fderiv_inner_nonneg U L hL hconv hU hLip (X i ω) x)
      (fun i _ x ↦ convex_gradient_fderiv_inner_le U L hLip (X i ω) x)
      (fun i _ ↦ convex_gradient_fderiv_cocoercive U L hconv hU hLip (X i ω) (v i ω))
    change h * (∑ i ∈ Finset.range m, ⟪v 0 ω, A i (v 0 ω)⟫) ≤
      (2 + 2 * (L : ℝ) ^ 2 * (m * h) ^ 2) * (‖v 0 ω‖ ^ 2 - ‖v m ω‖ ^ 2) at hcurv
    rw [h0] at hcurv
    change h * (∑ i ∈ Finset.range m, Q (X i ω)) ≤ _ at hcurv
    have hnonneg : 0 ≤ ‖u‖ ^ 2 - ‖v m ω‖ ^ 2 := by
      have hleft : 0 ≤ h * (∑ i ∈ Finset.range m, Q (X i ω)) :=
        mul_nonneg hh (Finset.sum_nonneg fun i _ ↦ hQnonneg (X i ω))
      exact nonneg_of_mul_nonneg_right (hleft.trans hcurv) (by positivity)
    have hTimeSq : ((m : ℝ) * h) ^ 2 ≤ 4 := by
      simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
        pow_le_pow_left₀ (show 0 ≤ (m : ℝ) * h by positivity) hmTime 2
    have hcoef : 2 + 2 * (L : ℝ) ^ 2 * (m * h) ^ 2 ≤ 2 + 8 * (L : ℝ) ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hTimeSq
        (show 0 ≤ 2 * (L : ℝ) ^ 2 by positivity)]
    refine ⟨sub_nonneg.mp hnonneg, ?_⟩
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hI (fun i _ _ ↦ hQnonneg (X i ω))) hh).trans
      (hcurv.trans (mul_le_mul_of_nonneg_right hcoef hnonneg))
  refine ⟨hpoint.mono fun _ hω ↦ hω.1, ?_⟩
  have hVint : Integrable (fun ω ↦ ‖v m ω‖ ^ 2) P := Integrable.of_bound
    (hv.norm.pow_const 2).aestronglyMeasurable (‖u‖ ^ 2) (hpoint.mono fun ω hω ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v m ω‖)] using hω.1)
  have hQint (i : ℕ) : Integrable (fun ω ↦ Q (X i ω)) P :=
    Integrable.of_bound (hQmeas.comp (hX i)).aestronglyMeasurable _ (Filter.Eventually.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hQnonneg (X i ω))] using hQupper (X i ω))
  let C := 2 + 8 * (L : ℝ) ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hsum := integral_mono_ae
    ((integrable_finsetSum I (fun i _ ↦ hQint i)).const_mul h)
    (((integrable_const (‖u‖ ^ 2)).sub hVint).const_mul C)
    (hpoint.mono fun _ hω ↦ hω.2)
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ hQint i),
    integral_const_mul] at hsum
  dsimp only [Pi.sub_apply] at hsum
  rw [integral_sub (integrable_const _) hVint] at hsum
  simp only [integral_const, probReal_univ, one_smul] at hsum
  have hmeancurv (i : ℕ) (hi : i ∈ I) : κ * η * ‖u‖ ^ 2 ≤ ∫ ω, Q (X i ω) ∂P :=
    convex_gradient_fderiv_expectation_lower P U L hL hconv hU hLip (X i) (hX i)
      u c R η κ hκ hCurvature (hDensity i hi)
  have hbudget := Finset.sum_le_sum hmeancurv
  rw [Finset.sum_const, nsmul_eq_mul] at hbudget
  have hmin := mul_le_mul_of_nonneg_right hITime
    (show 0 ≤ κ * η * ‖u‖ ^ 2 by positivity)
  have hLower : (κ * η / 3) * ‖u‖ ^ 2 ≤ h * (∑ i ∈ I, ∫ ω, Q (X i ω) ∂P) := by
    nlinarith only [hmin, mul_le_mul_of_nonneg_left hbudget hh]
  have hfinal := hLower.trans hsum
  apply (mul_le_mul_iff_left₀ hC).mp
  calc
    (∫ ω, ‖v m ω‖ ^ 2 ∂P) * C ≤ ‖u‖ ^ 2 * C - (κ * η / 3) * ‖u‖ ^ 2 := by
      nlinarith only [hfinal]
    _ = _ := by
      change _ = (1 - κ * η / (3 * C)) * ‖u‖ ^ 2 * C
      field_simp [hC.ne']


/-- The Lyapunov weight coefficient for a uniform squared-distance loss on a sublevel. -/
def convexTangentWeight (γ B S δ : ℝ) : ℝ := δ / (2 * (1 + γ * S + B))

/-- The uniform contraction factor from the estimates inside and outside the sublevel. -/
def convexTangentRate (γ B S δ : ℝ) : ℝ :=
  let β := convexTangentWeight γ B S δ
  max (1 - δ / 2) ((1 + β * (γ * S + B)) / (1 + β * S))

/-- Combine strict contraction on a sublevel with drift outside it, with explicit constants. -/
theorem convex_tangent_weight_rate_explicit {γ B S δ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hB : 0 ≤ B) (hS : 0 < S)
    (hDrift : B < (1 - γ) * S) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let β := convexTangentWeight γ B S δ
    let q := convexTangentRate γ B S δ
    0 < β ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ s d loss : ℝ, 0 ≤ s → 0 ≤ d → loss ≤ d → (s ≤ S → loss ≤ (1 - δ) * d) →
        loss + β * (γ * s + B) * d ≤ q * (1 + β * s) * d := by
  let β := convexTangentWeight γ B S δ
  have hβ : 0 < β := by dsimp [β, convexTangentWeight]; positivity
  let qout := (1 + β * (γ * S + B)) / (1 + β * S)
  have hden : 0 < 1 + β * S := by positivity
  have hγout : γ ≤ qout := by
    dsimp [qout]
    apply (le_div_iff₀ hden).mpr
    nlinarith only [hγ₁, mul_nonneg hβ.le hB]
  have hqout : qout < 1 := by
    dsimp [qout]
    apply (div_lt_iff₀ hden).mpr
    nlinarith only [mul_lt_mul_of_pos_left hDrift hβ]
  have hqoutEq : qout * (1 + β * S) = 1 + β * (γ * S + B) := by
    dsimp [qout]
    field_simp [hden.ne']
  let q := convexTangentRate γ B S δ
  have hcore : 0 ≤ 1 - δ / 2 := by linarith only [hδ₁]
  have hqnonneg : 0 ≤ q := hcore.trans (le_max_left _ _)
  have hq : q < 1 := max_lt_iff.mpr ⟨by linarith only [hδ₀], hqout⟩
  refine ⟨hβ, hqnonneg, hq, ?_⟩
  intro s d loss hs hd hLoss hLossCompact
  by_cases hSmall : s ≤ S
  · have hβeq : β * (2 * (1 + γ * S + B)) = δ := by
      dsimp [β, convexTangentWeight]
      field_simp
    have hBd : β * (γ * s + B) ≤ δ / 2 := by
      have hMono := mul_le_mul_of_nonneg_right hSmall hγ₀
      nlinarith only [hβeq, hβ,
        mul_le_mul_of_nonneg_left hMono hβ.le]
    have hwd : (1 - δ / 2) ≤ q * (1 + β * s) := by
      have hle : 1 - δ / 2 ≤ q := le_max_left _ _
      nlinarith only [hle, mul_nonneg hqnonneg (mul_nonneg hβ.le hs)]
    have hBdD := mul_le_mul_of_nonneg_right hBd hd
    have hwdD := mul_le_mul_of_nonneg_right hwd hd
    nlinarith only [hLossCompact hSmall, hBdD, hwdD]
  · have hOut : 1 + β * (γ * s + B) ≤ qout * (1 + β * s) := by
      have hdiff : 0 ≤ β * (qout - γ) * (s - S) := by
        exact mul_nonneg (mul_nonneg hβ.le (sub_nonneg.mpr hγout))
          (sub_nonneg.mpr (le_of_not_ge hSmall))
      nlinarith only [hqoutEq, hdiff]
    have hw : 0 ≤ 1 + β * s := by positivity
    have hqOut : qout ≤ q := le_max_right _ _
    have hmon := hOut.trans (mul_le_mul_of_nonneg_right hqOut hw)
    nlinarith only [hLoss, mul_le_mul_of_nonneg_right hmon hd]


/-- Combine strict contraction on a sublevel of a Lyapunov function with a
Lyapunov drift outside it. The resulting rate is uniform in both regions. -/
theorem convex_tangent_weight_rate {γ B S δ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hB : 0 ≤ B) (hS : 0 < S)
    (hDrift : B < (1 - γ) * S) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ β q : ℝ, 0 < β ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ s d loss : ℝ, 0 ≤ s → 0 ≤ d → loss ≤ d → (s ≤ S → loss ≤ (1 - δ) * d) →
        loss + β * (γ * s + B) * d ≤ q * (1 + β * s) * d := by
  exact ⟨convexTangentWeight γ B S δ, convexTangentRate γ B S δ,
    convex_tangent_weight_rate_explicit hγ₀ hγ₁ hB hS hDrift hδ₀ hδ₁⟩

omit [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H] in
/-- A nonexpansive tangent, the sublevel estimate and state drift give
explicit weighted contraction. -/
theorem convex_tangent_lyapunov_weight_contract_explicit {γ B S δ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hB : 0 ≤ B) (hS : 0 < S)
    (hDrift : B < (1 - γ) * S) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let β := convexTangentWeight γ B S δ
    let q := convexTangentRate γ B S δ
    0 < β ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ (P : Measure Ω) [IsProbabilityMeasure P]
        (V : H → ℝ) (x u : H) (Y v : Ω → H),
        (∀ z, 0 ≤ V z) → Measurable v → Integrable (V ∘ Y) P →
        (∀ᵐ ω ∂P, ‖v ω‖ ^ 2 ≤ ‖u‖ ^ 2) →
        (V x ≤ S → (∫ ω, ‖v ω‖ ^ 2 ∂P) ≤ (1 - δ) * ‖u‖ ^ 2) →
        (∫ ω, V (Y ω) ∂P) ≤ γ * V x + B →
        (∫ ω, (1 + β * V (Y ω)) * ‖v ω‖ ^ 2 ∂P) ≤ q * (1 + β * V x) * ‖u‖ ^ 2 := by
  let β := convexTangentWeight γ B S δ
  obtain ⟨hβ, hq₀, hq₁, hscalar⟩ :=
    convex_tangent_weight_rate_explicit hγ₀ hγ₁ hB hS hDrift hδ₀ hδ₁
  refine ⟨hβ, hq₀, hq₁, ?_⟩
  intro P _ V x u Y v hV hvm hVint hpath hcompact hdrift
  have hvInt : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P :=
    Integrable.of_bound (hvm.norm.pow_const 2).aestronglyMeasurable _ (hpath.mono fun ω hω ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v ω‖)] using hω)
  have hVvInt : Integrable (fun ω ↦ V (Y ω) * ‖v ω‖ ^ 2) P :=
    (hVint.mul_const (‖u‖ ^ 2)).mono' (hVint.aestronglyMeasurable.mul hvInt.aestronglyMeasurable)
      (hpath.mono fun ω hω ↦ by
        have hmult := mul_le_mul_of_nonneg_left hω (hV (Y ω))
        simpa only [Function.comp_apply, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hV (Y ω)) (sq_nonneg _))] using hmult)
  have hMono := integral_mono_ae hVvInt (hVint.mul_const (‖u‖ ^ 2))
    (hpath.mono fun ω hω ↦ mul_le_mul_of_nonneg_left hω (hV (Y ω)))
  rw [integral_mul_const] at hMono
  have hMeanV := integral_mono_ae hvInt (integrable_const (‖u‖ ^ 2)) hpath
  simp only [integral_const, probReal_univ, one_smul] at hMeanV
  calc
    _ = ∫ ω, ‖v ω‖ ^ 2 + β * (V (Y ω) * ‖v ω‖ ^ 2) ∂P := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω ↦ by ring
    _ = (∫ ω, ‖v ω‖ ^ 2 ∂P) + β * (∫ ω, V (Y ω) * ‖v ω‖ ^ 2 ∂P) := by
      rw [integral_add hvInt (hVvInt.const_mul β), integral_const_mul]
    _ ≤ (∫ ω, ‖v ω‖ ^ 2 ∂P) + β * (γ * V x + B) * ‖u‖ ^ 2 := by
      have hδ := mul_le_mul_of_nonneg_right hdrift (sq_nonneg ‖u‖)
      nlinarith only [mul_le_mul_of_nonneg_left (hMono.trans hδ) hβ.le]
    _ ≤ _ := hscalar (V x) (‖u‖ ^ 2) _ (hV x) (sq_nonneg ‖u‖) hMeanV hcompact

omit [FiniteDimensional ℝ H] in
/-- A pathwise nonexpansive tangent, a strict second-moment estimate on a
sublevel, and a state drift estimate together give weighted contraction. -/
theorem convex_tangent_lyapunov_weight_contract {γ B S δ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hB : 0 ≤ B) (hS : 0 < S)
    (hDrift : B < (1 - γ) * S) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ β q : ℝ, 0 < β ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ (P : Measure Ω) [IsProbabilityMeasure P]
        (V : H → ℝ) (x u : H) (Y v : Ω → H),
        (∀ z, 0 ≤ V z) → Measurable v → Integrable (V ∘ Y) P →
        (∀ᵐ ω ∂P, ‖v ω‖ ^ 2 ≤ ‖u‖ ^ 2) →
        (V x ≤ S → (∫ ω, ‖v ω‖ ^ 2 ∂P) ≤ (1 - δ) * ‖u‖ ^ 2) →
        (∫ ω, V (Y ω) ∂P) ≤ γ * V x + B →
        (∫ ω, (1 + β * V (Y ω)) * ‖v ω‖ ^ 2 ∂P) ≤ q * (1 + β * V x) * ‖u‖ ^ 2 := by
  exact ⟨convexTangentWeight γ B S δ, convexTangentRate γ B S δ,
    convex_tangent_lyapunov_weight_contract_explicit hγ₀ hγ₁ hB hS hDrift hδ₀ hδ₁⟩

end ULA.Convex
