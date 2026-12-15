import UnadjustedLangevin.Convex.ScoreBiasFirst
import UnadjustedLangevin.Convex.ColdTheorem

set_option linter.style.header false

/-! # A first variation lower bound valid under A1

Every coefficient below the ratio of gradient energy to twice the L² norm
of the radial test derivative holds at sufficiently small steps. It also
constrains every step achieving persistent accuracy, including at cold starts.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ULA.Convex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A coefficient defined entirely by the target. -/
def scoreFirstSlope (U : E → ℝ) (c : E) :=
  scoreEnergy U / (2 * scoreDerivativeRMS U c)

private lemma score_asymp_scalar {I L K A h ε a : ℝ} (hk : 0 ≤ K)
    (hA : 0 ≤ A) (hh : 0 < h) (he : 0 < ε)
    (hs : ε * (2 * L * Real.sqrt I + 2 * a * K) < I - 2 * a * A)
    (hw : h * I / 2 ≤ (A + h * L * Real.sqrt I) * ε + K * ε ^ 2) :
    a * h < ε := by
  by_contra! hx
  have h₁ := mul_le_mul_of_nonneg_right hx hA
  have h₂ := mul_le_mul_of_nonneg_right hx (mul_nonneg hk he.le)
  linarith only [hw, h₁, h₂, mul_lt_mul_of_pos_left hs hh]

omit [NeZero d] in
private lemma score_asymp_lower {U : E → ℝ} (hU : A1 U) (c : E)
    {a : ℝ} (ha : 0 < a) (ha' : 2 * a * scoreDerivativeRMS U c < scoreEnergy U) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ h : ℝ, 0 < h →
        ∀ μ : Measure E, IsProbabilityMeasure μ → ∀ N : ℕ,
          (∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] μ) (gibbsMeasure U) ≤
            ENNReal.ofReal ε) → a * h < ε) ∧
      (∀ h : ℝ, 0 < h → a * h ≤ δ → ∀ ν : ProbabilityMeasure E,
        ulaLawStep U h ν = ν → ENNReal.ofReal (a * h) < wasserstein2 ν (gibbsMeasure U)) := by
  obtain ⟨hc, hu, ⟨L, hL, hl⟩, hz⟩ := hU
  have ht := (scoreSecantRMS_tendsto U L hc hu hl hz c).const_mul (2 * a)
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const ha').exists
  let K := (L : ℝ) + n
  let A := scoreSecantRMS U c K
  let I := scoreEnergy U
  let B := 2 * (L : ℝ) * Real.sqrt I + 2 * a * K
  have hk : (L : ℝ) ≤ K := le_add_of_nonneg_right (by positivity)
  have hK := hL.trans_le hk
  have hB : 0 < B := by unfold B; positivity
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hgap : 0 < I - 2 * a * A := sub_pos.mpr hn
  let δ := (I - 2 * a * A) / (2 * B)
  have hδ : 0 < δ := by unfold δ; positivity
  have hstep (ε : ℝ) (he : 0 < ε) (he' : ε ≤ δ) (h : ℝ) (hh : 0 < h)
      (μ : Measure E) [IsProbabilityMeasure μ] (N : ℕ)
      (hacc : ∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] μ) (gibbsMeasure U) ≤
        ENNReal.ofReal ε) : a * h < ε := by
    have hw := convex_ula_score_secant U L hc hu hl hz c μ hk hh he N hacc
    have hs : ε * B < I - 2 * a * A := by
      linarith only [(le_div_iff₀ (show 0 < 2 * B by positivity)).mp he', hgap]
    exact score_asymp_scalar hK.le hA hh he hs hw
  refine ⟨δ, hδ, fun ε he he' h hh μ hm N ↦ hstep ε he he' h hh μ N, ?_⟩
  intro h hh he ν hinv
  by_contra! hle
  apply (lt_irrefl (a * h))
  refine hstep _ (mul_pos ha hh) he h hh ν 0 ?_
  intro n _
  rw [Function.iterate_fixed hinv]
  exact hle

/-- The derivative norm is positive. If it vanished, the radial test would
force arbitrarily large linear slopes, contradicting the A1 upper bound. -/
theorem A1.scoreDerivativeRMS_pos {U : E → ℝ} (hU : A1 U) (c : E) :
    0 < scoreDerivativeRMS U c := by
  obtain ⟨⟨_, B, _, _, _, _, H, _, hB, _, _, _, _, hH, hb⟩, _⟩ := hU.ula_bounds c
  have hu' := hU
  obtain ⟨hc, hu, ⟨L, _, hl⟩, hz⟩ := hU
  have hi := scoreEnergy_pos U L hc hu hl hz
  by_contra! hj
  have hs : 2 * B * scoreDerivativeRMS U c < scoreEnergy U :=
    lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) hj) hi
  obtain ⟨δ, hδ, _, hsmall⟩ := score_asymp_lower hu' c hB hs
  let h := min H (δ / B)
  have hh : 0 < h := lt_min hH (div_pos hδ hB)
  obtain ⟨ν, hinv, _, _, hupper, _⟩ := hb h hh (min_le_left _ _)
  have hlim : B * h ≤ δ := by
    rw [mul_comm, ← le_div_iff₀ hB]
    exact min_le_right _ _
  exact (hsmall h hh hlim ν hinv).not_ge hupper

/-- The first variation bound for arbitrary targets. The same coefficient
works in the stationary limit and for any prescribed starting point. -/
theorem A1.ula_score_first {U : E → ℝ} (hU : A1 U) (c : E) :
    0 < scoreFirstSlope U c ∧ ∀ a : ℝ, 0 < a → a < scoreFirstSlope U c →
    ∃ δ : ℝ, 0 < δ ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ h : ℝ, 0 < h →
        ∀ μ : Measure E, IsProbabilityMeasure μ → ∀ N : ℕ,
          (∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] μ) (gibbsMeasure U) ≤
            ENNReal.ofReal ε) → a * h < ε) ∧
      (∀ h : ℝ, 0 < h → a * h ≤ δ → ∀ ν : ProbabilityMeasure E,
        ulaLawStep U h ν = ν → ENNReal.ofReal (a * h) < wasserstein2 ν (gibbsMeasure U)) := by
  have hj := hU.scoreDerivativeRMS_pos c
  have hi : 0 < scoreEnergy U := by
    obtain ⟨hc, hu, ⟨L, _, hl⟩, hz⟩ := hU
    exact scoreEnergy_pos U L hc hu hl hz
  unfold scoreFirstSlope
  refine ⟨by positivity, ?_⟩
  intro a ha ha'
  apply score_asymp_lower hU c ha
  linarith only [(lt_div_iff₀ (show 0 < 2 * scoreDerivativeRMS U c by positivity)).mp ha']

/-- For every quadratic with the Euler homogeneity identity, including
anisotropic quadratics, the first variation bound is √I/4. -/
theorem A1.scoreFirstSlope_quadratic {U : E → ℝ} (hU : A1 U) (c : E)
    (hq : ∀ y, ⟪gradient U y, y - c⟫ = 2 * (U y - U c)) :
    scoreFirstSlope U c = Real.sqrt (scoreEnergy U) / 4 := by
  obtain ⟨hc, hu, ⟨L, _, hl⟩, hz⟩ := hU
  have hi := scoreEnergy_pos U L hc hu hl hz
  have hr : scoreRadial U c = fun y ↦ 2 * (U y - U c) := funext hq
  have hd (y : E) : ‖fderiv ℝ (scoreRadial U c) y‖ ^ 2 = 4 * ‖gradient U y‖ ^ 2 := by
    rw [hr, fderiv_const_mul ((hu y).sub_const (U c)), fderiv_sub_const, norm_smul, gradient,
      LinearIsometryEquiv.norm_map]
    norm_num
    ring
  have he : scoreDerivativeRMS U c = 2 * Real.sqrt (scoreEnergy U) := by
    unfold scoreDerivativeRMS
    simp_rw [hd, integral_const_mul]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num [scoreEnergy]
  unfold scoreFirstSlope
  rw [he]
  have hp := Real.sqrt_pos.mpr hi
  field_simp
  nlinarith only [Real.sq_sqrt hi.le]

end ULA.Convex
