import UnadjustedLangevin.Convex.IterationComplexity

set_option linter.style.header false

/-! # Dimension dependence of the compact-set contraction

The explicit bound on the reciprocal contraction gap uses a common majorant
`P` for the inverse unit ball volume, the coercivity radius and the smoothness.
The large exponential enters through the Gaussian density on the sublevel.
-/

noncomputable section

open MeasureTheory Metric
open scoped NNReal

namespace ULA.Convex

local notation "E" d => EuclideanSpace ℝ (Fin d)

private theorem secant_sum {x y P : ℝ} {n : ℕ}
    (hP : 10000 ≤ P) (hx : x ≤ P ^ n) (hy : y ≤ P ^ n) : x + y ≤ P ^ (n + 1) := by
  rw [pow_succ]
  have h : 0 ≤ P := by linarith only [hP]
  exact (add_le_add hx hy).trans (by rw [← mul_two]; gcongr; linarith only [hP])

private theorem secant_exp {x y P : ℝ} {n : ℕ} (hP : 10000 ≤ P)
    (hx : x ≤ P ^ n) (hy : y ≤ Real.exp (P ^ n)) (hy₀ : 0 ≤ y) :
    x * y ≤ Real.exp (P ^ (n + 1)) := by
  have hx' : x ≤ Real.exp (P ^ n) := by linarith only [hx, Real.add_one_le_exp (P ^ n)]
  apply (mul_le_mul hx' hy hy₀ (Real.exp_nonneg _)).trans
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (secant_sum hP le_rfl le_rfl)

private theorem secant_density (d : ℕ) (L P R : ℝ)
    (hP : 10000 ≤ P) (hd : (d : ℝ) ≤ P)
    (hL₀ : 0 ≤ L) (hL : L ≤ P) (hR₀ : 0 ≤ R) (hR : R ≤ P ^ 25) :
    0 < convexULABlockDensityLower (E d) L R ∧
    (convexULABlockDensityLower (E d) L R)⁻¹ ≤ Real.exp (P ^ 55) := by
  have hP₁ : 1 ≤ P := by linarith only [hP]
  have hP₀ := zero_lt_one.trans_le hP₁
  have hsq : R ^ 2 ≤ P ^ 50 := by
    calc
      _ ≤ (P ^ 25) ^ 2 := by gcongr
      _ = _ := (pow_mul P 25 2).symm
  have hl : Real.log (8 * Real.pi) ≤ P := by
    linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 8 * Real.pi),
      Real.pi_le_four, hP]
  have h₁ : L * R ^ 2 / 4 ≤ P ^ 53 := by
    calc
      _ ≤ L * R ^ 2 := by linarith only [mul_nonneg hL₀ (sq_nonneg R)]
      _ ≤ P * P ^ 50 := by gcongr
      _ = P ^ 51 := (pow_succ' P 50).symm
      _ ≤ _ := pow_le_pow_right₀ hP₁ (by decide)
  have h₂ : L ^ 2 * (R ^ 2 + d) ≤ P ^ 53 := by
    have hsum : R ^ 2 + d ≤ P ^ 51 :=
      secant_sum hP hsq (hd.trans (le_self_pow₀ hP₁ (by decide)))
    calc
      _ ≤ P ^ 2 * P ^ 51 := by gcongr
      _ = _ := (pow_add P 2 51).symm
  have h₃ : Real.log (8 * Real.pi) * (d / 2 : ℝ) ≤ P ^ 53 := by
    calc
      _ ≤ P * P := mul_le_mul hl (by linarith only [hd, hP]) (by positivity) hP₀.le
      _ = P ^ 2 := (sq P).symm
      _ ≤ _ := pow_le_pow_right₀ hP₁ (by decide)
  have h₄ : 2 * R ^ 2 ≤ P ^ 53 := by
    calc
      _ ≤ P * P ^ 50 := mul_le_mul (by linarith only [hP]) hsq (sq_nonneg R) hP₀.le
      _ = P ^ 51 := (pow_succ' P 50).symm
      _ ≤ _ := pow_le_pow_right₀ hP₁ (by decide)
  rw [convexULABlockDensityLower, convexGaussianBlockDensityLower_eq_rpow,
    finrank_euclideanSpace_fin, Real.rpow_def_of_pos (by positivity)]
  refine ⟨by positivity, ?_⟩
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_neg, Real.exp_le_exp]
  linarith only [secant_sum hP (secant_sum hP h₁ h₂) (secant_sum hP h₃ h₄)]

private theorem secant_loss (d : ℕ) (x : E d) (L η P R : ℝ)
    (hη : 0 < η) (hP : 10000 ≤ P) (hd : (d : ℝ) ≤ P)
    (hr : η⁻¹ ≤ P) (hL₀ : 0 ≤ L) (hL : L ≤ P) (hvol : (volume.real (closedBall x 1))⁻¹ ≤ P)
    (hA : convexCurvatureSpan L η 1 ≤ P ^ 3) (hR₀ : 0 ≤ R) (hR : R ≤ P ^ 25) :
    let δ := convexULABlockLoss L (convexCurvatureMass x L η 1)
      (convexULABlockDensityLower (E d) L R)
    0 < δ ∧ δ ≤ 1 ∧ δ⁻¹ ≤ Real.exp (P ^ 56) := by
  have hP₁ : 1 ≤ P := by linarith only [hP]
  have hP₀ := zero_lt_one.trans_le hP₁
  have hV : 0 < volume.real (closedBall x 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume x zero_lt_one).ne'
      (isCompact_closedBall x 1).measure_lt_top.ne
  have hA₀ : 0 < convexCurvatureSpan L η 1 := by unfold convexCurvatureSpan; positivity
  have hM : 0 < convexCurvatureMass x L η 1 := by unfold convexCurvatureMass; positivity
  have hMi : (convexCurvatureMass x L η 1)⁻¹ ≤ P ^ 6 := by
    rw [convexCurvatureMass, inv_div, div_eq_mul_inv, mul_inv]
    calc
      _ ≤ P * P ^ 3 * (P * P) := by gcongr; linarith only [hP]
      _ = _ := by ring
  have hD : 3 * (2 + 8 * L ^ 2) ≤ P ^ 4 := by
    calc
      _ ≤ 3 * (2 + 8 * P ^ 2) := by gcongr
      _ ≤ 30 * P ^ 2 := by linarith only [one_le_pow₀ hP₁ (n := 2)]
      _ ≤ P ^ 2 * P ^ 2 := by
        gcongr
        exact le_trans (by linarith only [hP] : 30 ≤ P) (le_self_pow₀ hP₁ (by decide))
      _ = _ := (pow_add P 2 2).symm
  obtain ⟨hκ, hκi⟩ := secant_density d L P R hP hd hL₀ hL hR₀ hR
  dsimp only [convexULABlockLoss]
  refine ⟨by positivity, (min_le_left _ _).trans (by norm_num), ?_⟩
  rcases min_choice (1 / 2 : ℝ)
      (convexULABlockDensityLower (E d) L R * convexCurvatureMass x L η 1 /
        (3 * (2 + 8 * L ^ 2))) with h | h <;> rw [h]
  · rw [inv_div, div_one]
    linarith only [hP, le_self_pow₀ hP₁ (n := 56) (by decide), Real.add_one_le_exp (P ^ 56)]
  · rw [inv_div, div_eq_mul_inv, mul_inv, mul_comm (convexULABlockDensityLower _ _ _)⁻¹,
        ← mul_assoc]
    refine secant_exp hP ?_ hκi (by positivity)
    calc
      _ ≤ P ^ 4 * P ^ 6 := by gcongr
      _ = P ^ 10 := (pow_add P 4 6).symm
      _ ≤ _ := pow_le_pow_right₀ hP₁ (by decide)

private theorem secant_tangent (P γ B S δ : ℝ)
    (hP : 10000 ≤ P) (hB : 0 ≤ B) (hg : 0 ≤ γ) (hg1 : γ < 1)
    (hgi : (1 - γ)⁻¹ ≤ P ^ 4) (hS : 0 < S) (hs : S ≤ P ^ 21)
    (hSB : (1 - γ) * S = B + (1 - γ))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδi : δ⁻¹ ≤ Real.exp (P ^ 56)) :
    let β := convexTangentWeight γ B S δ
    let q := convexTangentRate γ B S δ
    0 ≤ β ∧ β ≤ 1 ∧ 0 ≤ q ∧ q < 1 ∧ (1 - q)⁻¹ ≤ Real.exp (P ^ 80) := by
  have hP₁ : 1 ≤ P := by linarith only [hP]
  have hP₀ := zero_lt_one.trans_le hP₁
  have hgp := sub_pos.mpr hg1
  have hDrift : B < (1 - γ) * S := by linarith only [hSB, hg1]
  obtain ⟨hβ, hq, hq1, _⟩ :=
    convex_tangent_weight_rate_explicit hg hg1 hB hS hDrift hδ hδ1
  let β := convexTangentWeight γ B S δ
  have hβ1 : β ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (1 + γ * S + B))).mpr
    linarith only [hδ1, mul_nonneg hg hS.le, hB]
  have hu : 1 + S ≤ P ^ 22 := secant_sum hP (one_le_pow₀ hP₁) hs
  have hβi : β⁻¹ ≤ Real.exp (P ^ 57) := by
    rw [show β = δ / (2 * (1 + γ * S + B)) from rfl, inv_div, div_eq_mul_inv]
    apply secant_exp hP _ hδi (by positivity)
    calc
      _ ≤ P * P ^ 22 := by
        apply mul_le_mul (by linarith only [hP]) _ (by positivity) hP₀.le
        linarith only [hu, hDrift]
      _ = P ^ 23 := (pow_succ' P 22).symm
      _ ≤ _ := pow_le_pow_right₀ hP₁ (by decide)
  refine ⟨hβ.le, hβ1, hq, hq1, ?_⟩
  change (1 - max (1 - δ / 2) ((1 + β * (γ * S + B)) / (1 + β * S)))⁻¹ ≤ _
  rcases max_choice (1 - δ / 2) ((1 + β * (γ * S + B)) / (1 + β * S)) with h | h <;> rw [h]
  · rw [sub_sub_cancel, inv_div, div_eq_mul_inv]
    apply (secant_exp hP (show 2 ≤ P ^ 56 from
      le_trans (by linarith only [hP] : 2 ≤ P) (le_self_pow₀ hP₁ (by decide)))
      hδi (by positivity)).trans
    exact Real.exp_le_exp.mpr (pow_le_pow_right₀ hP₁ (by decide))
  · have hden : 0 < 1 + β * S := by positivity
    have hgap : 1 - (1 + β * (γ * S + B)) / (1 + β * S) =
        ((1 - γ) * β) / (1 + β * S) := by
      nth_rw 1 [← div_self hden.ne']
      rw [← sub_div]
      congr 1
      linarith only [congrArg (fun t : ℝ ↦ t * β) hSB]
    rw [hgap, inv_div, div_eq_mul_inv, mul_inv, ← mul_assoc]
    have hpref : (1 + β * S) * (1 - γ)⁻¹ ≤ P ^ 57 := by
      calc
        _ ≤ P ^ 22 * P ^ 4 := by
          apply mul_le_mul _ hgi (by positivity) (by positivity)
          exact le_trans (add_le_add le_rfl (mul_le_of_le_one_left hS.le hβ1)) hu
        _ = P ^ 26 := (pow_add P 22 4).symm
        _ ≤ _ := pow_le_pow_right₀ hP₁ (by decide)
    apply (secant_exp hP hpref hβi (by positivity)).trans
    exact Real.exp_le_exp.mpr (pow_le_pow_right₀ hP₁ (by decide))

/-- Bounding the reciprocal gap of the weighted secant contraction by a single
exponential in a fixed power of the common scale `P`. -/
theorem convex_dimension_secant (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d))
    (L : ℝ≥0) (η P γ B : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hP : 10000 ≤ P)
    (hd : (d : ℝ) ≤ P) (hr : η⁻¹ ≤ P)
    (hL : (L : ℝ) ≤ P) (hvol : (volume.real (Metric.closedBall x 1))⁻¹ ≤ P)
    (hB : 0 ≤ B) (hb : B ≤ P ^ 16) (hg : 0 ≤ γ) (hg1 : γ < 1) (hgi : (1 - γ)⁻¹ ≤ P ^ 4) :
    let a := convexUlaRadialExponent η
    let β := convexULASecantBeta x x L η 1 a γ B
    let q := convexULASecantRate x x L η 1 a γ B
    0 ≤ β ∧ β ≤ 1 ∧ 0 ≤ q ∧ q < 1 ∧ (1 - q)⁻¹ ≤ Real.exp (P ^ 80) := by
  let a := convexUlaRadialExponent η
  let S := convexULABlockSublevel γ B
  let R := convexULASecantRadius x x L η 1 a γ B
  have hP₁ : 1 ≤ P := by linarith only [hP]
  have hP₀ := zero_lt_one.trans_le hP₁
  have hgp := sub_pos.mpr hg1
  have hS : 0 < S := by unfold S convexULABlockSublevel; positivity
  have hSB : (1 - γ) * S = B + (1 - γ) := by
    unfold S convexULABlockSublevel
    rw [mul_add, mul_div_cancel₀ _ hgp.ne', mul_one]
  have hs : S ≤ P ^ 21 := by
    have h : B / (1 - γ) ≤ P ^ 20 := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul hb hgi (by positivity) (by positivity)).trans_eq
        (pow_add P 16 4).symm
    exact secant_sum hP h (one_le_pow₀ hP₁)
  have hA : convexCurvatureSpan L η 1 ≤ P ^ 3 := by
    rw [convexCurvatureSpan, div_eq_mul_inv]
    calc
      _ ≤ P * P * P := by gcongr <;> linarith only [hP, hL, hη1]
      _ = _ := by ring
  have ha : 0 < a := by unfold a convexUlaRadialExponent; positivity
  have hai : a⁻¹ ≤ P ^ 2 := by
    rw [show a = η / 128 from rfl, inv_div, div_eq_mul_inv, sq]
    gcongr
    linarith only [hP]
  have hR₀ : 0 ≤ R := by
    change 0 ≤ convexCurvatureSpan L η 1 + 1 + dist x x + S / a
    unfold convexCurvatureSpan
    positivity
  have hR : R ≤ P ^ 25 := by
    change convexCurvatureSpan L η 1 + 1 + dist x x + S / a ≤ _
    rw [dist_self, add_zero, div_eq_mul_inv]
    apply secant_sum hP (n := 24)
    · exact (secant_sum hP hA (one_le_pow₀ hP₁)).trans
        (pow_le_pow_right₀ hP₁ (by decide))
    · calc
        _ ≤ P ^ 21 * P ^ 2 := by gcongr
        _ = P ^ 23 := (pow_add P 21 2).symm
        _ ≤ _ := pow_le_pow_right₀ hP₁ (by decide)
  obtain ⟨hδ, hδ1, hδi⟩ := secant_loss d x L η P R hη hP hd hr L.coe_nonneg hL hvol hA hR₀ hR
  exact secant_tangent P γ B S _ hP hB hg hg1 hgi hS hs hSB hδ hδ1 hδi

end ULA.Convex
