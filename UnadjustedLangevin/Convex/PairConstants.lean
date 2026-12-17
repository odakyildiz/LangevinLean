import UnadjustedLangevin.Convex.DimensionConstants

set_option linter.style.header false

/-! # Explicit iteration constants from a polynomial contraction gap -/

noncomputable section

open scoped NNReal

namespace ULA.Convex

private lemma pair_fourth_root {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ y ^ 4) :
    x ^ (1 / 4 : ℝ) ≤ y := by
  apply (Real.rpow_le_rpow hx h (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans
  rw [← Real.rpow_natCast_mul hy]
  norm_num

private theorem pair_grid (d : ℕ) (L : ℝ≥0) {P : ℝ} (hP : 10000 ≤ P)
    (hLP : (L : ℝ) ≤ P) (hd : (d : ℝ) ≤ P) :
    convexUlaGradientGridCap d L ≤ 4 * P ^ 2 := by
  have hp : 0 < P := by linarith
  have h₁ : ((L : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) + 2)) ^ (1 / 4 : ℝ) ≤ 2 * P := by
    apply pair_fourth_root (by positivity) (by positivity)
    calc
      _ ≤ P ^ 2 * P * (16 * P) := by
        have : (d : ℝ) + 2 ≤ 16 * P := by linarith
        gcongr
      _ = _ := by ring
  have h₂ : (3 * (d : ℝ) ^ 2) ^ (1 / 4 : ℝ) ≤ P := by
    apply pair_fourth_root (by positivity) hp.le
    calc
      _ ≤ P ^ 2 * P ^ 2 := by
        have : 3 ≤ P ^ 2 := by nlinarith
        gcongr
      _ = _ := by ring
  have hs : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  unfold convexUlaGradientGridCap
  calc
    _ ≤ P * (2 * P + 2 * P) := by gcongr
    _ = _ := by ring

private lemma pair_gap {P : ℝ} (hp : 1 ≤ P) :
    let q := 1 - (P ^ 51)⁻¹
    (1 - convexUlaBlockFactor q)⁻¹ ≤ 4 * P ^ 51 ∧
      (convexUlaDecayRate q)⁻¹ ≤ 8 * P ^ 51 := by
  intro q
  have hp₀ : 0 < P := by linarith
  have hq₀ : 0 ≤ q := sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hp))
  have hq₁ : q < 1 := sub_lt_self _ (by positivity)
  have hs : Real.sqrt q < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have ht : 0 < convexUlaBlockFactor q := by unfold convexUlaBlockFactor; positivity
  have ht' : 0 < 1 - convexUlaBlockFactor q := by unfold convexUlaBlockFactor; linarith
  have hdiff : 1 - q ≤ 4 * (1 - convexUlaBlockFactor q) := by
    unfold convexUlaBlockFactor
    nlinarith only [Real.sq_sqrt hq₀, sq_nonneg (1 - Real.sqrt q)]
  have hti : (1 - convexUlaBlockFactor q)⁻¹ ≤ 4 * P ^ 51 := by
    calc
      _ ≤ 4 * (1 - q)⁻¹ := by
        rw [← one_div, ← div_eq_mul_inv]
        exact (div_le_div_iff₀ ht' (by linarith)).2 (by linarith)
      _ = _ := by unfold q; rw [sub_sub_cancel, inv_inv]
  have hc : (1 - convexUlaBlockFactor q) / 2 ≤ convexUlaDecayRate q := by
    unfold convexUlaDecayRate
    linarith only [Real.log_le_sub_one_of_pos ht]
  refine ⟨hti, ?_⟩
  calc
    _ ≤ ((1 - convexUlaBlockFactor q) / 2)⁻¹ := inv_anti₀ (by positivity) hc
    _ = 2 * (1 - convexUlaBlockFactor q)⁻¹ := by rw [inv_div, div_eq_mul_inv]
    _ ≤ 2 * (4 * P ^ 51) := by gcongr
    _ = _ := by ring

private lemma pair_prefactor (L : ℝ≥0) {G a q P M : ℝ}
    (hP : 10000 ≤ P) (hLP : (L : ℝ) ≤ P) (hG₀ : 0 ≤ G) (hG : G ≤ 4 * P ^ 2)
    (ha : a ≤ 1) (hi : a⁻¹ = 128 * P)
    (_hM : 0 ≤ M) (hM' : M ≤ P ^ 16) (ht : (1 - convexUlaBlockFactor q)⁻¹ ≤ 4 * P ^ 51) :
    convexUlaUpperConstant L G a 1 q M ≤ 576 * P ^ 58 := by
  have hp : 1 ≤ P := by linarith
  have hp₀ : 0 < P := by linarith
  have h₁ : 1 ≤ P ^ 58 := one_le_pow₀ hp
  unfold convexUlaUpperConstant
  refine max_le (by linarith) (max_le ?_ ?_)
  · have he : Real.exp (a - Real.log (convexUlaBlockFactor q)) ≤ 6 := by
      have hhalf : 1 / 2 ≤ convexUlaBlockFactor q := by
        unfold convexUlaBlockFactor
        linarith [Real.sqrt_nonneg q]
      rw [Real.exp_sub, Real.exp_log (by linarith)]
      apply (div_le_iff₀ (by linarith)).2
      linarith only [Real.exp_le_exp.mpr ha, hhalf, Real.exp_one_lt_three]
    have hs : Real.sqrt (4 * (1 + 1) / a ^ 2 * (1 + M)) ≤ 512 * P ^ 9 := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      rw [div_eq_mul_inv, ← inv_pow, hi]
      calc
        _ ≤ 4 * (1 + 1) * (128 * P) ^ 2 * (2 * P ^ 16) := by
          have : 1 + M ≤ 2 * P ^ 16 := by linarith [one_le_pow₀ (n := 16) hp]
          gcongr
        _ = _ := by ring
    unfold convexUlaStartConstant
    calc
      _ ≤ 512 * P ^ 9 * 6 := by gcongr
      _ ≤ 576 * P ^ 10 := by
        rw [pow_succ P 9]
        linarith only [mul_le_mul_of_nonneg_left hP (show 0 ≤ P ^ 9 by positivity),
          show 0 ≤ P ^ 9 by positivity]
      _ ≤ _ := by gcongr; norm_num
  · have hm : Real.sqrt M ≤ P ^ 8 := by
      rw [Real.sqrt_le_left (by positivity), ← pow_mul]
      exact hM'
    have hs : Real.sqrt (1 + 1 * Real.sqrt M) ≤ 2 * P ^ 4 := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      nlinarith only [hm, one_le_pow₀ (n := 8) hp]
    have hl : 1 + 2 * (L : ℝ) ≤ 3 * P := by linarith
    have h2 : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    have hd : 0 ≤ convexUlaBlockError L G 1 M := by unfold convexUlaBlockError; positivity
    rw [div_eq_mul_inv]
    apply (mul_le_mul_of_nonneg_left ht hd).trans
    unfold convexUlaBlockError
    calc
      _ ≤ ((3 * P) * (4 * (4 * P ^ 2) * (3 / 2))) * (2 * P ^ 4) * (4 * P ^ 51) := by
        gcongr
      _ = _ := by ring

private lemma pair_log {P : ℝ} (hP : 10000 ≤ P) : Real.log (P ^ 59) ≤ P := by
  have hp : 0 < P := by linarith
  have hb := Real.log_le_sub_one_of_pos (show 0 < P / 2 ^ 7 by positivity)
  rw [Real.log_div hp.ne' (by positivity), Real.log_pow] at hb
  rw [Real.log_pow]
  push_cast at hb ⊢
  linarith only [hb, hP, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma pair_count_le {P h₀ C T a r ε : ℝ}
    (hP : 10000 ≤ P) (hh : 1 / h₀ ≤ 2 * P)
    (hC : 0 < C) (hC₁ : C ≤ 576 * P ^ 58)
    (hT : 0 ≤ T) (hT₁ : T ≤ 8 * P ^ 51)
    (ha : a * r ≤ 1) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    convexUlaIterationCount h₀ C T (C * Real.exp (a * r)) ε ≤
      ⌈P ^ 111 / ε * (1 + Real.log (1 / ε))⌉₊ := by
  have hp : 1 ≤ P := by linarith
  have hp₀ : 0 < P := by linarith
  have hstep : max (1 / h₀) (2 * C / ε) ≤ 1152 * P ^ 58 / ε := by
    apply max_le
    · apply hh.trans
      apply le_trans _ (le_div_self (by positivity) hε hε₁)
      exact mul_le_mul (by norm_num) (le_self_pow₀ hp (by decide)) hp₀.le (by norm_num)
    · apply div_le_div_of_nonneg_right _ hε.le
      linarith only [hC₁]
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr hε₁)
  have hinit : 2 * (C * Real.exp (a * r)) ≤ P ^ 59 := by
    have he := (Real.exp_le_exp.mpr ha).trans Real.exp_one_lt_three.le
    calc
      _ ≤ 2 * (576 * P ^ 58 * 3) := by gcongr
      _ = 3456 * P ^ 58 := by ring
      _ ≤ _ := by
        rw [pow_succ' P 58]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hlog' : Real.posLog (2 * (C * Real.exp (a * r)) / ε) ≤
      P * (1 + Real.log (1 / ε)) := by
    have hA : 0 < 2 * (C * Real.exp (a * r)) := by positivity
    apply max_le (by positivity)
    rw [div_eq_mul_one_div, Real.log_mul hA.ne' (by positivity)]
    nlinarith only [Real.log_le_log hA hinit, pair_log hP,
      mul_le_mul_of_nonneg_right hp hlog]
  apply Nat.ceil_le_ceil
  calc
    _ ≤ (8 * P ^ 51) * (1152 * P ^ 58 / ε) * (P * (1 + Real.log (1 / ε))) := by
      apply mul_le_mul _ hlog' Real.posLog_nonneg (by positivity)
      apply (mul_le_mul_of_nonneg_left hstep hT).trans
      exact mul_le_mul_of_nonneg_right hT₁ (by positivity)
    _ = (9216 * P ^ 110) / ε * (1 + Real.log (1 / ε)) := by ring
    _ ≤ _ := by
      rw [pow_succ' P 110]
      have h : 9216 ≤ P := by linarith
      gcongr

/-- Polynomial bounds for the common prefactor, inverse decay rate, and number of
gradient evaluations for a gap of P⁻⁵¹ in the squared contraction coefficient. -/
theorem convex_ula_pair_constants (d : ℕ) (L : ℝ≥0) (P M r : ℝ)
    (hP : 10000 ≤ P) (hL : 0 < (L : ℝ)) (hLP : (L : ℝ) ≤ P)
    (hd : (d : ℝ) ≤ P) (hM : 0 ≤ M) (hM' : M ≤ P ^ 16) (hr : 0 ≤ r) (hr' : r ≤ P) :
    let a := convexUlaRadialExponent P⁻¹
    let q := 1 - (P ^ 51)⁻¹
    let G := convexUlaGradientGridCap d L
    let C := convexUlaUpperConstant L G a 1 q M
    let T := (convexUlaDecayRate q)⁻¹
    let hmax := convexUlaMaxStep L P⁻¹
    0 < C → 0 < T → C ≤ P ^ 59 ∧ T ≤ P ^ 52 ∧
      hmax = min (1 / 2) (1 / (2 * (L : ℝ))) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        convexUlaIterationCount hmax C T (C * Real.exp (a * r)) ε ≤
          ⌈P ^ 111 / ε * (1 + Real.log (1 / ε))⌉₊ := by
  intro a q G C T hmax hC hT
  have hp : 1 ≤ P := by linarith
  have hp₀ : 0 < P := by linarith
  have ha₀ : 0 < a := by unfold a convexUlaRadialExponent; positivity
  have ha : a ≤ 1 := by
    unfold a convexUlaRadialExponent
    linarith only [inv_le_one_of_one_le₀ hp]
  have hai : a⁻¹ = 128 * P := by
    unfold a convexUlaRadialExponent
    rw [inv_div, div_eq_mul_inv, inv_inv]
  have har : a * r ≤ 1 := by
    calc
      _ ≤ a * P := mul_le_mul le_rfl hr' hr ha₀.le
      _ = 1 / 128 := by unfold a convexUlaRadialExponent; field_simp
      _ ≤ _ := by norm_num
  have hh : hmax = min (1 / 2) (1 / (2 * (L : ℝ))) := by
    have hx : 1 / 2 ≤ 1 / (8 * a) := by
      rw [one_div (8 * a), mul_inv, hai]
      linarith
    unfold hmax convexUlaMaxStep
    rw [← min_assoc, min_eq_left hx]
  have hh' : 1 / hmax ≤ 2 * P := by
    rw [hh]
    apply (div_le_iff₀ (lt_min (by norm_num) (by positivity))).mpr
    rw [mul_min_of_nonneg _ _ (by positivity), le_min_iff, mul_one_div, mul_one_div]
    exact ⟨by linarith, (le_div_iff₀ (by positivity)).mpr (by linarith)⟩
  obtain ⟨ht, hT₁⟩ := pair_gap hp
  have hC₁ : C ≤ 576 * P ^ 58 := pair_prefactor L hP hLP
    (by unfold G convexUlaGradientGridCap; positivity) (pair_grid d L hP hLP hd)
    ha hai hM hM' ht
  refine ⟨hC₁.trans ?_, hT₁.trans ?_, hh, fun ε hε hε₁ ↦
    pair_count_le hP hh' hC hC₁ hT.le hT₁ har hε hε₁⟩
  · rw [pow_succ' P 58]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [pow_succ' P 51]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end ULA.Convex
