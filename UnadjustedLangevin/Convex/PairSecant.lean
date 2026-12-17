import UnadjustedLangevin.Convex.PairWeight

set_option linter.style.header false

/-! # Uniform secant estimate at all unit blocks

Group unit blocks into longer periods. Nonexpansivity covers an unfinished
period, and the radial weight absorbs the rounding loss. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem pair_rounding {P : ℝ} (hP : 10000 ≤ P) {B : ℕ}
    (hB : 0 < B) (hb : (B : ℝ) ≤ 2 * P ^ 24) (j : ℕ) :
    (1 - (P ^ 26)⁻¹ / 4) ^ (j / B) * (3 / 4) ≤ (1 - (P ^ 51)⁻¹) ^ j := by
  have hp : 0 < P := by linarith
  have hp' : 1 ≤ P := by linarith
  let q := 1 - (P ^ 26)⁻¹ / 4
  let Q := 1 - (P ^ 51)⁻¹
  have hq : 3 / 4 ≤ q := by
    unfold q
    linarith only [inv_le_one_of_one_le₀ (show 1 ≤ P ^ 26 from one_le_pow₀ hp')]
  have hq₀ : 0 ≤ q := by linarith
  have hQ₀ : 0 ≤ Q := sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hp'))
  have hQ₁ : Q ≤ 1 := sub_le_self _ (by positivity)
  have hbern : q ≤ Q ^ B := by
    have hgap : (B : ℝ) * (P ^ 51)⁻¹ ≤ (P ^ 26)⁻¹ / 4 := by
      rw [← div_eq_mul_inv, ← one_div (P ^ 26), div_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      rw [one_mul]
      calc
        _ ≤ 2 * P ^ 24 * (P ^ 26 * 4) := by gcongr
        _ = 8 * P ^ 50 := by ring
        _ ≤ P ^ 51 := by rw [pow_succ' P 50]; gcongr; linarith
    unfold Q q
    rw [sub_eq_add_neg 1 ((P ^ 51)⁻¹)]
    exact le_trans (by linarith only [hgap]) (one_add_mul_le_pow
      (show -2 ≤ -(P ^ 51)⁻¹ by unfold Q at hQ₀; linarith only [hQ₀]) B)
  calc
    _ ≤ q ^ (j / B) * q := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = q ^ (j / B + 1) := (pow_succ _ _).symm
    _ ≤ (Q ^ B) ^ (j / B + 1) := pow_le_pow_left₀ hq₀ hbern _
    _ = Q ^ (B * (j / B + 1)) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_of_le_one hQ₀ hQ₁ (Nat.lt_mul_div_succ j hB).le

private theorem pair_weight_rounding {P : ℝ} (hP : 10000 ≤ P) (c x y : E) :
    pairWeight P c x y ≤ (3 / 4) *
      (((1 + 1 * pairRadial P c x) + (1 + 1 * pairRadial P c y)) / 2) := by
  have hp : 0 < P := by linarith
  have hp' : 1 ≤ P := by linarith
  have hβ : pairBeta P ≤ 1 / 2 := by
    unfold pairBeta
    apply div_le_div₀ zero_le_one (inv_le_one_of_one_le₀ (one_le_pow₀ hp')) (by norm_num)
    linarith only [show 1 ≤ P ^ 16 from one_le_pow₀ hp']
  have hx := pairRadial_one hp c x
  have hy := pairRadial_one hp c y
  unfold pairWeight
  nlinarith only [hx, hy, mul_le_mul_of_nonneg_right hβ
    (show 0 ≤ pairRadial P c x + pairRadial P c y by linarith)]

/-- A uniform geometric rate for the secant second moment under A1.
Here P bounds the reciprocal coercivity rate and the drift budgets. -/
theorem convex_ula_pair_secant (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (c : E) (hm : IsMinOn U univ c)
    (P : ℝ) (hP : 10000 ≤ P) (hLP : (L : ℝ) ≤ P)
    (he : Real.exp (Module.finrank ℝ E : ℝ) ≤ P)
    (htail : ∀ y, P⁻¹ * ‖y - c‖ - 1 ≤ U y - U c)
    (h : ℝ) (hh : 0 < h) (hh' : h ≤ convexUlaMaxStep L P⁻¹)
    (j : ℕ) (x y : E) :
    (∫⁻ w, ENNReal.ofReal (‖synchronousPosition U h x w (convexUlaBlockLength h * j) -
      synchronousPosition U h y w (convexUlaBlockLength h * j)‖ ^ 2) ∂synchronousGaussian) ≤
    ENNReal.ofReal ((1 - (P ^ 51)⁻¹) ^ j * (‖x - y‖ ^ 2 *
      (((1 + 1 * pairRadial P c x) + (1 + 1 * pairRadial P c y)) / 2))) := by
  let m := convexUlaBlockLength h
  let B := ⌈P ^ 24⌉₊
  let W := pairWeight P c
  let q := 1 - (P ^ 26)⁻¹ / 4
  have hp : 0 < P := by linarith
  have hp' : 1 ≤ P := by linarith
  have hq : 0 ≤ q := by
    unfold q
    linarith only [inv_le_one_of_one_le₀ (show 1 ≤ P ^ 26 from one_le_pow₀ hp')]
  have hstep : h * (L : ℝ) ≤ 1 := by
    have h₁ : h ≤ 1 / (2 * (L : ℝ)) :=
      hh'.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [(le_div_iff₀ (show 0 < 2 * (L : ℝ) by positivity)).1 h₁]
  have hh₁ : h ≤ 1 := hh'.trans ((min_le_left _ _).trans (by norm_num))
  obtain ⟨_, hm₀, hm₁⟩ := convex_ula_block_length_bounds hh hh₁
  have hB : 0 < B := Nat.ceil_pos.mpr (by positivity)
  have hB₀ : P ^ 24 ≤ (B : ℝ) := Nat.le_ceil _
  have hB₁ : (B : ℝ) ≤ 2 * P ^ 24 := by
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ P ^ 24 by positivity),
      show 1 ≤ P ^ 24 from one_le_pow₀ hp']
  have htime : ((m * B : ℕ) : ℝ) * h = (B : ℝ) * ((m : ℝ) * h) := by push_cast; ring
  have ht : P ^ 24 ≤ ((m * B : ℕ) : ℝ) * h := by
    rw [htime]
    exact hB₀.trans (le_mul_of_one_le_right (by positivity) hm₀)
  have ht' : ((m * B : ℕ) : ℝ) * h ≤ 4 * P ^ 24 := by
    rw [htime]
    exact (mul_le_mul hB₁ hm₁ (by positivity) (by positivity)).trans_eq (by ring)
  have hW : Measurable (Function.uncurry W) := by
    have hv := (pairRadial_continuous P c).measurable
    unfold W Function.uncurry pairWeight
    fun_prop
  have hW₁ (u v : E) : 1 ≤ W u v := by
    have hβ : 0 ≤ pairBeta P := by unfold pairBeta; positivity
    exact le_add_of_nonneg_right (mul_nonneg hβ (by
      linarith only [pairRadial_one hp c u, pairRadial_one hp c v]))
  have hit := ula_pair_iterate U L hLip h (m * B) W hW hW₁ q hq
    (ula_pair_weighted U L hL hconv hU hLip c hm P hP hLP he htail hh hh' _ ht ht') (j/B) x y
  have hidx : m * B * (j/B) ≤ m * j := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  apply le_trans _ (le_trans hit (ENNReal.ofReal_le_ofReal ?_))
  · apply lintegral_mono
    intro w
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      (ula_pair_antitone U L hconv hU hLip hh hstep x y w hidx) 2)
  · let S := ((1 + 1 * pairRadial P c x) + (1 + 1 * pairRadial P c y)) / 2
    have hS : 0 ≤ S := by unfold S; linarith only [pairRadial_one hp c x, pairRadial_one hp c y]
    calc
      _ ≤ q ^ (j/B) * (‖x-y‖ ^ 2 * (3/4 * S)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pair_weight_rounding hP c x y) (by positivity)) (by positivity)
      _ = (q ^ (j/B) * (3/4)) * (‖x-y‖ ^ 2 * S) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pair_rounding hP hB hB₁ j) (by positivity)

end ULA.Convex
