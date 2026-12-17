import UnadjustedLangevin.Convex.PairWeight

set_option linter.style.header false

/-! # A synchronous estimate with a moment bound independent of dimension

The period is chosen in elapsed time, to within one short block. Only the
dimensionless mean of the radial weight enters the local contraction. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Guaranteed local loss over a block of duration between T and T+2. -/
def rootLoss (L : ℝ≥0) (T : ℝ) : ℝ := 1 / (4 + 10 / 7 * (T + 2) * (L : ℝ))

/-- Per-short-block retention of the squared distance. -/
def rootRetention (T δ : ℝ) : ℝ := 1 - 3 * δ / (5 * (T + 1))

theorem rootLoss_bounds (L : ℝ≥0) {T : ℝ} (hT : 0 < T) :
    0 < rootLoss L T ∧ rootLoss L T ≤ 1 / 4 := by
  unfold rootLoss
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num)
    (le_add_of_nonneg_right (by positivity))⟩

theorem rootRetention_bounds {T δ : ℝ} (hT : 0 < T) (hd : 0 < δ) (hd' : δ ≤ 1 / 4) :
    0 < rootRetention T δ ∧ rootRetention T δ < 1 := by
  unfold rootRetention
  exact ⟨sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith)),
    sub_lt_self _ (by positivity)⟩

private theorem root_scalar {D A δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1 / 4)
    (b : ℝ) (hD : 0 ≤ D) (hA : 0 ≤ A) (hb : b ≤ D)
    (hc : A ≤ 24 → b ≤ (1 - δ) * D) :
    b + δ / 20 * ((A / 48 + 15 / 2) * D) ≤ (1 - 3 * δ / 5) * (D * (1 + δ / 20 * A)) := by
  have hprod := mul_le_mul_of_nonneg_right hd' (show 0 ≤ δ * A by positivity)
  by_cases h : A ≤ 24
  · have hl : (1 - δ) + δ / 20 * (A / 48 + 15 / 2) ≤ (1 - 3 * δ / 5) * (1 + δ / 20 * A) := by
      linarith only [hd, hprod, mul_nonneg hd.le hA]
    linarith only [hc h, mul_le_mul_of_nonneg_right hl hD]
  · have hl : 1 + δ / 20 * (A / 48 + 15 / 2) ≤ (1 - 3 * δ / 5) * (1 + δ / 20 * A) := by
      linarith only [hprod, mul_le_mul_of_nonneg_left (le_of_not_ge h) hd.le, hd]
    linarith only [hb, mul_le_mul_of_nonneg_right hl hD]

private theorem root_rounding {T δ : ℝ} (hT : 0 < T) (hd : 0 < δ) (hd' : δ ≤ 1 / 4)
    {B : ℕ} (hB : 0 < B) (hb : (B : ℝ) ≤ T + 1) (j : ℕ) :
    (1 - 3 * δ / 5) ^ (j / B) * (1 - 3 * δ / 5) ≤ rootRetention T δ ^ j := by
  obtain ⟨hQ, hQ'⟩ := rootRetention_bounds hT hd hd'
  have hbern : 1 - 3 * δ / 5 ≤ rootRetention T δ ^ B := by
    have hgap : (B : ℝ) * (3 * δ / (5 * (T + 1))) ≤ 3 * δ / 5 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [mul_le_mul_of_nonneg_right hb hd.le]
    unfold rootRetention at *
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (show -2 ≤ -(3 * δ / (5 * (T + 1))) by
      linarith only [hQ]) B)
    linarith only [hgap]
  rw [← pow_succ]
  calc
    _ ≤ (rootRetention T δ ^ B) ^ (j / B + 1) := pow_le_pow_left₀ (by linarith) hbern _
    _ = _ := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_of_le_one hQ.le hQ'.le (Nat.lt_mul_div_succ j hB).le

private theorem root_weighted (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (n : ℕ) (V : E → ℝ) (hV : Continuous V) (hv : ∀ z, 1 ≤ V z)
    (δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1 / 4)
    (hD : ∀ x, let μ := (ulaLawStep U h)^[n] (Measure.dirac x)
      Integrable V μ ∧ (∫ z, V z ∂μ) ≤ V x / 48 + 15 / 2)
    (hc : ∀ x y, (V x + V y) / 2 ≤ 24 →
      (∫ w, ‖synchronousPosition U h x w n - synchronousPosition U h y w n‖ ^ 2
        ∂synchronousGaussian) ≤ (1 - δ) * ‖x - y‖ ^ 2)
    (x y : E) :
    let W := fun u v ↦ 1 + δ / 20 * ((V u + V v) / 2)
    (∫⁻ w, ENNReal.ofReal (‖synchronousPosition U h x w n - synchronousPosition U h y w n‖ ^ 2 *
        W (synchronousPosition U h x w n) (synchronousPosition U h y w n))
        ∂synchronousGaussian) ≤
      ENNReal.ofReal ((1 - 3 * δ / 5) * (‖x - y‖ ^ 2 * W x y)) := by
  intro W
  let X (z : E) (w : ℕ → E) := synchronousPosition U h z w n
  let d (w : ℕ → E) := ‖X x w - X y w‖ ^ 2
  let a (w : ℕ → E) := (V (X x w) + V (X y w)) / 2
  have h0 : 0 ≤ V := fun z ↦ zero_le_one.trans (hv z)
  have hmX (z : E) : Measurable (X z) :=
    (synchronousPosition_measurable U L hLip h n).comp (measurable_const.prodMk measurable_id)
  have hi (z : E) : Integrable (fun w ↦ V (X z w)) synchronousGaussian ∧
      (∫ w, V (X z w) ∂synchronousGaussian) ≤ V z / 48 + 15 / 2 := by
    have hI := hD z
    dsimp only at hI
    rw [← synchronousPosition_map_dirac U L hLip h n z,
      integral_map (hmX z).aemeasurable hV.aestronglyMeasurable] at hI
    exact ⟨hI.1.comp_measurable (hmX z), hI.2⟩
  have hpath (w : ℕ → E) : d w ≤ ‖x - y‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (ula_pair_antitone U L hconv hU hLip hh hstep x y w (Nat.zero_le n)) 2
  refine pair_weight_integral synchronousGaussian d a
    (A := (V x + V y) / 2) (F := (V x + V y) / 2 / 48 + 15 / 2) (S := 24) (sq_nonneg _)
    (div_nonneg (add_nonneg (h0 x) (h0 y)) (by norm_num)) (((hmX x).sub (hmX y)).norm.pow_const 2)
    (fun _ ↦ sq_nonneg _) (((hi x).1.add (hi y).1).div_const 2)
    (fun _ ↦ div_nonneg (add_nonneg (h0 _) (h0 _)) (by norm_num)) hpath
    (hc x y) ?_ (by positivity) (root_scalar hd hd')
  unfold a
  rw [integral_div, integral_add (hi x).1 (hi y).1]
  linarith only [(hi x).2, (hi y).2]

/-- Convert the local estimate into a geometric bound at every short block. -/
theorem ula_root_secant (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1)
    (hstep : h * (L : ℝ) ≤ 1)
    (T : ℝ) (hT : 0 < T) (V : E → ℝ) (hV : Continuous V) (hv : ∀ z, 1 ≤ V z)
    (hlocal : ∀ n : ℕ, T ≤ (n : ℝ)*h → (n : ℝ)*h ≤ T + 2 →
      (∀ x, let μ := (ulaLawStep U h)^[n] (Measure.dirac x)
        Integrable V μ ∧ (∫ z, V z ∂μ) ≤ V x / 48 + 15 / 2) ∧
      ∀ x y, (V x + V y) / 2 ≤ 24 →
        (∫ w, ‖synchronousPosition U h x w n - synchronousPosition U h y w n‖ ^ 2
          ∂synchronousGaussian) ≤ (1 - rootLoss L T) * ‖x - y‖ ^ 2)
    (j : ℕ) (x y : E) :
    let δ := rootLoss L T
    let β := 4 * δ / 5
    (∫⁻ w, ENNReal.ofReal (‖synchronousPosition U h x w (convexUlaBlockLength h * j) -
      synchronousPosition U h y w (convexUlaBlockLength h * j)‖ ^ 2) ∂synchronousGaussian) ≤
    ENNReal.ofReal (rootRetention T δ ^ j * (‖x - y‖ ^ 2 *
      (((1 + β * V x) + (1 + β * V y)) / 2))) := by
  intro δ β
  let m := convexUlaBlockLength h
  let τ := (m : ℝ) * h
  let B := ⌈T / τ⌉₊
  let W := fun u v ↦ 1 + δ / 20 * ((V u + V v) / 2)
  obtain ⟨hd, hd'⟩ := rootLoss_bounds L hT
  change 0 < δ at hd
  change δ ≤ 1 / 4 at hd'
  obtain ⟨_, hm₀, hm₁⟩ := convex_ula_block_length_bounds hh hh₁
  have ht : 1 ≤ τ := hm₀
  have ht' : 0 < τ := by linarith
  have hB : 0 < B := Nat.ceil_pos.mpr (by positivity)
  have hlo : T ≤ (B : ℝ) * τ := (div_le_iff₀ ht').mp (Nat.le_ceil _)
  have hhi : (B : ℝ) * τ ≤ T + 2 := by
    have hg := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (show 0 ≤ T / τ by positivity)).le ht'.le
    rw [add_mul, div_mul_cancel₀ _ ht'.ne', one_mul] at hg
    exact hg.trans (add_le_add le_rfl hm₁)
  have hb : (B : ℝ) ≤ T + 1 := by
    exact (Nat.ceil_lt_add_one (show 0 ≤ T / τ by positivity)).le.trans
      (add_le_add (div_le_self hT.le ht) le_rfl)
  have htime : ((m * B : ℕ) : ℝ) * h = (B : ℝ) * τ := by unfold τ; push_cast; ring
  obtain ⟨hD, hc⟩ := hlocal (m * B) (htime.symm ▸ hlo) (htime.symm ▸ hhi)
  have hW : Measurable (Function.uncurry W) := by unfold W Function.uncurry; fun_prop
  have hW₁ (u v : E) : 1 ≤ W u v := by
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith only [hv u, hv v]))
  have hit := ula_pair_iterate U L hLip h (m * B) W hW hW₁ (1 - 3 * δ / 5) (by linarith)
    (root_weighted U L hconv hU hLip hh hstep _ V hV hv δ hd hd' hD hc) (j / B) x y
  have hidx : m * B * (j / B) ≤ m * j := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  apply le_trans _ (le_trans hit (ENNReal.ofReal_le_ofReal ?_))
  · apply lintegral_mono
    intro w
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      (ula_pair_antitone U L hconv hU hLip hh hstep x y w hidx) 2)
  · let S := ((1 + β * V x) + (1 + β * V y)) / 2
    have hav : 1 ≤ (V x + V y) / 2 := by linarith only [hv x,hv y]
    have hS : 0 ≤ S := by
      unfold S β
      nlinarith only [hd, mul_pos hd (zero_lt_one.trans_le hav)]
    have hround : W x y ≤ (1 - 3*δ/5) * S := by
      unfold W S β
      linarith only [mul_le_mul_of_nonneg_right hd'
        (mul_nonneg hd.le (zero_le_one.trans hav)), mul_le_mul_of_nonneg_left hav hd.le, hd]
    calc
      _ ≤ (1 - 3*δ/5) ^ (j / B) * (‖x - y‖ ^ 2 * ((1 - 3*δ/5) * S)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hround (sq_nonneg _)) (pow_nonneg (by linarith) _)
      _ = ((1 - 3*δ/5) ^ (j / B) * (1 - 3*δ/5)) * (‖x - y‖ ^ 2 * S) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (root_rounding hT hd hd' hB hb j) (by positivity)

end ULA.Convex
