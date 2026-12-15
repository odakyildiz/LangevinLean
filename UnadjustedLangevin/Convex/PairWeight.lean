import UnadjustedLangevin.Convex.PairLocal
import UnadjustedLangevin.Convex.PairIteration

set_option linter.style.header false

/-! # A weighted two-point estimate over a fixed time interval -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem pair_scalar {D A b B δ S β : ℝ}
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hb : b ≤ D)
    (hc : A ≤ S → b ≤ (1 - δ) * D)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hB : 0 < B) (hS : 6 * B ≤ S) (he : β = δ / (2 * B)) :
    b + β * ((A / 2 + B) * D) ≤ (1 - δ / 4) * (D * (1 + β * A)) := by
  have hβ : 0 < β := by rw [he]; positivity
  have hprod : β * B = δ / 2 := by rw [he]; field_simp
  have hdom := mul_le_mul_of_nonneg_right hδ₁ (show 0 ≤ β * A by positivity)
  by_cases h : A ≤ S
  · have hl : (1 - δ) + β * (A / 2 + B) ≤ (1 - δ / 4) * (1 + β * A) := by
      nlinarith only [hdom, hprod, hδ, mul_nonneg hβ.le hA]
    nlinarith only [hc h, mul_le_mul_of_nonneg_right hl hD]
  · have hl : 1 + β * (A / 2 + B) ≤ (1 - δ / 4) * (1 + β * A) := by
      linarith only [hdom, hprod, mul_le_mul_of_nonneg_left (hS.trans (le_of_not_ge h)) hβ.le]
    nlinarith only [hb, mul_le_mul_of_nonneg_right hl hD]

/-- Integrate a bounded pathwise cost and use its scalar drift estimate. -/
theorem pair_weight_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (d a : Ω → ℝ) {D A F δ S β q : ℝ}
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hd : Measurable d) (hd₀ : 0 ≤ d)
    (ha : Integrable a μ) (ha₀ : 0 ≤ a) (hpath : ∀ w, d w ≤ D)
    (hc : A ≤ S → ∫ w, d w ∂μ ≤ (1 - δ) * D)
    (hm : ∫ w, a w ∂μ ≤ F) (hβ : 0 < β)
    (hscalar : ∀ b : ℝ, 0 ≤ D → 0 ≤ A → b ≤ D → (A ≤ S → b ≤ (1 - δ) * D) →
      b + β * (F * D) ≤ q * (D * (1 + β * A))) :
    (∫⁻ w, ENNReal.ofReal (d w * (1 + β * a w)) ∂μ) ≤
      ENNReal.ofReal (q * (D * (1 + β * A))) := by
  have hi : Integrable d μ := Integrable.of_bound hd.aestronglyMeasurable D
    (Eventually.of_forall fun w ↦ by simpa only [Real.norm_of_nonneg (hd₀ w)] using hpath w)
  have hda : Integrable (fun w ↦ a w * d w) μ := (ha.mul_const D).mono'
    (ha.aestronglyMeasurable.mul hi.aestronglyMeasurable) (Eventually.of_forall fun w ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (ha₀ w) (hd₀ w))]
      exact mul_le_mul_of_nonneg_left (hpath w) (ha₀ w))
  have hda' := integral_mono hda (ha.mul_const D) (fun w ↦
    mul_le_mul_of_nonneg_left (hpath w) (ha₀ w))
  rw [integral_mul_const] at hda'
  have hd' : (∫ w, d w ∂μ) ≤ D := by
    simpa using integral_mono hi (integrable_const D) hpath
  have htotal : Integrable (fun w ↦ d w * (1 + β * a w)) μ := by
    simp_rw [show ∀ w, d w * (1 + β * a w) = d w + β * (a w * d w) from fun w ↦ by ring]
    exact hi.add (hda.const_mul β)
  rw [← ofReal_integral_eq_lintegral_ofReal htotal (Eventually.of_forall fun w ↦
    mul_nonneg (hd₀ w) (add_nonneg zero_le_one (mul_nonneg hβ.le (ha₀ w))))]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [show ∀ w, d w * (1 + β * a w) = d w + β * (a w * d w) from fun w ↦ by ring]
  rw [integral_add hi (hda.const_mul β), integral_const_mul]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hda'.trans (mul_le_mul_of_nonneg_right hm hD)) hβ.le))
    (hscalar _ hD hA hd' hc)

/-- Coefficient for the pair weight. -/
def pairBeta (P : ℝ) : ℝ := (P ^ 26)⁻¹ / (2 * P ^ 16)

def pairWeight (P : ℝ) (c x y : E) : ℝ :=
  1 + pairBeta P * ((pairRadial P c x + pairRadial P c y) / 2)

/-- Synchronous contraction uniform over every pair, including pairs outside
the sublevel used by the mean projection estimate. -/
theorem ula_pair_weighted (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (c : E) (hm : IsMinOn U univ c)
    (P : ℝ) (hP : 10000 ≤ P) (hLP : (L : ℝ) ≤ P)
    (he : Real.exp (Module.finrank ℝ E : ℝ) ≤ P)
    (htail : ∀ y, P⁻¹ * ‖y - c‖ - 1 ≤ U y - U c)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ convexUlaMaxStep L P⁻¹)
    (n : ℕ) (ht : P ^ 24 ≤ (n : ℝ) * h) (ht' : (n : ℝ) * h ≤ 4 * P ^ 24)
    (x y : E) :
    (∫⁻ w, ENNReal.ofReal (‖synchronousPosition U h x w n - synchronousPosition U h y w n‖ ^ 2 *
        pairWeight P c (synchronousPosition U h x w n) (synchronousPosition U h y w n))
        ∂synchronousGaussian) ≤
      ENNReal.ofReal ((1 - (P ^ 26)⁻¹ / 4) * (‖x - y‖ ^ 2 * pairWeight P c x y)) := by
  let V := pairRadial P c
  let X (z : E) (w : ℕ → E) := synchronousPosition U h z w n
  let d (w : ℕ → E) := ‖X x w - X y w‖ ^ 2
  let a (w : ℕ → E) := (V (X x w) + V (X y w)) / 2
  have hp : 0 < P := by linarith
  have hv : 0 ≤ V := fun z ↦ zero_le_one.trans (pairRadial_one hp c z)
  have hstep : h * (L : ℝ) ≤ 1 := by
    have h₁ : h ≤ 1 / (2 * (L : ℝ)) :=
      hh'.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [(le_div_iff₀ (show 0 < 2 * (L : ℝ) by positivity)).1 h₁]
  have hD := pairRadial_drift U L hL hconv hU hLip c hm P hP he htail hh hh' n ht
  have hmX (z : E) : Measurable (X z) :=
    (synchronousPosition_measurable U L hLip h n).comp (measurable_const.prodMk measurable_id)
  have hi (z : E) : Integrable (fun w ↦ V (X z w)) synchronousGaussian ∧
      (∫ w, V (X z w) ∂synchronousGaussian) ≤ V z / 2 + P ^ 16 := by
    have hI := hD z
    dsimp only at hI
    rw [← synchronousPosition_map_dirac U L hLip h n z,
      integral_map (hmX z).aemeasurable (pairRadial_continuous P c).aestronglyMeasurable] at hI
    exact ⟨hI.1.comp_measurable (hmX z), hI.2⟩
  have hpath (w : ℕ → E) : d w ≤ ‖x-y‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (ula_pair_antitone U L hconv hU hLip hh hstep x y w (Nat.zero_le n)) 2
  refine pair_weight_integral synchronousGaussian d a
    (A := (V x + V y) / 2) (F := (V x + V y) / 2 / 2 + P ^ 16) (S := P ^ 17) (sq_nonneg _)
    (div_nonneg (add_nonneg (hv x) (hv y)) (by norm_num)) (((hmX x).sub (hmX y)).norm.pow_const 2)
    (fun _ ↦ sq_nonneg _) (((hi x).1.add (hi y).1).div_const 2)
    (fun w ↦ div_nonneg (add_nonneg (hv _) (hv _)) (by norm_num)) hpath
    (ula_pair_local U L hconv hU hLip c P hP hLP hh hstep n ht ht' hD x y)
    ?_ (by unfold pairBeta; positivity)
    (fun _ hd ha hb hc ↦ pair_scalar hd ha hb hc (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))) (B := P ^ 16) (by positivity)
      (by rw [pow_succ' P 16]; gcongr; linarith) rfl)
  unfold a
  rw [integral_div, integral_add (hi x).1 (hi y).1]
  linarith only [(hi x).2, (hi y).2]

end ULA.Convex
