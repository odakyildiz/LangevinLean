import UnadjustedLangevin.Convex.UniformBound
import UnadjustedLangevin.GaussianProposalDensity
import Mathlib.Analysis.Complex.ExponentialBounds

set_option linter.style.header false

/-! # A Gaussian shift estimate for the ordinary convex Euler chain

A shift spread over n proposals bounds the square of an endpoint probability
by another endpoint probability times exp(‖x-y‖²/(2 n h)). Its cost depends
on the elapsed time and has no factor involving the dimension. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private def shiftDensity (a : ℝ) (x z : E) : ℝ :=
  radialGaussianNormalizer (H := E) a * Real.exp (-a * ‖z - x‖ ^ 2)

private lemma shiftDensity_pos {a : ℝ} (ha : 0 < a) (x z : E) :
    0 < shiftDensity a x z :=
  mul_pos (radialGaussianNormalizer_pos a ha) (Real.exp_pos _)

private lemma shifted_integral_eq {h : ℝ} (hh : 0 < h) (x : E)
    {f : E → ℝ} (hf : Measurable f) :
    (∫ ξ, f (x + Real.sqrt (2 * h) • ξ) ∂stdGaussian E) =
      ∫ z, shiftDensity (1 / (4 * h)) x z * f z := by
  have hmap : Measurable (fun ξ : E ↦ x + Real.sqrt (2 * h) • ξ) := by fun_prop
  rw [← integral_map hmap.aemeasurable hf.aestronglyMeasurable,
    gaussian_proposal_radial_density h hh]
  have hmeas : Measurable (radialGaussianDensity (1 / (4 * h)) x) := by
    unfold radialGaussianDensity
    fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ ↦
    ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun z ↦ by
    change (ENNReal.ofReal (shiftDensity _ x z)).toReal • f z = _
    rw [ENNReal.toReal_ofReal (shiftDensity_pos (by positivity) x z).le, smul_eq_mul]

/-- Completing the square keeps the Gaussian normalizer unchanged. -/
private lemma shiftDensity_sq (a : ℝ) (x y z : E) :
    shiftDensity a x z ^ 2 = Real.exp (2 * a * ‖x - y‖ ^ 2) *
      shiftDensity a y z * shiftDensity a (x + (x - y)) z := by
  have hp := parallelogram_law_with_norm ℝ (z - x) (x - y)
  rw [show z - x + (x - y) = z - y by abel,
      show z - x - (x - y) = z - (x + (x - y)) by abel] at hp
  have he : -a * ‖z - x‖ ^ 2 + -a * ‖z - x‖ ^ 2 =
      2 * a * ‖x - y‖ ^ 2 + -a * ‖z - y‖ ^ 2 + -a * ‖z - (x + (x - y))‖ ^ 2 := by
    linarith only [congrArg (fun r : ℝ ↦ a * r) hp]
  unfold shiftDensity
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, he, Real.exp_add, Real.exp_add]
  ring

/-- A Gaussian shift costs exp(‖x-y‖²/(2h)) in the power-two Harnack inequality.
Integrate the Young inequality for the density ratio to avoid dividing by a
possibly zero event probability. -/
private lemma gaussian_shift_sq {h : ℝ} (hh : 0 < h) (x y : E)
    {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hf₁ : ∀ z, ‖f z‖ ≤ B) :
    (∫ ξ, f (x + Real.sqrt (2 * h) • ξ) ∂stdGaussian E) ^ 2 ≤
      Real.exp (‖x - y‖ ^ 2 / (2 * h)) *
        ∫ ξ, f (y + Real.sqrt (2 * h) • ξ) ^ 2 ∂stdGaussian E := by
  let a := 1 / (4 * h)
  let C := Real.exp (2 * a * ‖x - y‖ ^ 2)
  let u := x + (x - y)
  let s := ∫ z, shiftDensity a x z * f z
  have ha : 0 < a := by unfold a; positivity
  have hi (v : E) : Integrable (shiftDensity a v) volume :=
    integrable_radialGaussianDensity_real a ha v
  have hX := (hi x).mul_bdd hf.aestronglyMeasurable (ae_of_all _ hf₁)
  have hY := (hi y).mul_bdd (hf.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun z ↦ show ‖f z ^ 2‖ ≤ B ^ 2 by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hf₁ z) 2)
  have hp (z : E) :
      2 * s * (shiftDensity a x z * f z) ≤ s ^ 2 * shiftDensity a u z +
        C * (shiftDensity a y z * f z ^ 2) := by
    apply (mul_le_mul_iff_left₀ (shiftDensity_pos ha u z)).mp
    have he : (shiftDensity a x z * f z) ^ 2 =
        C * shiftDensity a y z * shiftDensity a u z * f z ^ 2 := by
      rw [mul_pow, shiftDensity_sq]
    nlinarith only [sq_nonneg (s * shiftDensity a u z - shiftDensity a x z * f z), he]
  have hI := integral_mono (hX.const_mul (2*s))
    (((hi u).const_mul (s^2)).add (hY.const_mul C)) hp
  simp only [Pi.add_apply] at hI
  rw [integral_const_mul, integral_add ((hi u).const_mul (s^2)) (hY.const_mul C),
    integral_const_mul, integral_const_mul,
    show (∫ z, shiftDensity a u z) = 1 from integral_radialGaussianDensity_real a ha u,
    mul_one] at hI
  rw [shifted_integral_eq hh x hf, shifted_integral_eq hh y (hf.pow_const 2),
    show ‖x - y‖ ^ 2 / (2 * h) = 2 * a * ‖x - y‖ ^ 2 by unfold a; ring]
  change s ^ 2 ≤ C * ∫ z, shiftDensity a y z * f z ^ 2
  change 2 * s * s ≤ s ^ 2 + C * ∫ z, shiftDensity a y z * f z ^ 2 at hI
  linarith

def shiftTest (U : E → ℝ) (h : ℝ) (f : E → ℝ) : ℕ → E → ℝ
  | 0 => f
  | k + 1 => fun x ↦ ∫ ξ, shiftTest U h f k (malaProposal U h x ξ) ∂stdGaussian E

lemma shiftTest_measurable (U : E → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
    (h : ℝ) {f : E → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (shiftTest U h f n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [shiftTest]
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact (ih.comp (malaProposal_measurable U h L hLip)).stronglyMeasurable

lemma shiftTest_bound (U : E → ℝ) (h : ℝ) {f : E → ℝ} {B : ℝ}
    (hB : ∀ z, ‖f z‖ ≤ B) (n : ℕ) (x : E) :
    ‖shiftTest U h f n x‖ ≤ B := by
  induction n generalizing x with
  | zero => exact hB x
  | succ n ih =>
    rw [shiftTest]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun ξ ↦ ih (malaProposal U h x ξ))
      |>.trans (by simp)

/-- Pull the bounded test back along the independent Gaussian proposals. -/
lemma shiftTest_law (U : E → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
    (h : ℝ) {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) (n : ℕ)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    (∫ x, f x ∂(ulaLawStep U h)^[n] μ) = ∫ x, shiftTest U h f n x ∂μ := by
  induction n generalizing μ with
  | zero => rfl
  | succ n ih =>
    have := ulaLawStep_iterate_isProbability U L hLip h μ 1
    have hμ : IsProbabilityMeasure (ulaLawStep U h μ) := this
    have hmeas := shiftTest_measurable U L hLip h hf n
    have hp := malaProposal_measurable U h L hLip
    rw [Function.iterate_succ_apply, ih, shiftTest, ulaLawStep,
      integral_map hp.aemeasurable hmeas.aestronglyMeasurable]
    apply integral_prod
    exact (integrable_const B).mono' (hmeas.comp hp).aestronglyMeasurable
      (ae_of_all _ fun p ↦ shiftTest_bound U h hB n _)

omit [Fintype ι] in
private lemma shift_pow_bound {f : E → ℝ} {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) (z : E) :
    ‖f z ^ 2‖ ≤ B ^ 2 := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hB z) _

private lemma shift_intermediate (x y : E) (k : ℕ) (r : ℝ)
    (hxy : ‖x - y‖ ≤ ((k : ℝ) + 1) * r) :
    ∃ z : E, ‖x - z‖ ≤ r ∧ ‖z - y‖ ≤ (k : ℝ) * r := by
  let s := (k : ℝ) + 1
  have hs : 0 < s := by unfold s; positivity
  let v := s⁻¹ • (x - y)
  have hv : ‖v‖ ≤ r := by
    unfold v
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), inv_mul_le_iff₀ hs]
    exact hxy
  refine ⟨y + (k : ℝ) • v, ?_, ?_⟩
  · have he : s • v = x - y := smul_inv_smul₀ hs.ne' _
    unfold s at he
    rw [add_smul, one_smul] at he
    rw [show x - (y + (k : ℝ) • v) = v by rw [← sub_sub, ← he, add_sub_cancel_left]]
    exact hv
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hv (by positivity)

/-- The allowed separation is n times a shift budget r. Couple the remaining
k steps after paying once for a shift of at most r in the first Gaussian. -/
private theorem shiftTest_harnack (U : E → ℝ) (L : ℝ≥0) (hU : Differentiable ℝ U)
    (hconv : ConvexOn ℝ univ U) (hLip : LipschitzWith L (gradient U))
    {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    {F : E → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ z, ‖F z‖ ≤ B)
    (n : ℕ) (x y : E) (r : ℝ)
    (hxy : ‖x - y‖ ≤ (n : ℝ) * r) :
    shiftTest U h F n x ^ 2 ≤ Real.exp ((n : ℝ) * r ^ 2 / (2 * h)) *
      shiftTest U h (fun z ↦ F z ^ 2) n y := by
  induction n generalizing x y with
  | zero =>
    have he : x = y := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hxy))
    subst y
    simp [shiftTest]
  | succ k ih =>
    let m := x - h • gradient U x
    let w := y - h • gradient U y
    have hmw : ‖m - w‖ ≤ ((k : ℝ) + 1) * r := by
      have hnon := convex_proposal_nonexpansive U L hconv hU hLip hh.le
        (by linarith only [hstep]) x y 0
      simpa only [m, w, malaProposal, add_sub_add_right_eq_sub, Nat.cast_succ]
        using hnon.trans hxy
    obtain ⟨z, hmz, hzw⟩ := shift_intermediate m w k r hmw
    let f := shiftTest U h F k
    let g := shiftTest U h (fun z ↦ F z ^ 2) k
    let X (t ξ : E) := t + Real.sqrt (2 * h) • ξ
    let C := Real.exp ((k : ℝ) * r ^ 2 / (2 * h))
    have hf : Measurable f := shiftTest_measurable U L hLip h hF k
    have hg : Measurable g := shiftTest_measurable U L hLip h (hF.pow_const 2) k
    have hf₁ : ∀ v, ‖f v‖ ≤ B := shiftTest_bound U h hB k
    have hg₁ : ∀ v, ‖g v‖ ≤ B ^ 2 := shiftTest_bound U h (shift_pow_bound hB) k
    have hX (t : E) : Measurable (X t) := by unfold X; fun_prop
    have hsq : Integrable (fun ξ ↦ f (X z ξ) ^ 2) (stdGaussian E) := by
      exact (integrable_const (B ^ 2)).mono' ((hf.comp (hX z)).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ shift_pow_bound hf₁ _)
    have hlin : Integrable (fun ξ ↦ g (X w ξ)) (stdGaussian E) :=
      (integrable_const (B ^ 2)).mono' (hg.comp (hX w)).aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ hg₁ _)
    have hi : (∫ ξ, f (X z ξ) ^ 2 ∂stdGaussian E) ≤ C * ∫ ξ, g (X w ξ) ∂stdGaussian E := by
      rw [← integral_const_mul]
      apply integral_mono hsq (hlin.const_mul C)
      intro ξ
      apply ih
      simpa only [X, add_sub_add_right_eq_sub] using hzw
    rw [shiftTest, shiftTest]
    change (∫ ξ, f (X m ξ) ∂stdGaussian E) ^ 2 ≤ _ * ∫ ξ, g (X w ξ) ∂stdGaussian E
    calc
      _ ≤ Real.exp (‖m - z‖ ^ 2 / (2 * h)) * ∫ ξ, f (X z ξ) ^ 2 ∂stdGaussian E :=
        gaussian_shift_sq hh m z hf hf₁
      _ ≤ Real.exp (r ^ 2 / (2 * h)) * (C * ∫ ξ, g (X w ξ) ∂stdGaussian E) := by
        apply mul_le_mul _ hi (integral_nonneg (fun _ ↦ sq_nonneg _)) (Real.exp_nonneg _)
        gcongr
      _ = _ := by
        unfold C
        rw [← mul_assoc, ← Real.exp_add, Nat.cast_succ,
          show r ^ 2 / (2 * h) + (k : ℝ) * r ^ 2 / (2 * h) =
            ((k : ℝ) + 1) * r ^ 2 / (2 * h) by ring]

/-- Power-two Harnack estimate for all positive times and all bounded real tests.
The iteration is the original ULA law step, with no modification of its kernel. -/
theorem convex_ula_shift_bounded (U : E → ℝ) (L : ℝ≥0) (hU : Differentiable ℝ U)
    (hconv : ConvexOn ℝ univ U) (hLip : LipschitzWith L (gradient U))
    {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (n : ℕ) (hn : 0 < n) (x y : E) (f : E → ℝ) (hf : Measurable f)
    {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) :
    (∫ z, f z ∂((ulaLawStep U h)^[n] (Measure.dirac x))) ^ 2 ≤
      Real.exp (‖x - y‖ ^ 2 / (2 * n * h)) *
        (∫ z, f z ^ 2 ∂((ulaLawStep U h)^[n] (Measure.dirac y))) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [shiftTest_law U L hLip h hf hB n,
      shiftTest_law U L hLip h (hf.pow_const 2) (shift_pow_bound hB) n,
      integral_dirac, integral_dirac]
  have hsep : ‖x - y‖ ≤ (n : ℝ) * (‖x - y‖ / (n : ℝ)) := by
    rw [mul_div_cancel₀ _ hn'.ne']
  have hpower := shiftTest_harnack U L hU hconv hLip hh hstep hf hB n x y _ hsep
  rwa [show (n : ℝ) * (‖x - y‖ / (n : ℝ)) ^ 2 / (2 * h) =
    ‖x - y‖ ^ 2 / (2 * n * h) by field_simp] at hpower

/-- Power-two Harnack estimate for all positive times and all measurable events.
The iteration is the original ULA law step, with no modification of its kernel. -/
theorem convex_ula_shift_harnack (U : E → ℝ) (L : ℝ≥0) (hU : Differentiable ℝ U)
    (hconv : ConvexOn ℝ univ U) (hLip : LipschitzWith L (gradient U))
    {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (n : ℕ) (hn : 0 < n) (x y : E) {A : Set E} (hA : MeasurableSet A) :
    ((ulaLawStep U h)^[n] (Measure.dirac x)).real A ^ 2 ≤
      Real.exp (‖x - y‖ ^ 2 / (2 * n * h)) *
        ((ulaLawStep U h)^[n] (Measure.dirac y)).real A := by
  let f : E → ℝ := A.indicator 1
  have hf : Measurable f := measurable_one.indicator hA
  have hb (z : E) : ‖f z‖ ≤ 1 := by by_cases hz : z ∈ A <;> simp [f, hz]
  have hs : (fun z ↦ f z ^ 2) = f := by
    ext z
    by_cases hz : z ∈ A <;> simp [f, hz]
  have hp := convex_ula_shift_bounded U L hU hconv hLip hh hstep n hn x y f hf hb
  rw [hs] at hp
  simpa only [f, integral_indicator_one hA] using hp

/-- Uniform smoothing over a ball whose squared diameter is at most the elapsed
time. The numerical slack follows from exp(1/2) ≤ 3. -/
theorem convex_ula_shift_smoothing (U : E → ℝ) (L : ℝ≥0) (hU : Differentiable ℝ U)
    (hconv : ConvexOn ℝ univ U) (hLip : LipschitzWith L (gradient U))
    {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (n : ℕ) (hn : 0 < n) (x y : E) (hxy : ‖x - y‖ ^ 2 ≤ (n : ℝ) * h)
    {A : Set E} (hA : MeasurableSet A) :
    ((ulaLawStep U h)^[n] (Measure.dirac x)).real A ≤
      ((ulaLawStep U h)^[n] (Measure.dirac y)).real A + 7 / 8 := by
  have he : Real.exp (‖x - y‖ ^ 2 / (2 * n * h)) ≤ 3 := by
    apply le_trans _ Real.exp_one_lt_three.le
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hxy, sq_nonneg ‖x-y‖]
  have hp := (convex_ula_shift_harnack U L hU hconv hLip hh hstep n hn x y hA).trans
    (mul_le_mul_of_nonneg_right he measureReal_nonneg)
  nlinarith only [hp,
    sq_nonneg (((ulaLawStep U h)^[n] (Measure.dirac x)).real A - 3 / 2)]

end ULA.Convex
