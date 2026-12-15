import UnadjustedLangevin.Convex.RootLocal

set_option linter.style.header false

/-! # A contraction for weighted oscillations

Center the test and clip it to the unit interval about zero. The Gaussian
shift controls the clipped test after arbitrarily many bisections and the
radial drift controls the discarded part. The required elapsed time scales
quadratically in the inverse radial exponent.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

omit [Fintype ι] in
/-- A bound on pairwise differences gives a common point in the intervals
[f(z) − W(z), f(z) + W(z)]. -/
theorem root_oscillation_center (f W : E → ℝ)
    (hosc : ∀ x y, f x - f y ≤ W x + W y) :
    ∃ l : ℝ, ∀ z, |f z - l| ≤ W z := by
  let S := range (fun z ↦ f z + W z)
  have hlow (x : E) : f x - W x ∈ lowerBounds S := by
    rintro _ ⟨y, rfl⟩
    linarith only [hosc x y]
  have hB : BddBelow S := ⟨_, hlow 0⟩
  refine ⟨sInf S, fun z ↦ abs_le.mpr ?_⟩
  have h₀ : f z - W z ≤ sInf S := le_csInf (range_nonempty _) (hlow z)
  have h₁ : sInf S ≤ f z + W z := csInf_le hB ⟨z, rfl⟩
  constructor <;> linarith only [h₀, h₁]

omit [Fintype ι] in
private theorem root_oscillation_split (f V : E → ℝ) (hf : Measurable f)
    (hV : ∀ z, 0 ≤ V z)
    (hosc : ∀ x y, f x - f y ≤ (1 + V x / 32) + (1 + V y / 32)) :
    ∃ (l : ℝ) (g : E → ℝ), Measurable g ∧ (∀ z, |g z| ≤ 1) ∧
      ∀ z, |f z - g z - l| ≤ V z / 32 := by
  obtain ⟨l, hl⟩ := root_oscillation_center f (fun z ↦ 1 + V z / 32) hosc
  let g (z : E) := max (-1) (min 1 (f z - l))
  refine ⟨l, g, by unfold g; fun_prop, ?_, ?_⟩
  · intro z
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  intro z
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hl z)
  unfold g
  rw [abs_le]
  rcases le_total (f z - l) (-1) with h | h
  · rw [max_eq_left ((min_le_right _ _).trans h)]
    constructor <;> linarith only [h₁, h, hV z]
  · rw [max_eq_right (le_min (by norm_num) h)]
    rcases le_total (f z - l) 1 with h' | h'
    · rw [min_eq_right h']
      constructor <;> linarith only [hV z]
    · rw [min_eq_left h']
      constructor <;> linarith only [h₂, h', hV z]

omit [Fintype ι] in
private theorem root_oscillation_remainder (μ : Measure E) [IsProbabilityMeasure μ]
    (f g V : E → ℝ) (l : ℝ) (hf : Measurable f) (hg : Integrable g μ)
    (hV : Integrable V μ) (hem : ∀ z, |f z - g z - l| ≤ V z / 32) :
    |(∫ z, f z ∂μ) - (∫ z, g z ∂μ) - l| ≤ (∫ z, V z ∂μ) / 32 := by
  have hbound (z : E) : ‖f z - g z - l‖ ≤ V z / 32 := by
    rw [Real.norm_eq_abs]
    exact hem z
  have hrem : Integrable (fun z ↦ f z - g z - l) μ :=
    (hV.div_const _).mono'
      ((hf.aestronglyMeasurable.sub hg.aestronglyMeasurable).sub
        aestronglyMeasurable_const) (ae_of_all _ hbound)
  have hfi : Integrable f μ := by
    convert ((hrem.add (integrable_const l)).add hg) using 1
    ext z
    simp only [Pi.add_apply, sub_add_cancel]
  have hfg : Integrable (fun z ↦ f z - g z) μ := hfi.sub hg
  have hb := (norm_integral_le_integral_norm (fun z ↦ f z - g z - l) (μ := μ)).trans
    (integral_mono hrem.norm (hV.div_const 32) hbound)
  rw [Real.norm_eq_abs, integral_sub hfg (integrable_const l),
    integral_sub hfi hg, integral_const, probReal_univ, one_smul, integral_div] at hb
  exact hb

private theorem root_oscillation_shift (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (a : ℝ) (ha : 0 < a)
    {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (n : ℕ) (ht : 6 / a ^ 2 ≤ (n : ℝ) * h)
    (g : E → ℝ) (hg : Measurable g) (hg₁ : ∀ z, |g z| ≤ 1) (x y : E) :
    let m (z : E) := ∫ w, g w ∂((ulaLawStep U h)^[n] (Measure.dirac z))
    (m x - m y) ^ 2 ≤ 12 / 143 * a ^ 2 * ‖x - y‖ ^ 2 := by
  intro m
  let μ (z : E) := (ulaLawStep U h)^[n] (Measure.dirac z)
  have hp (z : E) : IsProbabilityMeasure (μ z) :=
    ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac z) n
  have hg₂ (z : E) : MemLp g 2 (μ z) :=
    MemLp.of_bound hg.aestronglyMeasurable 1
      (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hg₁ w)
  have hsq (z : E) : (∫ w, g w ^ 2 ∂μ z) ≤ 1 := by
    simpa using (integral_mono (hg₂ z).integrable_sq (integrable_const (1 : ℝ))
      (fun w ↦ by simpa only [sq_abs, one_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (hg₁ w) 2))
  have ht₀ : 0 < (n : ℝ) * h := lt_of_lt_of_le (by positivity) ht
  have hn : 0 < n := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at ht₀
  have hloc (u v : E) (hd : ‖u - v‖ ^ 2 ≤ (n : ℝ) * h / 72) :
      (m u - m v) ^ 2 ≤ 12 / 143 * a ^ 2 * ‖u - v‖ ^ 2 * 1 := by
    have hs := convex_ula_shift_variance U L hU hconv hLip hh hstep n hn u v g hg
      (hg₂ u) (hg₂ v)
    have hcoef : Real.exp (‖u - v‖ ^ 2 / (2 * n * h)) - 1 ≤
        12 / 143 * a ^ 2 * ‖u - v‖ ^ 2 := by
      have hfac := root_shift_factor (D := 2 * ‖u - v‖ ^ 2) (t := 2 * ((n:ℝ) * h)) ha
        (by rw [show 12 / a ^ 2 = 2 * (6 / a ^ 2) by ring]; gcongr)
        (by positivity) (by linarith only [hd])
      rw [show 2 * ‖u - v‖ ^ 2 / (2 * (2 * ((n:ℝ) * h))) =
        ‖u - v‖ ^ 2 / (2 * n * h) by ring] at hfac
      linarith only [hfac]
    exact hs.trans ((mul_le_mul_of_nonneg_left
      ((sub_le_self _ (sq_nonneg _)).trans (hsq v))
      (sub_nonneg.mpr (Real.one_le_exp (by positivity)))).trans
      (mul_le_mul_of_nonneg_right hcoef zero_le_one))
  simpa using dyadic_weighted_bound m (fun _ ↦ 1) (by positivity)
    (by positivity) (fun _ _ ↦ by norm_num) hloc x y

private theorem root_oscillation_scalar {a : ℝ} (ha : 0 < a) (x y c : E)
    {d : ℝ} (hd : d ^ 2 ≤ 12 / 143 * a ^ 2 * ‖x - y‖ ^ 2) :
    let A := (harrisLyapunov a (x - c) + harrisLyapunov a (y - c)) / 2
    d ≤ 33 / 32 + 35 / 768 * A := by
  intro A
  have hA : 0 ≤ A := by unfold A harrisLyapunov; positivity
  have hr (u : E) : a ^ 2 * ‖u - c‖ ^ 2 ≤ 13 / 24 * harrisLyapunov a (u - c) := by
    have h := root_radius_sq ha (u - c)
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha)] at h
    exact (mul_comm _ _).le.trans h
  have htri : ‖x - y‖ ≤ ‖x - c‖ + ‖y - c‖ := by simpa using norm_sub_le (x-c) (y-c)
  have hs : ‖x - y‖ ^ 2 ≤ 2 * (‖x - c‖ ^ 2 + ‖y - c‖ ^ 2) := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖x-c‖ - ‖y-c‖)]
  have hsq : d ^ 2 ≤ 2 / 11 * A := by
    unfold A
    linarith only [hd, hr x, hr y, mul_le_mul_of_nonneg_left hs (sq_nonneg a)]
  have hcomp : d ^ 2 ≤ (33 / 32 + 35 / 768 * A) ^ 2 := by
    linarith only [hsq, hA, sq_nonneg (33 / 32 - 35 / 768 * A)]
  exact le_of_sq_le_sq hcomp (by positivity)

/-- Each block of elapsed time at least 6/a² with radial drift contracts
the weighted oscillation of every measurable test by a factor of 3/4. -/
theorem ula_root_oscillation (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (c : E) (a : ℝ) (ha : 0 < a)
    {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (n : ℕ) (ht : 6 / a ^ 2 ≤ (n : ℝ) * h)
    (hD : ∀ x, let μ := (ulaLawStep U h)^[n] (Measure.dirac x)
      Integrable (fun z ↦ harrisLyapunov a (z - c)) μ ∧
        (∫ z, harrisLyapunov a (z - c) ∂μ) ≤ harrisLyapunov a (x - c) / 48 + 15 / 2)
    (f : E → ℝ) (hf : Measurable f)
    (hosc : ∀ x y, f x - f y ≤
      (1 + harrisLyapunov a (x - c) / 32) + (1 + harrisLyapunov a (y - c) / 32))
    (x y : E) :
    (∫ z, f z ∂((ulaLawStep U h)^[n] (Measure.dirac x))) -
      (∫ z, f z ∂((ulaLawStep U h)^[n] (Measure.dirac y))) ≤
      3 / 4 * ((1 + harrisLyapunov a (x - c) / 32) +
        (1 + harrisLyapunov a (y - c) / 32)) := by
  let V (z : E) := harrisLyapunov a (z - c)
  let μ (z : E) := (ulaLawStep U h)^[n] (Measure.dirac z)
  have hp (z : E) : IsProbabilityMeasure (μ z) :=
    ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac z) n
  obtain ⟨l, g, hg, hg₁, hrem⟩ :=
    root_oscillation_split f V hf (fun _ ↦ Real.exp_nonneg _) hosc
  have hb (z : E) :
      |(∫ w, f w ∂μ z) - (∫ w, g w ∂μ z) - l| ≤ (V z / 48 + 15 / 2) / 32 := by
    have hgi : Integrable g (μ z) :=
      Integrable.of_bound hg.aestronglyMeasurable 1
        (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hg₁ w)
    exact (root_oscillation_remainder (μ z) f g V l hf hgi (hD z).1 hrem).trans
      (div_le_div_of_nonneg_right (hD z).2 (by norm_num))
  have hs := root_oscillation_shift U L hconv hU hLip a ha hh hstep n ht g hg hg₁ x y
  have hd := root_oscillation_scalar ha x y c hs
  have hx := (abs_le.mp (hb x)).2
  have hy := (abs_le.mp (hb y)).1
  dsimp only [μ, V] at hd hx hy
  linarith only [hd, hx, hy]

end ULA.Convex
