import UnadjustedLangevin.Convex.DiagonalLaw

set_option linter.style.header false

/-! # The finite-time and stationary laws of diagonal ULA -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace ULA.Convex.Diagonal

variable {d : ℕ} {α : Fin d → ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private lemma scale_char (a : Fin d → ℝ) (t : E) :
    charFun ((stdGaussian E).map (scale a)) t =
      charFun (stdGaussian E) (scale a t) := by
  rw [charFun_apply, charFun_apply, integral_map (measurable_scale a).aemeasurable
    (by fun_prop)]
  have hi (x : E) : ⟪scale a x, t⟫ = ⟪x, scale a t⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [scale_apply, scale_apply, Real.inner_apply, Real.inner_apply]
    ring
  simp_rw [hi]

private theorem noise_sum {a s : Fin d → ℝ} {b : ℝ} (hv : ∀ i, s i ^ 2 = a i ^ 2 + b ^ 2) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun p ↦ scale a p.1 + b • p.2) =
      (stdGaussian E).map (scale s) := by
  let G := stdGaussian E
  let B (z : E) := b • z
  have hm : Measurable B := measurable_id.const_smul b
  have hprob (r : Fin d → ℝ) : IsProbabilityMeasure (G.map (scale r)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_scale r).aemeasurable).mpr inferInstance
  have he : (G.prod G).map (fun p ↦ scale a p.1 + b • p.2) =
      ((G.map (scale a)).prod (G.map B)).map (fun p ↦ p.1 + p.2) := by
    rw [Measure.map_prod_map _ _ (measurable_scale a) hm,
      Measure.map_map (by fun_prop) ((measurable_scale a).prodMap hm)]
    rfl
  have h₁ := hprob a
  have h₂ : IsProbabilityMeasure (G.map B) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have h₃ := hprob s
  rw [he]
  change _ = G.map (scale s)
  apply Measure.ext_of_charFun
  rw [charFun_map_add_prod_eq_mul]
  funext t
  have hnorm : (‖scale s t‖ : ℂ) ^ 2 =
      (‖scale a t‖ : ℂ) ^ 2 + (‖b • t‖ : ℂ) ^ 2 := by
    suffices hn : ‖scale s t‖ ^ 2 = ‖scale a t‖ ^ 2 + ‖b • t‖ ^ 2 by exact_mod_cast hn
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (s i * t i) ^ 2 = (a i * t i) ^ 2 + (b * t i) ^ 2
    rw [mul_pow, hv]
    ring
  simp only [Pi.mul_apply, B, G, charFun_map_smul, scale_char, charFun_stdGaussian,
    ← Complex.exp_add, hnorm]
  congr 1
  ring

theorem step [NeZero d] (ha : ∀ i, 0 < α i) (c u : E) {h : ℝ} (hh : 0 < h)
    {r s : Fin d → ℝ} (hv : ∀ i, s i ^ 2 = ((1 - α i * h) * r i) ^ 2 + 2 * h) :
    ulaLawStep (potential α c) h (law (c + u) r) =
      law (c + scale (fun i ↦ 1 - α i * h) u) s := by
  let G := stdGaussian E
  let U := potential α c
  let F := affine (c + u) r
  let A (i : Fin d) := 1 - α i * h
  let V := fun i ↦ A i * r i
  let B (z : E) := c + scale A u + z
  let S (p : E × E) := scale V p.1 + Real.sqrt (2 * h) • p.2
  have hF : Measurable F := measurable_affine _ _
  have hB : Measurable B := by unfold B; fun_prop
  have hS : Measurable S :=
    ((measurable_scale _).comp measurable_fst).add (measurable_snd.const_smul (Real.sqrt (2 * h)))
  have ht : (G.map F).prod G = (G.prod G).map (Prod.map F id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map G G hF measurable_id
  obtain ⟨_, _, ⟨_, _, hLip⟩, _⟩ := admissible ha c
  have hsum : (G.prod G).map S = G.map (scale s) :=
    noise_sum (a := V) (b := Real.sqrt (2 * h))
      (fun i ↦ by rw [Real.sq_sqrt (by positivity)]; exact hv i)
  have he : (fun p : E × E ↦ malaProposal U h p.1 p.2) ∘ (Prod.map F id) = B ∘ S := by
    funext p
    change malaProposal U h (F p.1) p.2 = B (S p)
    ext i
    change F p.1 i - h * gradient (potential α c) (F p.1) i + Real.sqrt (2 * h) * p.2 i =
      c i + A i * u i + (V i * p.1 i + Real.sqrt (2 * h) * p.2 i)
    rw [potential_gradient, show F p.1 i = c i + u i + r i * p.1 i by rfl]
    unfold V A
    ring
  change ulaLawStep U h (G.map F) = _
  rw [ulaLawStep, ht, Measure.map_map (malaProposal_measurable U h _ hLip)
    (hF.prodMap measurable_id), he, ← Measure.map_map hB hS, hsum,
    Measure.map_map hB (measurable_scale _)]
  rfl

/-- ULA stationary standard deviations at a stable step. -/
def stationaryScale (α : Fin d → ℝ) (h : ℝ) (i : Fin d) :=
  (Real.sqrt (1 - α i * h / 2))⁻¹ * (Real.sqrt (α i))⁻¹

/-- Standard deviations after n steps from a point. -/
def iterateScale (α : Fin d → ℝ) (h : ℝ) (n : ℕ) (i : Fin d) :=
  Real.sqrt (1 - ((1 - α i * h) ^ n) ^ 2) * stationaryScale α h i

private lemma stationary_sq (ha : ∀ i, 0 < α i) {h : ℝ} (hs : ∀ i, α i * h < 2) (i : Fin d) :
    stationaryScale α h i ^ 2 = 1 / (α i * (1 - α i * h / 2)) := by
  unfold stationaryScale
  rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by linarith only [hs i]), Real.sq_sqrt (ha i).le,
    one_div, mul_inv, mul_comm]

private lemma iterate_sq (ha : ∀ i, 0 < α i) {h : ℝ} (hh : 0 < h)
    (hs : ∀ i, α i * h < 2) (n : ℕ) (i : Fin d) :
    iterateScale α h n i ^ 2 =
      (1 - ((1 - α i * h) ^ n) ^ 2) / (α i * (1 - α i * h / 2)) := by
  have hm : ((1 - α i * h) ^ n) ^ 2 ≤ 1 := by
    rw [← pow_mul, mul_comm n, pow_mul]
    apply pow_le_one₀ (sq_nonneg _)
    nlinarith only [mul_nonneg (mul_pos (ha i) hh).le (sub_nonneg.mpr (hs i).le)]
  rw [iterateScale, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hm), stationary_sq ha hs,
    ← mul_div_assoc, mul_one]

/-- The diagonally inflated Gaussian is stationary throughout the stability interval. -/
theorem invariant [NeZero d] (ha : ∀ i, 0 < α i) (c : E) {h : ℝ} (hh : 0 < h)
    (hs : ∀ i, α i * h < 2) :
    ulaLawStep (potential α c) h (law c (stationaryScale α h)) =
      law c (stationaryScale α h) := by
  have he : ∀ i, stationaryScale α h i ^ 2 =
      ((1 - α i * h) * stationaryScale α h i) ^ 2 + 2 * h := by
    intro i
    rw [mul_pow, stationary_sq ha hs]
    have hp : 0 < 1 - α i * h / 2 := by linarith only [hs i]
    rw [← mul_div_assoc, div_eq_iff (mul_pos (ha i) hp).ne', add_mul,
      div_mul_cancel₀ _ (mul_pos (ha i) hp).ne']
    ring
  simpa using step ha c 0 hh he

/-- The exact law of the fixed-step ULA iterate from any prescribed point. -/
theorem iterate_law [NeZero d] (ha : ∀ i, 0 < α i) (c x : E) {h : ℝ} (hh : 0 < h)
    (hs : ∀ i, α i * h < 2) (n : ℕ) :
    (ulaLawStep (potential α c) h)^[n] (Measure.dirac x) =
      law (c + scale (fun i ↦ (1 - α i * h) ^ n) (x - c)) (iterateScale α h n) := by
  induction n with
  | zero =>
    have he : affine (c + scale (fun i ↦ (1 - α i * h) ^ 0) (x - c)) (iterateScale α h 0) =
        fun _ ↦ x := by
      ext z i
      change c i + (1 - α i * h) ^ 0 * (x i - c i) + iterateScale α h 0 i * z i = x i
      simp [iterateScale]
    rw [law, he]
    simp [Measure.map_const]
  | succ n ih =>
    have he : scale (fun i ↦ (1 - α i * h) ^ (n + 1)) (x - c) =
        scale (fun i ↦ 1 - α i * h) (scale (fun i ↦ (1 - α i * h) ^ n) (x - c)) := by
      ext i
      rw [scale_apply, scale_apply, scale_apply, pow_succ', mul_assoc]
    rw [Function.iterate_succ_apply', ih, he]
    apply step ha _ _ hh
    intro i
    rw [iterate_sq ha hh hs, mul_pow, iterate_sq ha hh hs, pow_succ]
    have hp : 0 < 1 - α i * h / 2 := by linarith only [hs i]
    rw [← mul_div_assoc, div_eq_iff (mul_pos (ha i) hp).ne', add_mul,
      div_mul_cancel₀ _ (mul_pos (ha i) hp).ne']
    ring

end ULA.Convex.Diagonal
