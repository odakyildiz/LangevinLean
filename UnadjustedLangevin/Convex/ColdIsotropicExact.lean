import UnadjustedLangevin.Convex.ColdIsotropicUpper

set_option linter.style.header false

/-! # Exact absolute Wasserstein distance for spherical Gaussian ULA

An arbitrary coupling pays the squared difference of the means plus the
squared L² distance between the centered variables. The reverse triangle
inequality bounds the latter from below. Using the same Gaussian vector for
both marginal laws realizes equality, including when one law is a point mass.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace ULA.Convex

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem spherical_rms {P : Measure Ω} {X : Ω → E} (hX : MemLp X 2 P) :
    eLpNorm X 2 P = ENNReal.ofReal (Real.sqrt (∫ z, ‖X z‖ ^ 2 ∂P)) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div] using
    hX.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)

private theorem spherical_rms_shift {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E}
    (hX : MemLp X 2 P) (hzero : ∫ z, X z ∂P = 0) (u : E) :
    eLpNorm (fun z ↦ u + X z) 2 P =
      ENNReal.ofReal (Real.sqrt (‖u‖ ^ 2 + ∫ z, ‖X z‖ ^ 2 ∂P)) := by
  have hi := hX.integrable (by norm_num)
  have hj : Integrable (fun z ↦ 2 * ⟪u, X z⟫) P := (hi.const_inner u).const_mul 2
  have hs : MemLp (fun z ↦ u + X z) 2 P := (memLp_const u).add hX
  rw [spherical_rms hs]
  simp_rw [norm_add_sq_real]
  have hk : Integrable (fun z ↦ ‖u‖ ^ 2 + 2 * ⟪u, X z⟫) P :=
    (integrable_const _).add hj
  rw [integral_add hk hX.norm.integrable_sq,
    integral_add (integrable_const _) hj, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_inner hi, hzero, inner_zero_right, mul_zero, add_zero]

private theorem spherical_centered_moments (P : Measure Ω) (X : Ω → E)
    (hX : Measurable X) (c : E) (a : ℝ)
    (hlaw : P.map X = (stdGaussian E).map (fun z ↦ c + a • z)) :
    MemLp (fun z ↦ X z - c) 2 P ∧ (∫ z, X z - c ∂P) = 0 ∧
      (∫ z, ‖X z - c‖ ^ 2 ∂P) = a ^ 2 * (d : ℝ) := by
  have hm : Measurable (fun z : E ↦ c + a • z) := by fun_prop
  have hcenter : P.map (fun z ↦ X z - c) = (stdGaussian E).map (fun z ↦ a • z) := by
    change P.map ((fun y ↦ y - c) ∘ X) = _
    rw [← Measure.map_map (by fun_prop) hX, hlaw, Measure.map_map (by fun_prop) hm]
    simp [Function.comp_def]
  have hc : Measurable (fun z ↦ X z - c) := hX.sub_const _
  refine ⟨?_, ?_, ?_⟩
  · have hh : MemLp id 2 (P.map (fun z ↦ X z - c)) := by
      rw [hcenter, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
      exact IsGaussian.memLp_two_id.const_smul a
    exact hh.comp_of_map hc.aemeasurable
  · change (∫ z, id (X z - c) ∂P) = 0
    rw [← integral_map (f := id) hc.aemeasurable measurable_id.aestronglyMeasurable,
      hcenter, integral_map (by fun_prop) measurable_id.aestronglyMeasurable]
    simp only [id_eq]
    rw [integral_smul, integral_id_stdGaussian, smul_zero]
  · rw [← integral_map (f := fun z : E ↦ ‖z‖ ^ 2) hc.aemeasurable (by fun_prop),
      hcenter, integral_map (by fun_prop) (by fun_prop)]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul,
      LSI.integral_norm_sq_stdGaussian, finrank_euclideanSpace_fin]

private theorem spherical_reverse_triangle {P : Measure Ω} {X Y : Ω → E} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hx : (∫ z, ‖X z‖ ^ 2 ∂P) = a ^ 2 * (d : ℝ))
    (hy : (∫ z, ‖Y z‖ ^ 2 ∂P) = b ^ 2 * (d : ℝ)) :
    (a - b) ^ 2 * (d : ℝ) ≤ ∫ z, ‖(X - Y) z‖ ^ 2 ∂P := by
  let R := Real.sqrt (∫ z, ‖(X - Y) z‖ ^ 2 ∂P)
  let D := Real.sqrt (d : ℝ)
  have h₁ : eLpNorm X 2 P ≤ eLpNorm (X - Y) 2 P + eLpNorm Y 2 P := by
    simpa only [sub_add_cancel] using eLpNorm_add_le (f := X - Y) (g := Y) (μ := P)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have h₂ : eLpNorm Y 2 P ≤ eLpNorm (X - Y) 2 P + eLpNorm X 2 P := by
    rw [eLpNorm_sub_comm]
    simpa only [sub_add_cancel] using eLpNorm_add_le (f := Y - X) (g := X) (μ := P)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [spherical_rms hX, spherical_rms hY, spherical_rms (hX.sub hY), hx, hy,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq ha,
    Real.sqrt_sq hb, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h₁ h₂
  have h : |(a - b) * D| ≤ R := abs_le.mpr ⟨by
    unfold D R; linarith only [h₂], by unfold D R; linarith only [h₁]⟩
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  unfold D R at he
  rwa [sq_abs, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at he

set_option maxHeartbeats 650000 in
-- Both coupling costs expand L² norms, integrals and Gaussian pushforwards.
/-- The quadratic transport distance between arbitrary translated spherical
Gaussians, allowing a zero standard deviation on either side. -/
theorem spherical_gaussian_wasserstein2 (u v : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    wasserstein2 ((stdGaussian E).map (fun z ↦ u + a • z))
      ((stdGaussian E).map (fun z ↦ v + b • z)) =
      ENNReal.ofReal (Real.sqrt (‖u - v‖ ^ 2 + (a - b) ^ 2 * (d : ℝ))) := by
  have hm : Measurable (fun z : E ↦ u + a • z) := by fun_prop
  have hn : Measurable (fun z : E ↦ v + b • z) := by fun_prop
  apply le_antisymm
  · apply (wasserstein2_le_random_cost _ _ _ hm hn).trans_eq
    have hsub : (fun z : E ↦ u + a • z - (v + b • z)) =
        fun z ↦ (u - v) + (a - b) • z := by
      funext z
      rw [sub_smul]
      abel
    have hzero : (∫ z : E, (a - b) • z ∂stdGaussian E) = 0 := by
      rw [integral_smul, integral_id_stdGaussian, smul_zero]
    have hmem : MemLp (fun z : E ↦ (a - b) • z) 2 (stdGaussian E) :=
      (IsGaussian.memLp_two_id (μ := stdGaussian E)).const_smul (a - b)
    rw [hsub, spherical_rms_shift hmem hzero]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul,
      LSI.integral_norm_sq_stdGaussian, finrank_euclideanSpace_fin]
  · apply le_iInf
    intro γ
    let P := γ.joint
    let X (p : E × E) := p.1 - u
    let Y (p : E × E) := p.2 - v
    have : IsProbabilityMeasure P := by
      apply (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
      rw [show P.map Prod.fst = _ from γ.fst]
      exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    obtain ⟨hx, hmX, hvX⟩ := spherical_centered_moments P Prod.fst measurable_fst u a γ.fst
    obtain ⟨hy, hmY, hvY⟩ := spherical_centered_moments P Prod.snd measurable_snd v b γ.snd
    have hzero : ∫ p, (X - Y) p ∂P = 0 := by
      rw [integral_sub' (hx.integrable (by norm_num)) (hy.integrable (by norm_num)),
        hmX, hmY, sub_zero]
    have he : (fun p : E × E ↦ p.1 - p.2) = fun p ↦ (u - v) + (X - Y) p := by
      funext p
      simp only [Pi.sub_apply, X, Y]
      abel
    rw [couplingCost, he, spherical_rms_shift (hx.sub hy) hzero]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
      (add_le_add_right (spherical_reverse_triangle ha hb hx hy hvX hvY) _))

/-- Exact distance from any prescribed point to the target after n fixed
steps, throughout the stability interval of spherical Gaussian ULA. -/
theorem displaced_flat_exact (c x : E) {α h : ℝ} (ha : 0 < α) (hh : 0 < h)
    (hs : α * h < 2) (n : ℕ) :
    let b := Real.sqrt (d : ℝ) / Real.sqrt α
    let q := (1 - α * h) ^ n
    let t := (Real.sqrt (1 - α * h / 2))⁻¹
    wasserstein2 ((ulaLawStep (displacedFlatPotential α c) h)^[n] (Measure.dirac x))
      (gibbsMeasure (displacedFlatPotential α c)) =
      ENNReal.ofReal (Real.sqrt (q ^ 2 * ‖x - c‖ ^ 2 +
        b ^ 2 * (Real.sqrt (1 - q ^ 2) * t - 1) ^ 2)) := by
  intro b q t
  rw [displaced_flat_law c x ha hh hs n, displaced_flat_gibbs c ha,
    spherical_gaussian_wasserstein2 _ _ (by positivity) (by positivity),
    add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  congr 3
  unfold b q t
  rw [div_pow, Real.sq_sqrt (by positivity), ← sub_one_mul, mul_pow, inv_pow]
  ring

end ULA.Convex
