import UnadjustedLangevin.Convex.DiagonalLaw

set_option linter.style.header false

/-! # Optimal transport of Gaussian laws with common coordinate axes -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace ULA.Convex.Diagonal

variable {d : ℕ} {α : Fin d → ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma coord_standard (i : Fin d) :
    MemLp (fun z : E ↦ z i) 2 (stdGaussian E) ∧
    (∫ z : E, z i ∂stdGaussian E) = 0 ∧ (∫ z : E, z i ^ 2 ∂stdGaussian E) = 1 := by
  let e : E := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by
    simpa only [norm_one] using PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) i (1 : ℝ)
  have heq : ⇑(innerSL ℝ e) = (fun z : E ↦ z i) := by
    funext z
    simp [e, EuclideanSpace.inner_single_left]
  have hmem : MemLp id 2 (stdGaussian E) := IsGaussian.memLp_two_id
  have hv := variance_dual_stdGaussian (innerSL ℝ e)
  rw [variance_eq_integral (by fun_prop), integral_strongDual_stdGaussian,
    innerSL_apply_norm, he, heq] at hv
  exact ⟨memLp_piLp_iff.mp hmem i, heq ▸ integral_strongDual_stdGaussian (innerSL ℝ e),
    by simpa using hv⟩

private lemma coord_scaled (i : Fin d) (a : ℝ) :
    MemLp (fun z : E ↦ a * z i) 2 (stdGaussian E) ∧
    (∫ z : E, a * z i ∂stdGaussian E) = 0 ∧
    (∫ z : E, (a * z i) ^ 2 ∂stdGaussian E) = a ^ 2 := by
  obtain ⟨hl, hm, hv⟩ := coord_standard i
  exact ⟨hl.const_mul a, by rw [integral_const_mul, hm, mul_zero],
    by simp only [mul_pow, integral_const_mul, hv, mul_one]⟩

private lemma coord_centered (i : Fin d) (u : E) (a : Fin d → ℝ) (X : Ω → E)
    (hX : Measurable X) (he : P.map X = law u a) :
    MemLp (fun z ↦ X z i - u i) 2 P ∧ (∫ z, X z i - u i ∂P) = 0 ∧
    (∫ z, (X z i - u i) ^ 2 ∂P) = a i ^ 2 := by
  let f (y : E) := y i - u i
  have hf : Measurable f := by unfold f; fun_prop
  have hm := measurable_affine u a
  have hc : ∀ z : E, f (affine u a z) = a i * z i := by
    intro z
    exact add_sub_cancel_left (u i) (a i * z i)
  obtain ⟨hl, h₀, h₂⟩ := coord_scaled i (a i)
  refine ⟨?_, ?_, ?_⟩
  · have hh : MemLp f 2 (P.map X) := by
      rw [he, law, memLp_map_measure_iff hf.aestronglyMeasurable hm.aemeasurable]
      simp only [Function.comp_def, hc]
      exact hl
    exact hh.comp_of_map hX.aemeasurable
  · change (∫ z, f (X z) ∂P) = _
    rw [← integral_map hX.aemeasurable hf.aestronglyMeasurable, he, law,
      integral_map hm.aemeasurable hf.aestronglyMeasurable]
    simpa only [hc] using h₀
  · rw [← integral_map (f := fun z : E ↦ f z ^ 2) hX.aemeasurable
      (hf.pow_const 2).aestronglyMeasurable, he, law,
      integral_map hm.aemeasurable (hf.pow_const 2).aestronglyMeasurable]
    simpa only [hc] using h₂

private lemma shift_sq [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    (h₀ : ∫ z, X z ∂P = 0) (u : ℝ) :
    (∫ z, (u + X z) ^ 2 ∂P) = u ^ 2 + ∫ z, X z ^ 2 ∂P := by
  have hj : Integrable (fun z ↦ 2 * u * X z) P :=
    (hX.integrable (by norm_num)).const_mul _
  have hk : Integrable (fun z ↦ u ^ 2 + 2 * u * X z) P := (integrable_const _).add hj
  simp_rw [add_sq]
  rw [integral_add hk hX.integrable_sq,
    integral_add (integrable_const _) hj, integral_const, probReal_univ, one_smul,
    integral_const_mul, h₀, mul_zero, add_zero]

private lemma rms {X : Ω → ℝ} (hX : MemLp X 2 P) :
    eLpNorm X 2 P = ENNReal.ofReal (Real.sqrt (∫ z, X z ^ 2 ∂P)) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div,
    Real.norm_eq_abs, sq_abs] using hX.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)

private lemma reverse_triangle {X Y : Ω → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hx : (∫ z, X z ^ 2 ∂P) = a ^ 2) (hy : (∫ z, Y z ^ 2 ∂P) = b ^ 2) :
    (a - b) ^ 2 ≤ ∫ z, (X z - Y z) ^ 2 ∂P := by
  have h₁ : eLpNorm X 2 P ≤ eLpNorm (X - Y) 2 P + eLpNorm Y 2 P := by
    simpa only [sub_add_cancel] using eLpNorm_add_le (f := X - Y) (g := Y) (μ := P)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have h₂ : eLpNorm Y 2 P ≤ eLpNorm (X - Y) 2 P + eLpNorm X 2 P := by
    rw [eLpNorm_sub_comm]
    simpa only [sub_add_cancel] using eLpNorm_add_le (f := Y - X) (g := X) (μ := P)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [rms hX, rms hY, rms (hX.sub hY), hx, hy, Real.sqrt_sq ha,
    Real.sqrt_sq hb, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h₁ h₂
  have h : |a - b| ≤ Real.sqrt (∫ z, (X - Y) z ^ 2 ∂P) :=
    abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [sq_abs, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at he

private theorem sum_cost {X : Ω → E}
    (hX : ∀ i, MemLp (fun z ↦ X z i) 2 P) :
    eLpNorm X 2 P = ENNReal.ofReal (Real.sqrt (∑ i, ∫ z, X z i ^ 2 ∂P)) := by
  have hx : MemLp X 2 P := memLp_piLp_iff.mpr hX
  have he : eLpNorm X 2 P = ENNReal.ofReal (Real.sqrt (∫ z, ‖X z‖ ^ 2 ∂P)) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div] using
      hx.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  simp_rw [he, EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ ↦ (hX i).integrable_sq)]

set_option maxHeartbeats 650000 in
-- The calculation unfolds two different couplings and sums their coordinate costs.
/-- Translation and scale errors add in squared distance in every coordinate.
The formula includes point masses and singular diagonal Gaussians. -/
theorem distance (u v : E) {a b : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    wasserstein2 (law u a) (law v b) =
      ENNReal.ofReal (Real.sqrt (∑ i, ((u i - v i) ^ 2 + (a i - b i) ^ 2))) := by
  apply le_antisymm
  · apply (wasserstein2_le_random_cost _ _ _ (measurable_affine u a)
      (measurable_affine v b)).trans_eq
    let X (z : E) := affine u a z - affine v b z
    have he (i : Fin d) (z : E) : X z i = u i - v i + (a i - b i) * z i := by
      change (u i + a i * z i) - (v i + b i * z i) = _
      ring
    have hX (i : Fin d) : MemLp (fun z ↦ X z i) 2 (stdGaussian E) := by
      simp_rw [he]
      exact (memLp_const (u i - v i)).add (coord_scaled i (a i - b i)).1
    change eLpNorm X 2 (stdGaussian E) = _
    rw [sum_cost hX]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨hl, h₀, h₂⟩ := coord_scaled i (a i - b i)
    simp_rw [he]
    rw [shift_sq hl h₀, h₂]
  · apply le_iInf
    intro γ
    let P := γ.joint
    let X (z : E × E) := z.1 - z.2
    have : IsProbabilityMeasure P := by
      apply (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
      rw [show P.map Prod.fst = _ from γ.fst]
      infer_instance
    have hcost (i : Fin d) : MemLp (fun z ↦ X z i) 2 P ∧
        (u i - v i) ^ 2 + (a i - b i) ^ 2 ≤ ∫ z, X z i ^ 2 ∂P := by
      let A (z : E × E) := z.1 i - u i
      let B (z : E × E) := z.2 i - v i
      obtain ⟨ha₁, ha₀, ha₂⟩ := coord_centered i u a Prod.fst measurable_fst γ.fst
      obtain ⟨hb₁, hb₀, hb₂⟩ := coord_centered i v b Prod.snd measurable_snd γ.snd
      have hm : MemLp (A - B) 2 P := ha₁.sub hb₁
      have hz : ∫ z, (A - B) z ∂P = 0 := by
        rw [integral_sub' (ha₁.integrable (by norm_num)) (hb₁.integrable (by norm_num)),
          ha₀, hb₀, sub_zero]
      have he (z : E × E) : X z i = u i - v i + (A - B) z := by
        change z.1 i - z.2 i = u i - v i + ((z.1 i - u i) - (z.2 i - v i))
        ring
      simp_rw [he]
      refine ⟨(memLp_const (u i - v i)).add hm, ?_⟩
      rw [shift_sq hm hz]
      exact add_le_add le_rfl (reverse_triangle (ha i) (hb i) ha₁ hb₁ ha₂ hb₂)
    change _ ≤ eLpNorm X 2 P
    rw [sum_cost fun i ↦ (hcost i).1]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun i _ ↦ (hcost i).2))

end ULA.Convex.Diagonal
