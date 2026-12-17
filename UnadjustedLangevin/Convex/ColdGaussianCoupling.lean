import UnadjustedLangevin.Convex.ColdGaussianStretch

set_option linter.style.header false

/-! # Explicit cold-start Gaussian bias and transient in W₂

The same Gibbs second moment controls the cost of stretching the sample and
the initial displacement of the stretched sample from the prescribed origin.
Synchronous innovations contract the latter at the flat coordinate rate. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace ULA.Convex

local notation:max "I" k:max => Fin (k + 2)
local notation:max "E" k:max => EuclideanSpace ℝ (Fin (k + 2))

private def coldEnergy (k : ℕ) (x : E k) : ℝ :=
  ∑ i, coldPrecision k i * (x i - coldCenter k i) ^ 2

private theorem coldEnergy_integral (k : ℕ) :
    (∫ x, coldEnergy k x ∂gibbsMeasure (coldGaussianPotential k)) = (k : ℝ) + 2 := by
  let U := coldGaussianPotential k
  obtain ⟨hU, hLip, hconv, hZ⟩ := coldGaussianPotential_data k
  have hcrit : gradient U (coldCenter k) = 0 := by
    ext i
    change gradient (coldGaussianPotential k) (coldCenter k) i = 0
    simp [coldGradient]
  have he (x : E k) : coldEnergy k x = ⟪gradient U x, x - coldCenter k⟫ := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    change _ = ⟪gradient (coldGaussianPotential k) x i, x i - coldCenter k i⟫
    rw [coldGradient, Real.inner_apply]
    ring
  simp_rw [he]
  rw [convex_gibbs_integral_radial_score U 1 hconv hU hLip hZ _ hcrit,
    finrank_euclideanSpace_fin]
  push_cast
  rfl

private theorem coldEnergy_integrable (k : ℕ) :
    Integrable (coldEnergy k) (gibbsMeasure (coldGaussianPotential k)) :=
  Integrable.of_integral_ne_zero (by rw [coldEnergy_integral]; positivity)

private theorem cold_stretch_scalar {h a : ℝ} (hh : 0 < h) (ha : 0 < a)
    (ha₁ : a ≤ 1) (hstep : h * a ≤ 1) (v : ℝ) :
    (v / Real.sqrt (1 - h * a / 2) - v) ^ 2 ≤ h ^ 2 * (a * v ^ 2) := by
  let u := h * a
  have hu : 0 ≤ u := mul_nonneg hh.le ha.le
  have hu₁ : u ≤ 1 := hstep
  have hp : 0 < 1 - u / 2 := by linarith
  have hq : 1 - u / 2 ≤ Real.sqrt (1 - u / 2) :=
    (Real.le_sqrt hp.le hp.le).mpr (by nlinarith)
  have hinv : (Real.sqrt (1 - u / 2))⁻¹ ≤ 1 + u := by
    rw [← one_div]
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hp)).mpr
    apply le_trans _ (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 1 + u))
    nlinarith
  have hle : 1 ≤ (Real.sqrt (1 - u / 2))⁻¹ := by
    rw [← one_div]
    exact (one_le_div (Real.sqrt_pos.mpr hp)).mpr (Real.sqrt_le_one.mpr (by linarith))
  have hs : ((Real.sqrt (1 - u / 2))⁻¹ - 1) ^ 2 ≤ h ^ 2 * a := by
    calc
      _ ≤ u ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      _ = h ^ 2 * a ^ 2 := mul_pow h a 2
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  calc
    _ = ((Real.sqrt (1 - u / 2))⁻¹ - 1) ^ 2 * v ^ 2 := by
      unfold u
      rw [← mul_pow, sub_mul, one_mul, inv_mul_eq_div]
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs (sq_nonneg v)

private theorem coldStretch_cost (k : ℕ) {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (x : E k) :
    ‖coldStretch k h x - x‖ ^ 2 ≤ h ^ 2 * coldEnergy k x := by
  unfold coldEnergy
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change (coldStretch k h x i - x i) ^ 2 ≤ _
  rw [← sub_sub_sub_cancel_right (coldStretch k h x i) (x i) (coldCenter k i),
    coldStretch_shift]
  exact cold_stretch_scalar hh (coldPrecision_pos k i) (coldPrecision_bounds k i).2
    (coldPrecision_step k hh h₁ i) _

private theorem coldStretch_origin (k : ℕ) {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (x : E k) :
    ‖coldStretch k h x‖ ^ 2 ≤ 2 + 4 / coldGaussianAlpha k * coldEnergy k x := by
  have hc : ‖coldCenter k‖ = 1 := by
    have he : coldCenter k = EuclideanSpace.single (1 : I k) (1 : ℝ) := by
      ext i
      simp [coldCenter, EuclideanSpace.single, PiLp.single_apply]
    rw [he]
    exact (PiLp.norm_single 2 (fun _ : I k ↦ ℝ) (1 : I k) (1 : ℝ)).trans norm_one
  have hα := coldGaussianAlpha_pos k
  have hdis : ‖coldStretch k h x - coldCenter k‖ ^ 2 ≤
      2 / coldGaussianAlpha k * coldEnergy k x := by
    unfold coldEnergy
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hr : 0 < 1 - h * coldPrecision k i / 2 := by
      linarith only [coldPrecision_step k hh h₁ i]
    change (coldStretch k h x i - coldCenter k i) ^ 2 ≤ _
    rw [coldStretch_shift, div_pow, Real.sq_sqrt hr.le]
    calc
      _ ≤ 2 * (x i - coldCenter k i) ^ 2 := by
        apply (div_le_iff₀ hr).mpr
        nlinarith only [mul_le_mul_of_nonneg_left (coldPrecision_step k hh h₁ i)
          (sq_nonneg (x i - coldCenter k i))]
      _ ≤ _ := by
        rw [← mul_assoc, div_mul_eq_mul_div]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact (le_div_iff₀ hα).mpr (by linarith only [(coldPrecision_bounds k i).1])
  have hdist := norm_sub_le (coldStretch k h x - coldCenter k) (-coldCenter k)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg, hc] at hdist
  rw [div_eq_mul_inv] at hdis ⊢
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hdist 2, hdis,
    sq_nonneg (‖coldStretch k h x - coldCenter k‖ - 1)]

private theorem coldCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k : ℕ} (X Y : Ω → E k) (hX : Measurable X) (hY : Measurable Y)
    (g : Ω → ℝ) (hg : Integrable g P) (hcost : ∀ z, ‖X z - Y z‖ ^ 2 ≤ g z)
    {R : ℝ} (hR : 0 ≤ R) (hbound : (∫ z, g z ∂P) ≤ R ^ 2) :
    wasserstein2 (P.map X) (P.map Y) ≤ ENNReal.ofReal R := by
  apply (wasserstein2_le_random_cost P X Y hX hY).trans
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
    (show AEStronglyMeasurable (fun ω ↦ X ω - Y ω) P from (hX.sub hY).aestronglyMeasurable)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hi : (∫⁻ z, ‖X z - Y z‖ₑ ^ (2 : ℕ) ∂P) ≤ ENNReal.ofReal (R ^ 2) := by
    apply le_trans _ (ENNReal.ofReal_le_ofReal hbound)
    rw [ofReal_integral_eq_lintegral_ofReal hg
      (ae_of_all _ fun z ↦ (sq_nonneg _).trans (hcost z))]
    apply lintegral_mono
    intro z
    simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using
      ENNReal.ofReal_le_ofReal (hcost z)
  apply (ENNReal.rpow_le_rpow hi (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hR]

/-- The bias is at most h√d even though the largest variance is 4^d. -/
theorem coldStretch_bias (k : ℕ) {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) :
    let π := gibbsMeasure (coldGaussianPotential k)
    wasserstein2 (π.map (coldStretch k h)) π ≤ ENNReal.ofReal (h * Real.sqrt ((k : ℝ) + 2)) := by
  intro π
  have hi := (coldEnergy_integrable k).const_mul (h ^ 2)
  have hb : (∫ x, h ^ 2 * coldEnergy k x ∂π) ≤ (h * Real.sqrt ((k : ℝ) + 2)) ^ 2 := by
    rw [integral_const_mul, coldEnergy_integral, mul_pow, Real.sq_sqrt (by positivity)]
  simpa using coldCost π (coldStretch k h) id (coldStretch_measurable k h) measurable_id _
    hi (coldStretch_cost k hh h₁) (by positivity) hb

private theorem cold_proposal_contraction (k : ℕ) {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1)
    (x y ξ : E k) :
    ‖malaProposal (coldGaussianPotential k) h x ξ - malaProposal (coldGaussianPotential k) h y ξ‖ ≤
      (1 - h * coldGaussianAlpha k) * ‖x - y‖ := by
  have hα := coldGaussianAlpha_le_one k
  have hr : 0 ≤ 1 - h * coldGaussianAlpha k := by nlinarith
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hp : 0 ≤ 1 - h * coldPrecision k i := sub_nonneg.mpr (coldPrecision_step k hh h₁ i)
  have hi : 1 - h * coldPrecision k i ≤ 1 - h * coldGaussianAlpha k :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left (coldPrecision_bounds k i).1 hh.le) _
  simp only [malaProposal, add_sub_add_right_eq_sub]
  change ((x i - h * gradient (coldGaussianPotential k) x i) -
    (y i - h * gradient (coldGaussianPotential k) y i)) ^ 2 ≤ _ * (x i - y i) ^ 2
  rw [coldGradient, coldGradient]
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hi 2) (sq_nonneg _))
  exact le_of_eq (by ring)

private theorem cold_contraction (k : ℕ) {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1)
    (x y : E k) (w : ℕ → E k) (n : ℕ) :
    let U := coldGaussianPotential k
    ‖synchronousPosition U h x w n - synchronousPosition U h y w n‖ ≤
      Real.exp (-(n : ℝ) * (h * coldGaussianAlpha k)) * ‖x - y‖ := by
  intro U
  induction n with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, one_mul]
    exact le_rfl
  | succ n ih =>
    apply (cold_proposal_contraction k hh h₁ (synchronousPosition U h x w n)
      (synchronousPosition U h y w n) (w n)).trans
    have hstep : 1 - h * coldGaussianAlpha k ≤ Real.exp (-(h * coldGaussianAlpha k)) := by
      linarith only [Real.add_one_le_exp (-(h * coldGaussianAlpha k))]
    apply (mul_le_mul hstep ih (norm_nonneg _) (Real.exp_nonneg _)).trans_eq
    rw [← mul_assoc, ← Real.exp_add, Nat.cast_succ]
    congr 2
    ring

private theorem prod_map_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (π : Measure X) [IsProbabilityMeasure π] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    {F : X → X} (hF : Measurable F) :
    (π.map F).prod ρ = (π.prod ρ).map (Prod.map F id) := by
  simpa only [Measure.map_id] using Measure.map_prod_map π ρ hF measurable_id

private theorem cold_pair_marginal (k : ℕ) (h : ℝ) (n : ℕ)
    (F : E k → E k) (hF : Measurable F) :
    let π := gibbsMeasure (coldGaussianPotential k)
    (π.prod synchronousGaussian).map
      (fun p ↦ synchronousPosition (coldGaussianPotential k) h (F p.1) p.2 n) =
      (ulaLawStep (coldGaussianPotential k) h)^[n] (π.map F) := by
  intro π
  obtain ⟨hU, hLip, _, hZ⟩ := coldGaussianPotential_data k
  let : IsProbabilityMeasure π :=
    isProbabilityMeasure_gibbs_of_finite_partition _ hU.continuous hZ
  let : IsProbabilityMeasure (π.map F) := (Measure.isProbabilityMeasure_map_iff
    hF.aemeasurable).mpr inferInstance
  have he := prod_map_fst π (synchronousGaussian (H := E k)) hF
  rw [← synchronousPosition_map _ 1 hLip h n (π.map F), he,
    Measure.map_map (synchronousPosition_measurable _ 1 hLip h n) (hF.prodMap measurable_id)]
  rfl

/-- Synchronous coupling with the stretched target gives a transient controlled
by the smallest precision. The initial state of ULA is the fixed origin. -/
theorem coldStretch_transient (k : ℕ) {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (n : ℕ) :
    let U := coldGaussianPotential k
    let ν := (gibbsMeasure U).map (coldStretch k h)
    wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac 0)) ν ≤ ENNReal.ofReal
      (Real.exp (-(n : ℝ) * (h * coldGaussianAlpha k)) * (4 * ((k : ℝ) + 2) /
        coldGaussianAlpha k)) := by
  intro U ν
  let π := gibbsMeasure U
  let P := π.prod (synchronousGaussian (H := E k))
  let a := coldGaussianAlpha k
  let t := Real.exp (-(n : ℝ) * (h * a))
  let r := ((k : ℝ) + 2) / a
  let X (p : E k × (ℕ → E k)) := synchronousPosition U h 0 p.2 n
  let Y (p : E k × (ℕ → E k)) := synchronousPosition U h (coldStretch k h p.1) p.2 n
  obtain ⟨hU, hLip, _, hZ⟩ := coldGaussianPotential_data k
  let : IsProbabilityMeasure π :=
    isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hX : Measurable X := (synchronousPosition_measurable U 1 hLip h n).comp
    (measurable_const.prodMk measurable_snd)
  have hY : Measurable Y := (synchronousPosition_measurable U 1 hLip h n).comp
    (((coldStretch_measurable k h).comp measurable_fst).prodMk measurable_snd)
  have hx : P.map X = (ulaLawStep U h)^[n] (Measure.dirac 0) := by
    have hz : π.map (fun _ ↦ (0 : E k)) = Measure.dirac 0 := by
      rw [Measure.map_const, measure_univ, one_smul]
    rw [← hz]
    exact cold_pair_marginal k h n _ measurable_const
  have hy : P.map Y = ν := (cold_pair_marginal k h n _ (coldStretch_measurable k h)).trans
    (Function.iterate_fixed (coldStretch_invariant k hh h₁) n)
  let g (x : E k) := t ^ 2 * (2 + 4 / a * coldEnergy k x)
  have ha : 0 < a := coldGaussianAlpha_pos k
  have ht : 0 < t := Real.exp_pos _
  have hi : Integrable g π := ((integrable_const (2 : ℝ)).add
    ((coldEnergy_integrable k).const_mul (4 / a))).const_mul _
  have hc (p : E k × (ℕ → E k)) : ‖X p - Y p‖ ^ 2 ≤ g p.1 := by
    have hl : ‖X p - Y p‖ ≤ t * ‖coldStretch k h p.1‖ := by
      simpa only [zero_sub, norm_neg] using
        cold_contraction k hh h₁ 0 (coldStretch k h p.1) p.2 n
    apply (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (coldStretch_origin k hh h₁ p.1) (sq_nonneg t)
  rw [← hx, ← hy]
  refine coldCost P X Y hX hY _ (hi.comp_fst _) hc (by positivity) ?_
  unfold P
  rw [integral_fun_fst g, probReal_univ, one_smul]
  unfold g
  rw [integral_const_mul, integral_add (integrable_const _) ((coldEnergy_integrable k).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, coldEnergy_integral]
  change t ^ 2 * (2 + 4 / a * ((k : ℝ) + 2)) ≤ (t * (4 * ((k : ℝ) + 2) / a)) ^ 2
  have hr : 1 ≤ r := (le_div_iff₀ ha).mpr (by
    linarith only [Nat.cast_nonneg (α := ℝ) k, show a ≤ 1 from coldGaussianAlpha_le_one k])
  rw [mul_pow, show 4 / a * ((k : ℝ) + 2) = 4 * r by unfold r; ring,
    show 4 * ((k : ℝ) + 2) / a = 4 * r by unfold r; ring]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [hr]) (sq_nonneg _)

end ULA.Convex
