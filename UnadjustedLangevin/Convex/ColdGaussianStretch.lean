import UnadjustedLangevin.Convex.ColdGaussianPotential
import UnadjustedLangevin.Convex.IterationComplexity
import UnadjustedLangevin.MALAInvariance
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

set_option linter.style.header false

/-! # Explicit invariant law of ULA on the anisotropic cold-start Gaussian

Stretching the Gibbs sample along coordinate i by (1 − h λᵢ/2)^{-1/2}
gives an invariant law of the original Euler transition. Detailed balance
follows directly from symmetry of its joint density. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace ULA.Convex

local notation:max "I" k:max => Fin (k + 2)
local notation:max "E" k:max => EuclideanSpace ℝ (Fin (k + 2))

def coldPrecision (k : ℕ) (i : I k) : ℝ := if i = 0 then coldGaussianAlpha k else 1

def coldCenter (k : ℕ) : E k := WithLp.toLp 2 (fun i ↦ if i = 1 then 1 else 0)

theorem coldPrecision_bounds (k : ℕ) (i : I k) :
    coldGaussianAlpha k ≤ coldPrecision k i ∧ coldPrecision k i ≤ 1 := by
  unfold coldPrecision
  split <;> exact ⟨by first | exact le_rfl | exact coldGaussianAlpha_le_one _,
    by first | exact le_rfl | exact coldGaussianAlpha_le_one _⟩

theorem coldPrecision_pos (k : ℕ) (i : I k) : 0 < coldPrecision k i :=
  (coldGaussianAlpha_pos k).trans_le (coldPrecision_bounds k i).1

theorem coldGradient (k : ℕ) (x : E k) (i : I k) :
    gradient (coldGaussianPotential k) x i = coldPrecision k i * (x i - coldCenter k i) :=
  coldGaussianPotential_gradient k x i

private def coldStretchLin (k : ℕ) (h : ℝ) : E k →ₗ[ℝ] E k where
  toFun x := WithLp.toLp 2 (fun i ↦ x i / Real.sqrt (1 - h * coldPrecision k i / 2))
  map_add' x y := by
    ext i
    exact add_div _ _ _
  map_smul' a x := by
    ext i
    exact mul_div_assoc _ _ _

/-- Coordinatewise dilation about the target center. -/
def coldStretch (k : ℕ) (h : ℝ) (x : E k) : E k :=
  coldStretchLin k h (x - coldCenter k) + coldCenter k

theorem coldStretch_measurable (k : ℕ) (h : ℝ) : Measurable (coldStretch k h) :=
  ((coldStretchLin k h).continuous_of_finiteDimensional.measurable.comp
    (measurable_id.sub_const (coldCenter k))).add_const _

theorem coldStretch_shift (k : ℕ) (h : ℝ) (x : E k) (i : I k) :
    coldStretch k h x i - coldCenter k i =
      (x i - coldCenter k i) / Real.sqrt (1 - h * coldPrecision k i / 2) := by
  change _ + coldCenter k i - coldCenter k i = _
  rw [add_sub_cancel_right]
  rfl

theorem coldPrecision_step (k : ℕ) {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (i : I k) :
    h * coldPrecision k i ≤ 1 :=
  (mul_le_of_le_one_right hh.le (coldPrecision_bounds k i).2).trans h₁

private theorem coldStretch_volume (k : ℕ) {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) :
    ∃ t : ℝ≥0∞, (volume : Measure (E k)).map (coldStretch k h) = t • volume := by
  let D := coldStretchLin k h
  have hsurj : Function.Surjective D := by
    intro x
    refine ⟨WithLp.toLp 2 (fun i ↦ x i * Real.sqrt (1 - h * coldPrecision k i / 2)), ?_⟩
    ext i
    have hr : 0 < 1 - h * coldPrecision k i / 2 := by
      linarith only [coldPrecision_step k hh h₁ i]
    exact mul_div_cancel_right₀ (x i) (Real.sqrt_pos.mpr hr).ne'
  obtain ⟨t, _, ht⟩ := D.exists_map_addHaar_eq_smul_addHaar volume volume hsurj
  refine ⟨t, ?_⟩
  have hm := D.continuous_of_finiteDimensional.measurable
  let b := coldCenter k
  have he : coldStretch k h = (· + b) ∘ D ∘ (· + -b) := by
    ext x
    simp only [Function.comp_apply, D, b, coldStretch, sub_eq_add_neg]
  have hmb (a : E k) : Measurable (fun x : E k ↦ x + a) := by fun_prop
  rw [he, ← Measure.map_map (hmb b) (hm.comp (hmb (-b))), ← Measure.map_map hm
    (hmb (-b)), map_add_right_eq_self volume (-b), ht, Measure.map_smul _ (hmb b).aemeasurable,
    map_add_right_eq_self]

private def coldTilt (k : ℕ) (h : ℝ) (x : E k) : ℝ :=
  ∑ i, coldPrecision k i / 2 * (1 - h * coldPrecision k i / 2) * (x i - coldCenter k i) ^ 2

private theorem coldTilt_measurable (k : ℕ) (h : ℝ) :
    Measurable (gibbsWeight (coldTilt k h)) := by
  unfold gibbsWeight coldTilt
  fun_prop

private theorem coldTilt_eq (k : ℕ) {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (x : E k) :
    coldTilt k h (coldStretch k h x) = coldGaussianPotential k x := by
  unfold coldTilt coldGaussianPotential
  apply Finset.sum_congr rfl
  intro i _
  have hr : 0 < 1 - h * coldPrecision k i / 2 := by
    linarith only [coldPrecision_step k hh h₁ i]
  rw [coldStretch_shift, div_pow, Real.sq_sqrt hr.le]
  change _ = coldPrecision k i / 2 * (x i - coldCenter k i) ^ 2
  rw [mul_assoc, mul_div_cancel₀ _ hr.ne']

private theorem coldStretch_density (k : ℕ) {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) :
    ∃ t : ℝ≥0∞, (gibbsMeasure (coldGaussianPotential k)).map (coldStretch k h) =
      t • volume.withDensity (gibbsWeight (coldTilt k h)) := by
  obtain ⟨t, ht⟩ := coldStretch_volume k hh h₁
  have he : gibbsWeight (coldGaussianPotential k) =
      gibbsWeight (coldTilt k h) ∘ coldStretch k h := by
    ext x
    simp only [Function.comp_apply, gibbsWeight, coldTilt_eq k hh h₁]
  refine ⟨(gibbsPartition (coldGaussianPotential k))⁻¹ * t, ?_⟩
  rw [gibbsMeasure, Measure.map_smul _ (coldStretch_measurable k h).aemeasurable, he,
    map_weighted_comp _ _ (coldStretch_measurable k h) _ (coldTilt_measurable k h), ht,
    withDensity_smul_measure, smul_smul]

private theorem cold_balance_exponent (k : ℕ) {h : ℝ} (hh : 0 < h) (x y : E k) :
    -coldTilt k h x + -‖y - (x - h • gradient (coldGaussianPotential k) x)‖ ^ 2 / (4 * h) =
    -coldTilt k h y + -‖x - (y - h • gradient (coldGaussianPotential k) y)‖ ^ 2 / (4 * h) := by
  unfold coldTilt
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [← Finset.sum_neg_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change -_ + -(y i - (x i - h * gradient (coldGaussianPotential k) x i)) ^ 2 / (4 * h) =
    -_ + -(x i - (y i - h * gradient (coldGaussianPotential k) y i)) ^ 2 / (4 * h)
  rw [coldGradient, coldGradient]
  field_simp
  ring

private theorem cold_balance (k : ℕ) {h : ℝ} (hh : 0 < h) (x y : E k) :
    gibbsWeight (coldTilt k h) x * gaussianProposalDensity h
      (x - h • gradient (coldGaussianPotential k) x) y =
    gibbsWeight (coldTilt k h) y * gaussianProposalDensity h
      (y - h • gradient (coldGaussianPotential k) y) x := by
  let C := gaussianProposalNormalizer (H := E k) h
  have hc : 0 < C := gaussianProposalNormalizer_pos h hh
  change ENNReal.ofReal (Real.exp _) * ENNReal.ofReal (C * Real.exp _) =
    ENNReal.ofReal (Real.exp _) * ENNReal.ofReal (C * Real.exp _)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  rw [mul_left_comm _ C, mul_left_comm _ C, ← Real.exp_add, ← Real.exp_add,
    cold_balance_exponent k hh x y]

/-- The law of the diagonally stretched Gaussian is invariant for the actual ULA step. -/
theorem coldStretch_invariant (k : ℕ) {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) :
    let U := coldGaussianPotential k
    let ν := (gibbsMeasure U).map (coldStretch k h)
    ulaLawStep U h ν = ν := by
  intro U ν
  let F (x : E k) := x - h • gradient U x
  let q (p : E k × E k) := gaussianProposalDensity h (F p.1) p.2
  let w (p : E k × E k) := gibbsWeight (coldTilt k h) p.1
  let T (p : E k × E k) := (p.1, malaProposal U h p.1 p.2)
  let M := (ν.prod (stdGaussian (E k))).map T
  have hg := (coldGaussianPotential_data k).2.1
  have hF : Measurable F := measurable_id.sub (hg.continuous.measurable.const_smul h)
  have hq : Measurable q := by unfold q gaussianProposalDensity; fun_prop
  have hw : Measurable w := (coldTilt_measurable k h).comp measurable_fst
  have hT : Measurable T := measurable_fst.prodMk (malaProposal_measurable U h 1 hg)
  have hswap : M.map Prod.swap = M := by
    have hp : M = (ν.prod volume).withDensity q :=
      gaussian_proposal_pair_density ν F hF h hh
    obtain ⟨t, ht⟩ := coldStretch_density k hh h₁
    change ν = _ at ht
    rw [hp, ht, Measure.prod_smul_left, prod_withDensity_left (coldTilt_measurable k h),
      withDensity_smul_measure]
    change (t • (((volume.prod volume).withDensity w).withDensity q)).map Prod.swap =
      t • (((volume.prod volume).withDensity w).withDensity q)
    rw [← withDensity_mul _ hw hq, Measure.map_smul _ measurable_swap.aemeasurable]
    have he : (w * q) ∘ Prod.swap = w * q := by
      funext p
      exact cold_balance k hh p.2 p.1
    have hs := map_weighted_comp (volume.prod volume) Prod.swap measurable_swap
      (w * q) (hw.mul hq)
    rw [he, Measure.prod_swap] at hs
    rw [hs]
  have hfst : M.map Prod.fst = ν := by
    unfold M
    rw [Measure.map_map measurable_fst hT]
    change (ν.prod (stdGaussian (E k))).map Prod.fst = ν
    simp
  have he := congrArg (Measure.map Prod.fst) hswap
  rw [Measure.map_map measurable_fst measurable_swap, hfst] at he
  change M.map Prod.snd = ν at he
  unfold M at he
  rw [Measure.map_map measurable_snd hT] at he
  exact he

end ULA.Convex
