import UnadjustedLangevin.Convex.ColdMatching

set_option linter.style.header false

/-! # Invariance of fixed-step ULA under normalization

Adding log Z to U makes the partition one while preserving the Gibbs law,
the numerical chain and its optimal count at every prescribed starting point.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ULA.Convex

local notation:max "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Exact unit partition may always be achieved by an additive constant.
This operation preserves gradients, minimizers and the entire ULA problem. -/
theorem convex_gibbs_ula_cold_normalization (d : ℕ) [NeZero d] (U : E d → ℝ)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U) (hZ : gibbsPartition U ≠ ⊤) :
    ∃ V : E d → ℝ, gibbsPartition V = 1 ∧ ConvexOn ℝ univ V ∧
      Differentiable ℝ V ∧ gradient V = gradient U ∧ gibbsMeasure V = gibbsMeasure U ∧
      ulaLawStep V = ulaLawStep U ∧
      (∀ x ε, coldUlaOptimalCount V x ε = coldUlaOptimalCount U x ε) ∧
      ∀ c, IsMinOn V univ c ↔ IsMinOn U univ c := by
  let s := Real.log (gibbsPartition U).toReal
  let V := fun x ↦ U x + s
  have hz := (gibbsPartition_pos U hU).ne'
  have hpos := ENNReal.toReal_pos hz hZ
  have hm : Measurable (gibbsWeight U) :=
    (Real.continuous_exp.comp hU.continuous.neg).measurable.ennreal_ofReal
  have hw : gibbsWeight V = (gibbsPartition U)⁻¹ • gibbsWeight U := by
    funext x
    simp only [V, s, gibbsWeight, Pi.smul_apply, smul_eq_mul]
    rw [neg_add_rev, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _),
      Real.exp_neg, Real.exp_log hpos, ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_toReal hZ]
  have hV : gibbsPartition V = 1 := by
    rw [gibbsPartition, hw]
    simp only [Pi.smul_apply, smul_eq_mul, lintegral_const_mul _ hm]
    exact ENNReal.inv_mul_cancel hz hZ
  have hπ : gibbsMeasure V = gibbsMeasure U := by
    rw [gibbsMeasure, hV, inv_one, one_smul, hw, withDensity_smul _ hm, gibbsMeasure]
  have hg : gradient V = gradient U := by
    funext x
    simp only [gradient, V, fderiv_add_const]
  have hQ : ulaLawStep V = ulaLawStep U := by
    funext h μ
    simp only [ulaLawStep, malaProposal, hg]
  refine ⟨V, hV, hconv.add_const s, hU.add_const s, hg, hπ, hQ, ?_, ?_⟩
  · intro x ε
    simp only [coldUlaOptimalCount, coldUlaCounts, hQ, hπ]
  · intro c
    constructor
    · intro h x hx
      have hle : U c + s ≤ U x + s := h hx
      change U c ≤ U x
      simpa using hle
    · intro h x hx
      change U c + s ≤ U x + s
      exact add_le_add (show U c ≤ U x from h hx) le_rfl

end ULA.Convex
