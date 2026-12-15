import UnadjustedLangevin.Convex.Diffusion
import WassersteinMixing.SemigroupMALA

set_option linter.style.header false

/-! # One-step symmetry defect of ordinary ULA at the Gibbs law

The antisymmetric part of a bounded Lipschitz test vanishes against the
symmetric part of the Gaussian proposal pair density. The remaining integral
is bounded by the expected rejected displacement. This comparison of
integrals does not change the ULA update. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem cold_accepted_swap (U : E → ℝ) (L : ℝ≥0) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h) :
    let J := acceptedFlow (malaProposalJoint U h (gibbsMeasure U))
      (fun p ↦ malaAcceptance U h p.1 p.2)
    J.map Prod.swap = J := by
  let base : Measure (E × E) :=
    ((gibbsPartition U)⁻¹ * ENNReal.ofReal (gaussianProposalNormalizer (H := E) h)) •
      (volume.prod volume)
  have hb : base.map Prod.swap = base := by
    dsimp [base]
    rw [Measure.map_smul _ measurable_swap.aemeasurable, Measure.prod_swap]
  have hw : Measurable (malaJointWeight U h) := by
    have hV := hU.continuous
    have hg := hLip.continuous
    unfold malaJointWeight
    fun_prop
  have ha : (fun p : E × E ↦ malaAcceptance U h p.1 p.2) =
      metropolisAcceptance (malaJointWeight U h) := by
    funext p
    unfold malaAcceptance metropolisAcceptance
    rw [malaJointWeight_ratio]
  dsimp only
  rw [ha, malaProposalJoint_gibbs_density U h L hh hU hLip]
  exact WassersteinMixing.MALAStationaryPair.acceptedFlow_swap_of_density
    base hb _ hw (fun _ ↦ Real.exp_pos _)

private theorem cold_accepted_zero (U : E → ℝ) (L : ℝ≥0) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h)
    (F : E × E → ℝ) (hF : Measurable F) (hs : ∀ p, F p.swap = -F p) :
    (∫ p, malaProposalAcceptance U h p * F (p.1, malaProposal U h p.1 p.2)
      ∂malaPairMeasure U) = 0 := by
  let a (p : E × E) := malaAcceptance U h p.1 p.2
  let J := acceptedFlow (malaProposalJoint U h (gibbsMeasure U)) a
  have hswap : J.map Prod.swap = J := cold_accepted_swap U L hU hLip hh
  have hzero : (∫ p, F p ∂J) = 0 := by
    have he : (∫ p, F p ∂J) = -(∫ p, F p ∂J) := calc
      _ = ∫ p, F p ∂J.map Prod.swap := by rw [hswap]
      _ = _ := by
        rw [integral_map measurable_swap.aemeasurable hF.aestronglyMeasurable]
        simp_rw [hs, integral_neg]
    linarith
  have ha : Measurable a := by
    have hV := hU.continuous
    have hg := hLip.continuous
    unfold a malaAcceptance malaLogRatio
    fun_prop
  have ha₀ (p : E × E) : 0 ≤ a p := malaAcceptance_nonneg U h _ _
  have hT := measurable_fst.prodMk (malaProposal_measurable U h L hLip)
  unfold J acceptedFlow at hzero
  rw [integral_withDensity_eq_integral_toReal_smul ha.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hzero
  simp only [ENNReal.toReal_ofReal (ha₀ _), smul_eq_mul] at hzero
  unfold malaProposalJoint at hzero
  have hm : Measurable (fun p ↦ a p * F p) := ha.mul hF
  rw [integral_map hT.aemeasurable hm.aestronglyMeasurable] at hzero
  exact hzero

private theorem cold_antisym_bound (B : ℝ≥0) (f g : E → ℝ)
    (hf : LipschitzWith B f) (hg : LipschitzWith B g)
    (hfb : ∀ x, ‖f x‖ ≤ (B : ℝ)) (hgb : ∀ x, ‖g x‖ ≤ (B : ℝ)) (x y : E) :
    ‖f x * g y - g x * f y‖ ≤ 2 * (B : ℝ) ^ 2 * ‖y - x‖ := by
  have hf' : ‖f y - f x‖ ≤ (B : ℝ) * ‖y - x‖ := by
    simpa only [dist_eq_norm] using hf.dist_le_mul y x
  have hg' : ‖g y - g x‖ ≤ (B : ℝ) * ‖y - x‖ := by
    simpa only [dist_eq_norm] using hg.dist_le_mul y x
  rw [show f x * g y - g x * f y = f x * (g y - g x) - g x * (f y - f x) by ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul]
  apply (add_le_add (mul_le_mul (hfb x) hg' (norm_nonneg _) B.coe_nonneg)
    (mul_le_mul (hgb x) hf' (norm_nonneg _) B.coe_nonneg)).trans_eq
  ring

private theorem cold_test_integral (U : E → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) [IsProbabilityMeasure (gibbsMeasure U)]
    (h : ℝ) (B : ℝ≥0) (f g : E → ℝ) (hf : LipschitzWith B f) (hg : LipschitzWith B g)
    (hfb : ∀ z, ‖f z‖ ≤ (B : ℝ)) (hgb : ∀ z, ‖g z‖ ≤ (B : ℝ)) :
    let T := fun p : E × E ↦ f p.1 * g (malaProposal U h p.1 p.2)
    Integrable T (malaPairMeasure U) ∧
      (∫ x, f x * (∫ ξ, g (malaProposal U h x ξ) ∂stdGaussian E) ∂gibbsMeasure U) =
      (∫ p, T p ∂malaPairMeasure U) := by
  intro T
  have hm : Measurable T := (hf.continuous.measurable.comp measurable_fst).mul
    (hg.continuous.measurable.comp (malaProposal_measurable U h L hLip))
  have hi : Integrable T (malaPairMeasure U) := by
    unfold malaPairMeasure
    refine Integrable.of_bound hm.aestronglyMeasurable ((B : ℝ) * B) (ae_of_all _ fun p ↦ ?_)
    unfold T
    rw [norm_mul]
    exact mul_le_mul (hfb _) (hgb _) (norm_nonneg _) B.coe_nonneg
  refine ⟨hi, ?_⟩
  unfold malaPairMeasure at hi ⊢
  rw [integral_prod T hi]
  simp only [T, integral_const_mul]

/-- The one-step symmetry defect at π is uniformly O(h^(3/2)) for bounded
Lipschitz observables. The transition on both sides is ordinary ULA. -/
theorem cold_ula_symmetry_explicit (U : E → ℝ) (L : ℝ≥0) (hconv : ConvexOn ℝ univ U)
    (hU : Differentiable ℝ U) (hLip : LipschitzWith L (gradient U))
    (hZ : gibbsPartition U ≠ ⊤) :
    let C := 2 * malaRejectionConstant U L + 1
    0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ B : ℝ≥0, ∀ f g : E → ℝ,
      LipschitzWith B f → LipschitzWith B g →
      (∀ z, ‖f z‖ ≤ (B : ℝ)) → (∀ z, ‖g z‖ ≤ (B : ℝ)) →
      |(∫ x, f x * (∫ ξ, g (malaProposal U h x ξ) ∂stdGaussian E) ∂gibbsMeasure U) -
        (∫ x, g x * (∫ ξ, f (malaProposal U h x ξ) ∂stdGaussian E) ∂gibbsMeasure U)| ≤
        C * h * Real.sqrt h * (B : ℝ) ^ 2 := by
  intro C
  let : IsProbabilityMeasure (gibbsMeasure U) :=
    isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hC := malaRejectionConstant_nonneg U L
  refine ⟨by unfold C; positivity, ?_⟩
  unfold C
  intro h hh h₁ B f g hf hg hfb hgb
  obtain ⟨hD, hbound⟩ := malaRejectionDisplacement_integrable_and_bound U h L hh h₁ hU hLip
    (convex_mala_proposal_controls U L hU hconv hLip hZ).1
  let F (p : E × E) := f p.1 * g p.2 - g p.1 * f p.2
  let G (p : E × E) := F (p.1, malaProposal U h p.1 p.2)
  let a := malaProposalAcceptance U h
  let P := malaPairMeasure U
  have hF : Measurable F := by
    have hfm := hf.continuous.measurable
    have hgm := hg.continuous.measurable
    unfold F
    fun_prop
  have hzero : (∫ p, a p * G p ∂P) = 0 :=
    cold_accepted_zero U L hU hLip hh F hF (by
      intro p
      simp only [F, Prod.fst_swap, Prod.snd_swap]
      ring)
  obtain ⟨hfg, hfg'⟩ := cold_test_integral U L hLip h B f g hf hg hfb hgb
  obtain ⟨hgf, hgf'⟩ := cold_test_integral U L hLip h B g f hg hf hgb hfb
  have hG : Integrable G P := hfg.sub hgf
  have ha (p) : ‖a p‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (show 0 ≤ a p from malaAcceptance_nonneg U h _ _)]
    exact malaAcceptance_le_one U h _ _
  have hA : Integrable (fun p ↦ a p * G p) P :=
    hG.bdd_mul (malaProposalAcceptance_measurable U h L hU hLip).aestronglyMeasurable
      (ae_of_all _ ha)
  rw [hfg', hgf', ← integral_sub hfg hgf]
  change |∫ p, G p ∂P| ≤ _
  rw [← sub_zero (∫ p, G p ∂P), ← hzero, ← integral_sub hG hA, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono (hG.sub hA).norm (hD.const_mul (2 * (B : ℝ) ^ 2)) ?_).trans
  · rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2 * (B : ℝ) ^ 2)).trans
    linarith only [show 0 ≤ h * Real.sqrt h * (B : ℝ) ^ 2 by positivity]
  · intro p
    have ha₁ : 0 ≤ 1 - a p := sub_nonneg.mpr (malaAcceptance_le_one U h _ _)
    change ‖G p - a p * G p‖ ≤ 2 * (B : ℝ) ^ 2 *
      (‖malaProposal U h p.1 p.2 - p.1‖ * (1 - a p))
    rw [← one_sub_mul, norm_mul, Real.norm_of_nonneg ha₁, ← mul_assoc, mul_comm (1 - a p)]
    exact mul_le_mul_of_nonneg_right
      (cold_antisym_bound B f g hf hg hfb hgb p.1 (malaProposal U h p.1 p.2)) ha₁

theorem cold_ula_symmetry (U : E → ℝ) (L : ℝ≥0) (hconv : ConvexOn ℝ univ U)
    (hU : Differentiable ℝ U) (hLip : LipschitzWith L (gradient U))
    (hZ : gibbsPartition U ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ B : ℝ≥0, ∀ f g : E → ℝ,
      LipschitzWith B f → LipschitzWith B g →
      (∀ z, ‖f z‖ ≤ (B : ℝ)) → (∀ z, ‖g z‖ ≤ (B : ℝ)) →
      |(∫ x, f x * (∫ ξ, g (malaProposal U h x ξ) ∂stdGaussian E) ∂gibbsMeasure U) -
        (∫ x, g x * (∫ ξ, f (malaProposal U h x ξ) ∂stdGaussian E) ∂gibbsMeasure U)| ≤
        C * h * Real.sqrt h * (B : ℝ) ^ 2 := by
  exact ⟨_, cold_ula_symmetry_explicit U L hconv hU hLip hZ⟩

end ULA.Convex
