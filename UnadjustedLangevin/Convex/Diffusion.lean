import UnadjustedLangevin.CanonicalULA
import UnadjustedLangevin.Convex.Coercivity
import UnadjustedLangevin.Convex.DiffusionReversibility
import UnadjustedLangevin.Convex.UniformBound

set_option linter.style.header false

/-! # Construction of the stationary convex Langevin diffusion

The normalized convex Gibbs law supplies the moment used by the Metropolis
approximation. Convex nonexpansivity gives the coupling bound on that
approximation, and the Brownian product space supplies the independent noise.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

open ULA.Hilbert

variable {ι : Type*} [Fintype ι]

/-- The explicit Brownian sample and the two equal initial coordinates. -/
abbrev ConvexBrownianSpace (ι : Type*) :=
  (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × CanonicalBrownian.VectorSample ι

/-- The canonical vector Brownian coordinates on the convex comparison space. -/
def convexBrownianCoordinate (i : ι) (t : ℝ≥0) (ω : ConvexBrownianSpace ι) : ℝ :=
  CanonicalBrownian.coordinate i t ω.2

/-- The two coordinates of the diagonal Gibbs coupling share their initial point. -/
def convexDiagonalGibbs (U : EuclideanSpace ℝ ι → ℝ) :
    Coupling (gibbsMeasure U) (gibbsMeasure U) where
  joint := (gibbsMeasure U).map (fun x ↦ (x, x))
  fst := by rw [Measure.map_map measurable_fst (by fun_prop)]; exact Measure.map_id
  snd := by rw [Measure.map_map measurable_snd (by fun_prop)]; exact Measure.map_id

/-- The canonical Brownian space with independent Gibbs initialization. -/
def convexBrownianProbability (U : EuclideanSpace ℝ ι → ℝ) :=
  initialExtension (convexDiagonalGibbs U) (CanonicalBrownian.vectorProbability ι)

/-- Finite normalization makes the comparison source a probability measure. -/
theorem convexBrownianProbability_isProbability (U : EuclideanSpace ℝ ι → ℝ)
    (hU : Continuous U) (hZ : gibbsPartition U ≠ ⊤) :
    IsProbabilityMeasure (convexBrownianProbability U) := by
  let := isProbabilityMeasure_gibbs_of_finite_partition U hU hZ
  exact initialExtension_isProbabilityMeasure _ _

/-- The coordinate Brownian laws are preserved on the product source. -/
theorem convexBrownianCoordinate_isPreBrownian (U : EuclideanSpace ℝ ι → ℝ)
    [IsProbabilityMeasure (gibbsMeasure U)] (i : ι) :
    IsPreBrownianReal (convexBrownianCoordinate i) (convexBrownianProbability U) :=
  productPreBrownian _ (convexDiagonalGibbs U) _ CanonicalBrownian.coordinate_isPreBrownian i

/-- Convexity and normalization supply the inputs for the stationary MALA comparison. -/
theorem convex_mala_proposal_controls (U : EuclideanSpace ℝ ι → ℝ) (L : ℝ≥0)
    (hU : Differentiable ℝ U) (hConvex : ConvexOn ℝ univ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) :
    Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ malaAmplitude U p.1 p.2 ^ 3)
      (malaPairMeasure U) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 ≤ h → h ≤ δ → ∀ x y ξ,
        ‖malaProposal U h x ξ - malaProposal U h y ξ‖ ≤ ‖x-y‖ := by
  let := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hThird := convex_gibbs_memLp_id U hU.continuous hConvex hZ 3 (by norm_num)
  have hCube := (malaAmplitude_memLp_three_of_memLp_id U L hThird hLip).integrable_norm_pow
    (by norm_num : (3 : ℕ) ≠ 0)
  simp only [Real.norm_eq_abs, abs_of_nonneg (malaAmplitude_nonneg U _ _)] at hCube
  refine ⟨hCube, 1 / (1 + (L : ℝ)), by positivity, ?_⟩
  intro h hh hs x y ξ
  have hL : 0 ≤ (L : ℝ) := L.coe_nonneg
  have hstep : h * (1 + (L : ℝ)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hs
  apply convex_proposal_nonexpansive U L hConvex hU hLip hh _ x y ξ
  nlinarith

/-- The canonical integral solution is Gibbs-stationary, with a symmetric
initial/endpoint law at each time. -/
theorem convex_exists_stationary_langevin (U : EuclideanSpace ℝ ι → ℝ) (L : ℝ≥0)
    (hU : Differentiable ℝ U) (hConvex : ConvexOn ℝ univ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    {T : ℝ} (hT : 0 ≤ T) :
    letI := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
    let P := convexBrownianProbability U
    letI : IsProbabilityMeasure P := initialExtension_isProbabilityMeasure _ _
    ∃ (X : Lp (EuclideanSpace ℝ ι) 2 P)
      (B : ι → ℝ≥0 → ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ×
        CanonicalBrownian.VectorSample ι) → ℝ)
      (hB : ∀ i, IsPreBrownianReal (B i) P)
      (Y : ℝ → Lp (EuclideanSpace ℝ ι) 2 P),
      Continuous Y ∧
      (∀ t ∈ Icc 0 T, Y t - X =
        -(∫ s in 0..t, lpDrift P (gradient U) hLip (Y s)) +
          brownianLangevinNoise P B hB 0 t) ∧
      (∀ t ∈ Icc 0 T, P.map (Y t) = gibbsMeasure U) ∧
      (∀ t ∈ Icc 0 T, (P.map (fun ω ↦ (X ω, Y t ω))).map Prod.swap =
        P.map (fun ω ↦ (X ω, Y t ω))) ∧
      (∀ h : ℝ, 0 < h → iIndepFun (fun p : ℕ × ι ↦
        fun ω ↦ brownianEulerNoise P B hB h p.1 ω p.2) P) ∧
      (∀ h : ℝ, 0 < h → IndepFun X
        (fun ω k ↦ brownianEulerNoise P B hB h k ω) P) ∧
      B = convexBrownianCoordinate ∧
      ((X : ConvexBrownianSpace ι → EuclideanSpace ℝ ι) =ᵐ[P] fun ω ↦ ω.1.2) ∧
      Y 0 = X := by
  let := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  let c := convexDiagonalGibbs U
  let Q := CanonicalBrownian.vectorProbability ι
  let P := initialExtension c Q
  let _ : IsProbabilityMeasure P := initialExtension_isProbabilityMeasure c Q
  have hMoment := convex_gibbs_memLp_id U hU.continuous hConvex hZ 2 (by norm_num)
  let X := initialExtension_lpReference c Q hMoment
  let B := fun i t (ω : ConvexBrownianSpace ι) ↦ CanonicalBrownian.coordinate i t ω.2
  have hB : ∀ i, IsPreBrownianReal (B i) P :=
    productPreBrownian Q c _ CanonicalBrownian.coordinate_isPreBrownian
  obtain ⟨Y, hY, hZero, hYe, _⟩ :=
    exists_lp_langevin_integral_of_brownian P U L hLip X B hB 0 T le_rfl hT
  have hScalar (h : ℝ) (hh : 0 < h) :
      iIndepFun (fun p : ℕ × ι ↦ fun ω ↦ brownianEulerNoise P B hB h p.1 ω p.2) P := by
    have hs := productEulerNoise_independent Q c CanonicalBrownian.coordinate
      CanonicalBrownian.coordinate_isPreBrownian h hh
      (CanonicalBrownian.coordinate_grid_paths_independent ι h.toNNReal)
    simpa only [productNoise_eq_brownianEulerNoise] using hs
  have hIndep (h : ℝ) (_ : 0 < h) :
      IndepFun X (fun ω k ↦ brownianEulerNoise P B hB h k ω) P := by
    have hs := productEulerNoise_independentReference Q c hMoment
      CanonicalBrownian.coordinate CanonicalBrownian.coordinate_isPreBrownian h
    simpa only [productNoise_eq_brownianEulerNoise] using hs
  obtain ⟨hCube, δ, hδ, hNonexpansive⟩ :=
    convex_mala_proposal_controls U L hU hConvex hLip hZ
  have hX : P.map X = gibbsMeasure U := initialExtension_lpReference_law c Q hMoment
  have hXcoe : (X : ConvexBrownianSpace ι → EuclideanSpace ℝ ι) =ᵐ[P] fun ω ↦ ω.1.2 :=
    (initialExtension_memLp_reference c Q hMoment).coeFn_toLp
  change ∃ X B hB Y, _
  refine ⟨X, B, hB, Y, hY, hYe, ?_, ?_, hScalar, hIndep, rfl, hXcoe, hZero⟩
  · intro t ht
    exact lp_langevin_gibbs_stationary_of_nonexpansive P U L hU hLip hCube
      δ hδ hNonexpansive X hX B hB hScalar hIndep Y hY t ht.1
      (fun s hs ↦ hYe s ⟨hs.1, hs.2.trans ht.2⟩)
  · intro t ht
    rcases ht.1.eq_or_lt with heq | hpos
    · subst t
      rw [hZero]
      change (P.map (fun ω ↦ (X ω, X ω))).map Prod.swap = P.map (fun ω ↦ (X ω, X ω))
      have hXm : AEMeasurable X P := (Lp.aestronglyMeasurable X).aemeasurable
      rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hXm.prodMk hXm)]
      rfl
    · exact lp_langevin_gibbs_pair_swap_of_nonexpansive P U L hU hLip hCube
        δ hδ hNonexpansive X hX B hB hScalar hIndep Y hY t hpos
        (fun s hs ↦ hYe s ⟨hs.1, hs.2.trans ht.2⟩)

end ULA.Convex
