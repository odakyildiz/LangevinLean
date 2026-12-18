import UnadjustedLangevin.Convex.ColdA1
import UnadjustedLangevin.Convex.RelativeBias
import UnadjustedLangevin.PotentialAssumptions
import UnadjustedLangevin.TransportMoments

set_option linter.style.header false

/-! # Project 11. Strong convexity and synchronous ULA contraction

The assumptions concern the potential alone. The normalization, the unique mode
and the ordering of the curvature constants follow from these assumptions.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set ULA.Convex
open scoped ENNReal NNReal

namespace ULA.StrongConvex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The strong convexity and gradient hypotheses on the potential. -/
structure A1 (U : E → ℝ) (m : ℝ) (L : ℝ≥0) : Prop where
  curvature : 0 < m
  pos : 0 < (L : ℝ)
  strong : StrongConvexOn univ m U
  diff : Differentiable ℝ U
  smooth : LipschitzWith L (gradient U)

variable {U : EuclideanSpace ℝ (Fin d) → ℝ} {m h : ℝ} {L : ℝ≥0}

/-- A positive finite partition and a unique mode are consequences of A1. -/
theorem A1.target (p : A1 U m L) :
    0 < gibbsPartition U ∧ gibbsPartition U ≠ ⊤ ∧ ∃! c, IsMinOn U univ c := by
  have hf := gibbsPartition_ne_top U m p.curvature p.diff p.strong
  have hs := p.strong.strictConvexOn p.curvature
  obtain ⟨c, hc⟩ := convex_gibbs_exists_minimizer U p.diff.continuous hs.convexOn hf
  have hc : IsMinOn U univ c := fun x _ ↦ hc x
  exact ⟨gibbsPartition_pos U p.diff, hf, c, hc,
    fun y hy ↦ hs.eq_of_isMinOn hy hc (mem_univ y) (mem_univ c)⟩

/-- Retaining only convexity and finiteness allows the same fixed-target
results to be used for this subclass. -/
theorem A1.convex_data (p : A1 U m L) : ULA.Convex.A1 U :=
  ⟨(p.strong.strictConvexOn p.curvature).convexOn, p.diff, ⟨L, p.pos, p.smooth⟩, p.target.2.1⟩

variable [NeZero d]

/-- On a shared innovation, a step of size at most 1/L loses at least the
fraction mh of the separation. -/
theorem A1.shared (p : A1 U m L) (hh : 0 < h) (hL : h * (L : ℝ) ≤ 1) (x y z : E) :
    ‖malaProposal U h x z - malaProposal U h y z‖ ≤ (1 - m * h) * ‖x - y‖ := by
  have hmL := strongConvex_le_lipschitz p.diff p.strong p.smooth
  have hp : 0 < m + (L : ℝ) := add_pos p.curvature p.pos
  have hs : h ≤ 2 / (m + (L : ℝ)) :=
    (le_div_iff₀ hp).mpr (by linarith only [hL, mul_le_mul_of_nonneg_left hmL hh.le])
  simp only [malaProposal, add_sub_add_right_eq_sub]
  exact strong_smooth_gradient_step_contract U m h L p.diff p.strong p.smooth hmL hp hh.le hs x y

/-- The sharp one-step contraction extends from deterministic pairs to
arbitrary initial laws by coupling both proposals with the same noise. -/
theorem A1.contract (p : A1 U m L) (hh : 0 < h) (hL : h * (L : ℝ) ≤ 1)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wasserstein2 (ulaLawStep U h μ) (ulaLawStep U h ν) ≤
      ENNReal.ofReal (1 - m * h) * wasserstein2 μ ν := by
  let Q := stdGaussian E
  let f : E × E → E := fun z ↦ malaProposal U h z.1 z.2
  have hf : Measurable f := malaProposal_measurable U h L p.smooth
  let : Nonempty (Coupling μ ν) := ⟨⟨μ.prod ν, by simp, by simp⟩⟩
  change _ ≤ _ * ⨅ γ : Coupling μ ν, couplingCost γ.joint
  rw [ENNReal.mul_iInf (fun ht ↦ (ENNReal.ofReal_ne_top ht).elim)]
  apply le_iInf
  intro c
  have := c.isProbabilityMeasure
  let F : (E × E) × E → E × E := fun z ↦ (f (z.1.1, z.2), f (z.1.2, z.2))
  have hF : Measurable F := (hf.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
    (hf.comp (measurable_fst.snd.prodMk measurable_snd))
  let c' : Coupling (ulaLawStep U h μ) (ulaLawStep U h ν) := {
    joint := (initialExtension c Q).map F
    fst := by
      rw [Measure.map_map measurable_fst hF]
      exact initialExtension_map c Q f hf
    snd := by
      rw [Measure.map_map measurable_snd hF]
      have hMeas : Measurable (fun z : (E × E) × E ↦ (z.1.2, z.2)) :=
        measurable_fst.snd.prodMk measurable_snd
      change (initialExtension c Q).map (f ∘ fun z ↦ (z.1.2, z.2)) = _
      rw [← Measure.map_map hf hMeas]
      unfold initialExtension ulaLawStep
      change ((c.joint.prod Q).map (Prod.map Prod.snd id)).map f = _
      rw [← Measure.map_prod_map _ _ measurable_snd measurable_id, c.snd, Measure.map_id] }
  apply (wasserstein2_le_couplingCost c').trans
  change couplingCost ((initialExtension c Q).map F) ≤ _ * couplingCost c.joint
  rw [couplingCost, eLpNorm_map_measure (by fun_prop) hF.aemeasurable,
    ← initialExtension_cost c Q]
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (by fun_prop)
  exact ae_of_all _ fun z ↦ p.shared hh hL z.1.1 z.1.2 z.2

/-- Geometric contraction implies exponential decay in the elapsed physical time. -/
theorem A1.iterate (p : A1 U m L) (hh : 0 < h) (hL : h * (L : ℝ) ≤ 1)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    wasserstein2 ((ulaLawStep U h)^[n] μ) ((ulaLawStep U h)^[n] ν) ≤
      ENNReal.ofReal (Real.exp (-(m * n * h))) * wasserstein2 μ ν := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ulaLawStep_iterate_isProbability U L p.smooth h μ n
    have := ulaLawStep_iterate_isProbability U L p.smooth h ν n
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hle : 1 - m * h ≤ Real.exp (-(m * h)) := by
      linarith only [Real.add_one_le_exp (-(m * h))]
    refine (p.contract hh hL _ _).trans ((mul_le_mul'
      (ENNReal.ofReal_le_ofReal hle) ih).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, Nat.cast_succ]
    ring_nf

end ULA.StrongConvex
