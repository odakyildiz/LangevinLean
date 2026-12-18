import UnadjustedLangevin.StrictConvex.WitnessBlock

set_option linter.style.header false

/-! # Lower bounds carried by a projected chain

An affine contraction that transports the noise, drift and target takes
a persistent guarantee to the same guarantee on the projected coordinates.
For a separated potential the unused coordinate integrates out exactly.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set ULA.Convex
open scoped ENNReal NNReal

namespace ULA.StrictConvex

local notation:max "E" d:max => EuclideanSpace ℝ (Fin d)
variable {d p : ℕ}

/-- Pushing a coupling through a contraction reduces its cost. -/
theorem projection_wasserstein (T : E d → E p) (hT : LipschitzWith 1 T)
    (μ ν : Measure (E d)) :
    wasserstein2 (μ.map T) (ν.map T) ≤ wasserstein2 μ ν := by
  have ht := hT.continuous.measurable
  apply le_iInf
  intro c
  have hu := wasserstein2_le_random_cost c.joint (T ∘ Prod.fst) (T ∘ Prod.snd)
    (ht.comp measurable_fst) (ht.comp measurable_snd)
  rw [← Measure.map_map ht measurable_fst, ← Measure.map_map ht measurable_snd,
    c.fst, c.snd] at hu
  refine hu.trans (eLpNorm_mono (by fun_prop) ?_)
  intro z
  simpa [dist_eq_norm] using hT.dist_le_mul z.1 z.2

/-- The projected law evolves by its own Gaussian update. -/
theorem projection_iterate {U : E d → ℝ} {V : E p → ℝ}
    (hU : LipschitzWith 1 (gradient U)) (hV : LipschitzWith 1 (gradient V))
    (P : E d →L[ℝ] E p) (b : E p)
    (hnoise : (stdGaussian (E d)).map P = stdGaussian (E p))
    (hgrad : ∀ x, P (gradient U x) = gradient V (P x + b))
    (x : E d) (h : ℝ) (n : ℕ) :
    ((ulaLawStep U h)^[n] (Measure.dirac x)).map (fun y ↦ P y + b) =
      (ulaLawStep V h)^[n] (Measure.dirac (P x + b)) := by
  let T (y : E d) := P y + b
  have ht : Measurable T := by unfold T; fun_prop
  induction n with
  | zero => exact Measure.map_dirac x
  | succ n ih =>
    have hi := ulaLawStep_iterate_isProbability U 1 hU h (Measure.dirac x) n
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    generalize (ulaLawStep U h)^[n] (Measure.dirac x) = μ at hi ⊢
    unfold ulaLawStep
    rw [← hnoise, Measure.map_prod_map _ _ ht P.continuous.measurable,
      Measure.map_map ht (malaProposal_measurable U h 1 hU),
      Measure.map_map (malaProposal_measurable V h 1 hV) (ht.prodMap P.continuous.measurable)]
    congr 1
    funext z
    change P (malaProposal U h z.1 z.2) + b = malaProposal V h (P z.1 + b) (P z.2)
    simp only [malaProposal, map_add, map_sub, map_smul, hgrad]
    abel

/-- The least successful count for the full law dominates the count for
any affine projected chain satisfying the three transport identities. -/
theorem projection_count [NeZero d] {U : E d → ℝ} {V : E p → ℝ}
    (hc : ConvexOn ℝ univ U) (hd : Differentiable ℝ U)
    (hU : LipschitzWith 1 (gradient U)) (hz : gibbsPartition U ≠ ⊤)
    (hV : LipschitzWith 1 (gradient V)) (P : E d →L[ℝ] E p) (b : E p)
    (hP : ‖P‖ ≤ 1)
    (hnoise : (stdGaussian (E d)).map P = stdGaussian (E p))
    (hgrad : ∀ x, P (gradient U x) = gradient V (P x + b))
    (hgibbs : (gibbsMeasure U).map (fun y ↦ P y + b) = gibbsMeasure V)
    (x : E d) {ε : ℝ} (he : 0 < ε) :
    coldUlaOptimalCount V (P x + b) ε ≤ coldUlaOptimalCount U x ε := by
  obtain ⟨h, hh, ha⟩ := (coldUlaOptimalCount_isLeast d U 1 (by norm_num)
    hc hd hU hz x he).1
  have ht : LipschitzWith 1 (fun y ↦ P y + b) := by
    refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
    rw [dist_add_right, dist_eq_norm, dist_eq_norm, ← map_sub]
    simpa using P.le_of_opNorm_le hP (y - z)
  refine Nat.sInf_le (s := coldUlaCounts V (P x + b) ε) ⟨h, hh, fun n hn ↦ ?_⟩
  rw [← projection_iterate hU hV P b hnoise hgrad, ← hgibbs]
  exact (projection_wasserstein _ ht _ _).trans (ha n hn)

/-- Lebesgue measure splits as the product of the axis and the orthogonal block. -/
theorem projection_volume (k : ℕ) :
    MeasurePreserving (fun x : E(k + 2) ↦ (x 0, stiffProjection k x)) volume
      ((volume : Measure ℝ).prod (volume : Measure (E(k + 1)))) := by
  have hp := measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 2) ↦ (volume : Measure ℝ)) 0
  have hi : MeasurePreserving ((MeasurableEquiv.toLp 2 (Fin (k+2) → ℝ)).symm) :=
    MeasurePreserving.symm (e := MeasurableEquiv.toLp 2 _) (PiLp.volume_preserving_toLp _)
  have hr := ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin (k+1)))).comp (hp.comp hi)
  convert hr using 1
  funext x
  refine Prod.ext rfl ?_
  ext i
  change x i.succ = x ((0 : Fin (k+2)).succAbove i)
  simp


/-- Unnormalized product densities integrate to a scalar multiple of the
remaining factor. This also proves the partition identity. -/
theorem projection_weight {k : ℕ} (U : E(k + 2) → ℝ) (V : E(k + 1) → ℝ)
    (f : ℝ → ℝ) (hf : Continuous f) (hv : Continuous V)
    (hsplit : ∀ x, U x = f (x 0) + V (stiffProjection k x)) :
    (volume.withDensity (gibbsWeight U)).map (stiffProjection k) =
      gibbsPartition f • volume.withDensity (gibbsWeight V) := by
  let T (x : E(k + 2)) := (x 0, stiffProjection k x)
  have ht : MeasurePreserving T volume
      ((volume : Measure ℝ).prod (volume : Measure (E(k + 1)))) := projection_volume k
  have hm : Measurable (gibbsWeight f) := hf.measurable.neg.exp.ennreal_ofReal
  have hn : Measurable (gibbsWeight V) := hv.measurable.neg.exp.ennreal_ofReal
  have ha : Measurable (fun z : ℝ × E(k + 1) ↦ gibbsWeight f z.1) := hm.comp measurable_fst
  have hb : Measurable (fun z : ℝ × E(k + 1) ↦ gibbsWeight V z.2) := hn.comp measurable_snd
  have ht' : (volume.withDensity (gibbsWeight U)).map T =
      (volume.withDensity (gibbsWeight f)).prod (volume.withDensity (gibbsWeight V)) := by
    rw [prod_withDensity_right hn, prod_withDensity_left hm, ← withDensity_mul _ ha hb]
    ext1 s hs
    rw [Measure.map_apply ht.measurable hs, withDensity_apply _ (ht.measurable hs),
      withDensity_apply _ hs, ← ht.map_eq, setLIntegral_map hs (ha.mul hb) ht.measurable]
    apply setLIntegral_congr_fun (ht.measurable hs)
    intro x _
    simp only [Pi.mul_apply, T, gibbsWeight, hsplit, neg_add, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  change (volume.withDensity (gibbsWeight U)).map (Prod.snd ∘ T) = _
  rw [← Measure.map_map measurable_snd ht.measurable, ht', Measure.map_snd_prod,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rfl

theorem projection_partition {k : ℕ} (U : E(k + 2) → ℝ) (V : E(k + 1) → ℝ)
    (f : ℝ → ℝ) (hf : Continuous f) (hv : Continuous V)
    (hsplit : ∀ x, U x = f (x 0) + V (stiffProjection k x)) :
    gibbsPartition U = gibbsPartition f * gibbsPartition V := by
  have h := congrArg (fun μ : Measure (E(k + 1)) ↦ μ univ)
    (projection_weight U V f hf hv hsplit)
  simpa only [Measure.map_apply (stiffProjection k).continuous.measurable MeasurableSet.univ,
    preimage_univ, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, gibbsPartition] using h

theorem projection_gibbs {k : ℕ} (U : E(k + 2) → ℝ) (V : E(k + 1) → ℝ)
    (f : ℝ → ℝ) (hf : Differentiable ℝ f) (hz : gibbsPartition f ≠ ⊤) (hv : Continuous V)
    (hsplit : ∀ x, U x = f (x 0) + V (stiffProjection k x)) :
    (gibbsMeasure U).map (stiffProjection k) = gibbsMeasure V := by
  rw [gibbsMeasure, Measure.map_smul _ (stiffProjection k).continuous.measurable.aemeasurable,
    projection_weight U V f hf.continuous hv hsplit,
    projection_partition U V f hf.continuous hv hsplit,
    mul_comm, ENNReal.mul_inv (Or.inr hz) (Or.inr (gibbsPartition_pos f hf).ne'),
    smul_smul, mul_assoc, ENNReal.inv_mul_cancel (gibbsPartition_pos f hf).ne' hz, mul_one]
  rfl

end ULA.StrictConvex
