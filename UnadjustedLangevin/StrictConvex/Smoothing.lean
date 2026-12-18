import UnadjustedLangevin.Convex.PairLocal
import UnadjustedLangevin.Convex.PairIteration

set_option linter.style.header false

/-! # From contraction at one spatial scale to contraction of the mean

The final part of a block contracts long separations synchronously. Its mean
projection is thus a Lipschitz function plus a uniformly bounded remainder.
An initial segment of Gaussian steps regularises that remainder.
-/

noncomputable section
open MeasureTheory Set Filter ULA.Convex
open scoped NNReal ENNReal RealInnerProductSpace

namespace ULA.StrictConvex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Uniform curvature is required only for pairs at distance at least R. -/
def LongSecants (U : E → ℝ) (m R : ℝ) : Prop :=
  ∀ x y, R ≤ ‖x - y‖ → m * ‖x - y‖ ^ 2 ≤ ⟪gradient U x - gradient U y, x - y⟫

variable {U : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0} {m R h : ℝ}

private lemma long_step (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hs : LongSecants U m R)
    (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1) (x y ξ : E) (hxy : R ≤ ‖x - y‖) :
    h * m * ‖x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - ‖malaProposal U h x ξ - malaProposal U h y ξ‖ ^ 2 := by
  have he : malaProposal U h x ξ - malaProposal U h y ξ =
      x - y - h • (gradient U x - gradient U y) := by
    unfold malaProposal
    rw [smul_sub]
    abel
  have hc := convex_gradient_cocoercive U L hconv hU hLip x y
  have ha : 0 ≤ ⟪gradient U x - gradient U y, x - y⟫ := by
    have hx := ULA.convex_first_order hconv hU x y
    have hy := ULA.convex_first_order hconv hU y x
    rw [← inner_gradient_left, ← neg_sub x y, inner_neg_right] at hx
    rw [← inner_gradient_left] at hy
    rw [inner_sub_left]
    linarith
  rw [he, norm_sub_sq_real (x - y) _, real_inner_smul_right, ← real_inner_comm (x - y),
    norm_smul, Real.norm_of_nonneg hh.le, mul_pow]
  linarith only [mul_le_mul_of_nonneg_left (hs x y hxy) hh.le,
    mul_le_mul_of_nonneg_left hc (sq_nonneg h),
    mul_le_mul_of_nonneg_right hstep (mul_nonneg hh.le ha)]

/-- Either the paths come within R, or dissipation controls the final separation
throughout the block. -/
theorem LongSecants.path (hs : LongSecants U m R) (hm : 0 < m) (hR : 0 ≤ R)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (n : ℕ) (ht : 15 / m ≤ (n : ℝ) * h) (x y : E) (w : ℕ → E) :
    ‖synchronousPosition U h x w n - synchronousPosition U h y w n‖ ≤ ‖x - y‖ / 4 + R := by
  let D (i : ℕ) := ‖synchronousPosition U h x w i - synchronousPosition U h y w i‖
  change D n ≤ _
  rcases le_total (D n) R with hsmall | hfar
  · exact hsmall.trans (le_add_of_nonneg_left (by positivity))
  have hsum : ∑ _i ∈ Finset.range n, h * m * D n ^ 2 ≤
      ∑ i ∈ Finset.range n, (D i ^ 2 - D (i+1) ^ 2) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have ha : D n ≤ D i := ula_pair_antitone U L hconv hU hLip hh hstep x y w
      (Finset.mem_range.mp hi).le
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha 2)
      (mul_pos hh hm).le).trans (long_step hconv hU hLip hs hh hstep
        (synchronousPosition U h x w i) (synchronousPosition U h y w i) (w i) (hfar.trans ha))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub' (fun i ↦ D i ^ 2)] at hsum
  have hsq : 16 * D n ^ 2 ≤ D 0 ^ 2 := by
    linarith only [hsum, mul_le_mul_of_nonneg_right ((div_le_iff₀ hm).mp ht) (sq_nonneg (D n))]
  change D n ≤ D 0 / 4 + R
  have hp : 0 ≤ D 0 := norm_nonneg _
  nlinarith only [hsq, hp, hR]

/-- Infimal convolution removes an additive defect in a Lipschitz bound. -/
theorem split_observable (F : E → ℝ) (a b : ℝ) (ha : 0 ≤ a)
    (hf : ∀ x y, F x - F y ≤ a * ‖x - y‖ + b) :
    ∃ G : E → ℝ, LipschitzWith ⟨a, ha⟩ G ∧ ∀ x, ‖F x - G x‖ ≤ b := by
  let f (x y : E) := F y + a * ‖x - y‖
  let G (x : E) := ⨅ y, f x y
  have hlow (x y : E) : F x - b ≤ f x y := by unfold f; linarith only [hf x y]
  have hub (x y : E) : G x ≤ f x y :=
    ciInf_le (show BddBelow (range (f x)) from
      ⟨F x - b, by rintro _ ⟨z,rfl⟩; exact hlow x z⟩) y
  have hle (x y : E) : G x - G y ≤ a * ‖x - y‖ := by
    rw [sub_le_comm]
    apply le_ciInf
    intro z
    have ht := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub x y z) ha
    have hu := hub x z
    unfold f at hu ⊢
    linarith only [ht, hu]
  refine ⟨G, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [Real.dist_eq, dist_eq_norm]
    exact abs_sub_le_iff.mpr ⟨hle x y, by rw [norm_sub_rev]; exact hle y x⟩
  · have hu : G x ≤ F x := by simpa [f] using hub x x
    have hl : F x - b ≤ G x := le_ciInf (hlow x)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu)]
    linarith only [hl]

private lemma expectation_difference (hLip : LipschitzWith L (gradient U)) (h : ℝ)
    (n : ℕ) (f : E → ℝ) (hf : Measurable f)
    (hi : ∀ z, Integrable f ((ulaLawStep U h)^[n] (Measure.dirac z))) (x y : E) :
    (∫ z, f z ∂(ulaLawStep U h)^[n] (Measure.dirac x)) -
      (∫ z, f z ∂(ulaLawStep U h)^[n] (Measure.dirac y)) =
    ∫ w, f (synchronousPosition U h x w n) - f (synchronousPosition U h y w n)
      ∂synchronousGaussian := by
  let X := fun z w ↦ synchronousPosition U h z w n
  have hm (z : E) : Measurable (X z) :=
    (synchronousPosition_measurable U L hLip h n).comp (measurable_const.prodMk measurable_id)
  have hj (z : E) : Integrable (fun w ↦ f (X z w)) synchronousGaussian := by
    have hz := hi z
    rw [← synchronousPosition_map_dirac U L hLip] at hz
    exact hz.comp_measurable (hm z)
  rw [← synchronousPosition_map_dirac U L hLip, ← synchronousPosition_map_dirac U L hLip,
    integral_map (hm x).aemeasurable hf.aestronglyMeasurable,
    integral_map (hm y).aemeasurable hf.aestronglyMeasurable,
    ← integral_sub (hj x) (hj y)]

private lemma project (hLip : LipschitzWith L (gradient U))
    (h : ℝ) (n : ℕ) (f : E → ℝ) (hf : Measurable f)
    (μ : Measure E) [IsProbabilityMeasure μ] (hi : Integrable f ((ulaLawStep U h)^[n] μ)) :
    let F := fun z ↦ ∫ u, f u ∂(ulaLawStep U h)^[n] (Measure.dirac z)
    Measurable F ∧ Integrable F μ ∧ (∫ u, f u ∂(ulaLawStep U h)^[n] μ) = ∫ z, F z ∂μ := by
  intro F
  let X := fun p : E × (ℕ → E) ↦ synchronousPosition U h p.1 p.2 n
  have hm : Measurable X := synchronousPosition_measurable U L hLip h n
  have he : F = fun z ↦ ∫ w, (f ∘ X) (z,w) ∂synchronousGaussian := by
    funext z
    have hz : Measurable (fun w ↦ synchronousPosition U h z w n) :=
      hm.comp (measurable_const.prodMk measurable_id)
    unfold F
    rw [← synchronousPosition_map_dirac U L hLip, integral_map hz.aemeasurable
      hf.aestronglyMeasurable]
    rfl
  rw [he, ← synchronousPosition_map U L hLip]
  rw [← synchronousPosition_map U L hLip] at hi
  have hj : Integrable (f ∘ X) (μ.prod synchronousGaussian) :=
    (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mp hi
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  refine ⟨?_, hj.integral_prod_left, integral_prod _ hj⟩
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact (hf.comp hm).stronglyMeasurable

set_option maxHeartbeats 400000 in
-- Combining the two endpoint integrals requires elaborating both pushforward measures.
private lemma smooth_defect (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (k : ℕ) (hk : 0 < k) (ht : 64 * R ^ 2 ≤ (k : ℝ) * h)
    (F : E → ℝ) (hf : Measurable F)
    (hi : ∀ z, Integrable F ((ulaLawStep U h)^[k] (Measure.dirac z))) (x y : E)
    (hxy : ‖x - y‖ ^ 2 ≤ (k : ℝ) * h)
    (hb : ∀ u v, F u - F v ≤ ‖x - y‖ / 4 * ‖u - v‖ + ‖x - y‖ * R) :
    (∫ z, F z ∂(ulaLawStep U h)^[k] (Measure.dirac x)) -
      (∫ z, F z ∂(ulaLawStep U h)^[k] (Measure.dirac y)) ≤ ‖x - y‖ ^ 2 / 2 := by
  let μ := fun z ↦ (ulaLawStep U h)^[k] (Measure.dirac z)
  have hp (z : E) : IsProbabilityMeasure (μ z) :=
    ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac z) k
  obtain ⟨G, hG, hB⟩ := split_observable F _ _ (by positivity) hb
  let B := fun z ↦ F z - G z
  have hBm : Measurable B := hf.sub hG.continuous.measurable
  have hBi (z : E) : MemLp B 2 (μ z) :=
    MemLp.of_bound hBm.aestronglyMeasurable _ (ae_of_all _ hB)
  have hGi (z : E) : Integrable G (μ z) := by
    refine ((hi z).sub ((hBi z).integrable (by norm_num))).congr ?_
    exact ae_of_all _ fun u ↦ sub_sub_cancel _ _
  have hshift := convex_ula_shift_mean U L hU hconv hLip hh hstep k hk x y hxy B hBm
    (hBi x) (hBi y)
  have hsq : (∫ z, B z ^ 2 ∂μ y) ≤ (‖x - y‖ * R) ^ 2 := by
    calc
      _ ≤ ∫ _z, (‖x - y‖ * R) ^ 2 ∂μ y := integral_mono (hBi y).integrable_sq
        (integrable_const _) (fun z ↦ by
          simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hB z) 2)
      _ = _ := by simp
  have hres : (∫ z, B z ∂μ x) - (∫ z, B z ∂μ y) ≤ ‖x - y‖ ^ 2 / 4 := by
    have h₁ := hshift.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    have h₂ : 4 * ‖x - y‖ ^ 2 / ((k : ℝ) * h) * (‖x - y‖ * R) ^ 2 ≤ (‖x - y‖ ^ 2 / 4) ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ‖x - y‖ ^ 4)]
    exact (le_abs_self _).trans ((sq_le_sq.mp (h₁.trans h₂)).trans_eq
      (abs_of_nonneg (by positivity)))
  have hreg : (∫ z, G z ∂μ x) - (∫ z, G z ∂μ y) ≤ ‖x - y‖ ^ 2 / 4 := by
    rw [expectation_difference hLip h k G hG.continuous.measurable hGi x y]
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ‖x - y‖ / 4 * ‖x - y‖) ?_).trans ?_
    · refine ae_of_all _ fun w ↦ ?_
      have hw : ‖synchronousPosition U h x w k - synchronousPosition U h y w k‖ ≤ ‖x - y‖ :=
        by
          have hne := synchronousPosition_nonexpansive U L hconv hU hLip h hh.le
            (by linarith only [hstep]) w k
          simpa only [NNReal.coe_one, one_mul] using hne.norm_sub_le x y
      have hdist := hG.norm_sub_le (synchronousPosition U h x w k) (synchronousPosition U h y w k)
      exact hdist.trans (mul_le_mul_of_nonneg_left hw (show 0 ≤ ‖x - y‖ / 4 by positivity))
    · simp only [probReal_univ, mul_one]
      exact le_of_eq (by ring)
  change (∫ z, F z ∂μ x) - (∫ z, F z ∂μ y) ≤ _
  unfold B at hres
  rw [integral_sub (hi x) (hGi x), integral_sub (hi y) (hGi y)] at hres
  linarith only [hres, hreg]

/-- Synchronous mean projections contract by a half after a fixed elapsed time.
The first k steps regularise the remainder, the last n control long distances. -/
theorem LongSecants.projection (hs : LongSecants U m R) (hm : 0 < m) (hR : 0 ≤ R)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (n k : ℕ) (hn : 15 / m ≤ (n : ℝ) * h) (hk : 0 < k)
    (ht : 64 * R ^ 2 ≤ (k : ℝ) * h) (x y : E) :
    (∫ w, ⟪x - y, synchronousPosition U h x w (n + k) - synchronousPosition U h y w (n + k)⟫
      ∂synchronousGaussian) ≤ ‖x - y‖ ^ 2 / 2 := by
  let f (z : E) := ⟪x - y, z⟫
  let μ (i : ℕ) (z : E) := (ulaLawStep U h)^[i] (Measure.dirac z)
  let F (z : E) := ∫ u, f u ∂μ n z
  have hp (i : ℕ) (z : E) : IsProbabilityMeasure (μ i z) :=
    ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac z) i
  have hf : Measurable f := by unfold f; fun_prop
  have hi (i : ℕ) (z : E) : Integrable f (μ i z) := by
    have hj : MemLp (fun u ↦ u) 2 (μ i z) := by
      induction i with
      | zero =>
        apply MemLp.of_bound measurable_id.aestronglyMeasurable ‖z‖
        simp [μ]
      | succ i ih =>
        unfold μ
        rw [Function.iterate_succ_apply']
        exact ulaLawStep_memLp_two U L hLip h (μ i z) ih
    exact (hj.integrable (by norm_num)).const_inner (x - y)
  have hb (i : ℕ) (htime : 15 / m ≤ (i : ℝ) * h) (u v : E) :
      (∫ z, f z ∂μ i u) - (∫ z, f z ∂μ i v) ≤ ‖x - y‖ / 4 * ‖u - v‖ + ‖x - y‖ * R := by
    rw [expectation_difference hLip h i f hf (hi i) u v]
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const
      (C := ‖x - y‖ * (‖u - v‖ / 4 + R)) ?_).trans ?_
    · refine ae_of_all _ fun w ↦ ?_
      unfold f
      rw [← inner_sub_right, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (hs.path hm hR hconv hU hLip hh hstep i htime u v w) (norm_nonneg _))
    · simp only [probReal_univ, mul_one]
      exact le_of_eq (by ring)
  simp_rw [inner_sub_right]
  rw [← expectation_difference hLip h (n + k) f hf (hi _) x y]
  rcases le_total (‖x - y‖ ^ 2) ((k : ℝ) * h) with hnear | hfar
  · have hproj (z : E) : Measurable F ∧ Integrable F (μ k z) ∧
        (∫ u, f u ∂μ (n + k) z) = ∫ u, F u ∂μ k z := by
      have hi' := hi (n + k) z
      unfold μ at hi' ⊢
      rw [Function.iterate_add_apply] at hi' ⊢
      exact project hLip h n f hf _ hi'
    rw [(hproj x).2.2, (hproj y).2.2]
    exact smooth_defect hconv hU hLip hh hstep k hk ht F (hproj x).1
      (fun z ↦ (hproj z).2.1) x y hnear (hb n hn)
  · have htime : 15 / m ≤ ((n + k : ℕ) : ℝ) * h := by
      push_cast
      linarith only [hn, mul_nonneg (Nat.cast_nonneg k) hh.le]
    have hr : 4 * R ≤ ‖x - y‖ := by
      nlinarith only [ht, hfar, norm_nonneg (x - y), sq_nonneg R]
    exact (hb _ htime x y).trans (by
      linarith only [mul_le_mul_of_nonneg_left hr (norm_nonneg (x - y))])

end ULA.StrictConvex
