import UnadjustedLangevin.StrictConvex.Projection
import UnadjustedLangevin.StrictConvex.Translation
import UnadjustedLangevin.StrictConvex.Witness
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

set_option linter.style.header false

/-! # Sharpness outside strong convexity from any prescribed start

Choose the flat direction perpendicular to the initial displacement. The
orthogonal Gaussian block then retains the full initial distance. The
choice of direction and potential precedes the choice of tolerance.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set ULA.Convex
open scoped ENNReal RealInnerProductSpace

namespace ULA.StrictConvex.Witness

local notation:max "E" k:max => EuclideanSpace ℝ (Fin (k+2))
local notation:max "B" k:max => EuclideanSpace ℝ (Fin (k+1))

variable {k : ℕ}

/-- The squared norm separates along the flat axis and its complement. -/
lemma split_axis (x : E k) : ‖x‖ ^ 2 = x 0 ^ 2 + ‖stiffProjection k x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  rfl

/-- Deleting the flat coordinate leaves an exact standard Gaussian target
and an exact ULA trajectory for that target. -/
theorem projected_lower (x : E k) {ε : ℝ} (he : 0 < ε)
    (hsmall : ε ≤ Real.sqrt ((k : ℝ) + 2) / 32) (hx : x 0 = 0) :
    let b := Real.sqrt ((k : ℝ) + 2)
    b / (96 * ε) * Real.log ((b + ‖x‖) / ε) ≤ (coldUlaOptimalCount (potential k) x ε : ℝ) := by
  intro b
  let V := displacedFlatPotential 1 (0 : B k)
  let f := fun t : ℝ ↦ t ^ 2 / 2 - Real.sqrt (1 + t ^ 2) + 1
  have hf : Differentiable ℝ f := by
    unfold f
    fun_prop (disch := intros; positivity)
  have hsplit (z : E k) : potential k z = f (z 0) + V (stiffProjection k z) := by
    rw [formula, split_axis]
    unfold V f displacedFlatPotential
    rw [sub_zero]
    ring
  obtain ⟨_, hv, hl, _, _, hg⟩ := displaced_flat_data (α := 1) ⟨zero_lt_one, le_rfl⟩ (0 : B k)
  have hz : gibbsPartition f ≠ ⊤ := by
    intro h
    apply partition k
    rw [projection_partition _ _ _ hf.continuous hv.continuous hsplit, h,
      ENNReal.top_mul (gibbsPartition_pos _ hv).ne']
  have hmap := projection_gibbs _ _ _ hf hz hv.continuous hsplit
  have hgrad (z : E k) :
      stiffProjection k (gradient (potential k) z) = gradient V (stiffProjection k z + 0) := by
    unfold V
    rw [projected_gradient, hg, one_smul, add_zero, sub_zero]
  have hp := projection_count (strict k).convexOn (differentiable k) (lipschitz k)
    (partition k) hl (stiffProjection k) 0 (stiffProjection_bound k) (projection_noise k)
    hgrad (by simpa only [add_zero] using hmap) x he
  rw [add_zero] at hp
  have hsize : b ≤ 2 * Real.sqrt ((k+1 : ℕ) : ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlower := translated_block_lower 0 (stiffProjection k x) he hsmall hsize
  have hnorm : ‖stiffProjection k x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [split_axis x, hx, zero_pow (by decide), zero_add]
  rw [sub_zero, hnorm] at hlower
  exact hlower.trans (Nat.cast_le.mpr hp)

/-- The translated flat potential with its flat axis in the direction e. -/
def rotated (c e z : E k) : ℝ :=
  ‖z - c‖ ^ 2 / 2 - Real.sqrt (1 + ⟪e, z - c⟫ ^ 2) + 1

/-- A reflection can place the whole displacement in the Gaussian block,
also when the displacement vanishes. -/
lemma align (u : E k) : ∃ A : E k ≃ₗᵢ[ℝ] E k, A u 0 = 0 := by
  let v : E k := EuclideanSpace.single (0 : Fin (k+1)).succ ‖u‖
  have hn : ‖u‖ = ‖v‖ := by simp [v, EuclideanSpace.single, PiLp.norm_single]
  exact ⟨_, (congrArg (fun y : E k ↦ y 0) (Submodule.reflection_sub hn)).trans
    (by simp [v])⟩

/-- Pull the first coordinate vector back through the orthogonal map. -/
def direction (A : E k ≃ₗᵢ[ℝ] E k) : E k := A.symm (EuclideanSpace.single 0 1)

lemma direction_coord (A : E k ≃ₗᵢ[ℝ] E k) (u : E k) :
    ⟪direction A, u⟫ = A u 0 := by
  rw [← A.inner_map_map, direction, A.apply_symm_apply, EuclideanSpace.inner_single_left]
  simp

lemma rotated_formula (A : E k ≃ₗᵢ[ℝ] E k) (c z : E k) :
    rotated c (direction A) z = potential k (A (z - c)) := by
  rw [rotated, direction_coord, formula, A.norm_map]

/-- Translation and the orthogonal change of variables preserve Lebesgue
measure, so the transformed Gibbs law has the original density. -/
lemma rotated_gibbs (A : E k ≃ₗᵢ[ℝ] E k) (c : E k) :
    gibbsPartition (rotated c (direction A)) = gibbsPartition (potential k) ∧
    (gibbsMeasure (rotated c (direction A))).map (fun x ↦ A (x - c)) =
      gibbsMeasure (potential k) := by
  let T := fun x ↦ A (x - c)
  have ht : MeasurePreserving T volume volume :=
    A.measurePreserving.comp (measurePreserving_sub_right volume c)
  have he : rotated c (direction A) = potential k ∘ T := funext (rotated_formula A c)
  have hw : Measurable (gibbsWeight (potential k)) :=
    (differentiable k).continuous.measurable.neg.exp.ennreal_ofReal
  rw [he]
  have hp : gibbsPartition (potential k ∘ T) = gibbsPartition (potential k) :=
    ht.lintegral_comp hw
  refine ⟨hp, ?_⟩
  rw [gibbsMeasure, gibbsMeasure, hp, Measure.map_smul _ ht.measurable.aemeasurable]
  congr 1
  ext s hs
  rw [Measure.map_apply ht.measurable hs, withDensity_apply _ (ht.measurable hs),
    withDensity_apply _ hs]
  exact ht.setLIntegral_comp_preimage hs hw

/-- The derivative of the affine coordinate map is its linear part.
Testing against arbitrary directions identifies the transformed gradient. -/
lemma rotated_derivative (A : E k ≃ₗᵢ[ℝ] E k) (c : E k) :
    Differentiable ℝ (rotated c (direction A)) ∧
    ∀ x, A (gradient (rotated c (direction A)) x) = gradient (potential k) (A (x - c)) := by
  let T := fun x ↦ A (x - c)
  have he : rotated c (direction A) = potential k ∘ T := funext (rotated_formula A c)
  rw [he]
  have hT (x : E k) : HasFDerivAt T A.toContinuousLinearEquiv.toContinuousLinearMap x := by
    exact A.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c)
  refine ⟨(differentiable k).comp (fun x ↦ (hT x).differentiableAt), fun x ↦ ?_⟩
  apply ext_inner_right ℝ
  intro y
  obtain ⟨z, rfl⟩ := A.surjective y
  rw [A.inner_map_map, inner_gradient_left, inner_gradient_left,
    ((differentiable k (T x)).hasFDerivAt.comp x (hT x)).fderiv]
  rfl

/-- Convex combinations commute with the translated orthogonal coordinates. -/
private lemma affine_combination (A : E k ≃ₗᵢ[ℝ] E k) (c x y : E k) (a b : ℝ)
    (h : a + b = 1) :
    A (a • x + b • y - c) = a • A (x - c) + b • A (y - c) := by
  rw [← map_smul, ← map_smul, ← map_add, smul_sub, smul_sub,
    sub_add_sub_comm, ← add_smul, h, one_smul]

/-- Strong convexity of the rotated potential would give the same positive
modulus for the original example after the inverse coordinate change. -/
lemma rotated_not_strong (A : E k ≃ₗᵢ[ℝ] E k) (c : E k) :
    ¬ ∃ m : ℝ, 0 < m ∧ StrongConvexOn univ m (rotated c (direction A)) := by
  rintro ⟨m, hm, hs⟩
  apply not_strong k
  refine ⟨m, hm, convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := hs.2 (mem_univ (A.symm x + c)) (mem_univ (A.symm y + c)) ha hb hab
  simp only [rotated_formula, affine_combination A c _ _ a b hab, add_sub_cancel_right,
    A.apply_symm_apply, add_sub_add_right_eq_sub, ← map_sub, A.symm.norm_map] at h
  exact h

/-- All constants and the lack of a global strong convexity modulus are
preserved by the translated orthogonal map. -/
theorem rotated_data (A : E k ≃ₗᵢ[ℝ] E k) (c : E k) :
    let U := rotated c (direction A)
    StrictConvexOn ℝ univ U ∧ Differentiable ℝ U ∧ LipschitzWith 1 (gradient U) ∧
    gibbsPartition U ≠ ⊤ ∧ IsMinOn U univ c ∧ MidpointGap U (1 / 8) 8 ∧
    (¬ ∃ m : ℝ, 0 < m ∧ StrongConvexOn univ m U) := by
  intro U
  obtain ⟨hd, hg⟩ := rotated_derivative A c
  have hstrict : StrictConvexOn ℝ univ U := by
    refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
    have hne' : A (x - c) ≠ A (y - c) := fun he ↦ hne (sub_left_injective (A.injective he))
    unfold U
    simp only [rotated_formula, affine_combination A c x y a b hab]
    exact (strict k).2 (mem_univ _) (mem_univ _) hne' ha hb hab
  have hl : LipschitzWith 1 (gradient U) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    unfold U
    rw [← A.isometry.dist_eq (gradient _ x) (gradient _ y), hg, hg]
    simpa only [A.isometry.dist_eq, dist_sub_right] using
      (lipschitz k).dist_le_mul (A (x - c)) (A (y - c))
  have hz : gibbsPartition U ≠ ⊤ := (rotated_gibbs A c).1.trans_ne (partition k)
  have hmin : IsMinOn U univ c := by
    intro x _
    change rotated c (direction A) c ≤ rotated c (direction A) x
    rw [rotated_formula, rotated_formula, sub_self, map_zero]
    exact min_zero k (mem_univ _)
  have hsec : LongSecants U (1 / 2) 4 := by
    intro x y hxy
    have hsub : A (x - c) - A (y - c) = A (x - y) := by
      rw [← map_sub, sub_sub_sub_cancel_right]
    have h := far (A (x - c)) (A (y - c)) (by rw [hsub, A.norm_map]; exact hxy)
    rw [hsub, A.norm_map, ← hg, ← hg, ← map_sub, A.inner_map_map] at h
    exact h
  refine ⟨hstrict, hd, hl, hz, hmin, ?_, rotated_not_strong A c⟩
  convert hsec.midpointGap hstrict.convexOn hd using 1 <;> norm_num

/-- A full orthogonal affine change of coordinates carries any successful
ULA count to the same count for the original product potential. -/
theorem rotated_count (A : E k ≃ₗᵢ[ℝ] E k) (c x₀ : E k) {ε : ℝ} (he : 0 < ε) :
    coldUlaOptimalCount (potential k) (A (x₀ - c)) ε ≤
      coldUlaOptimalCount (rotated c (direction A)) x₀ ε := by
  obtain ⟨hs, hd, hl, hz, _⟩ := rotated_data A c
  let P := A.toContinuousLinearEquiv.toContinuousLinearMap
  have hp : ‖P‖ ≤ 1 := by
    refine P.opNorm_le_bound zero_le_one fun z ↦ ?_
    change ‖A z‖ ≤ 1 * ‖z‖
    rw [A.norm_map, one_mul]
  have hT (z : E k) : P z + -P c = A (z - c) := by rw [← sub_eq_add_neg, ← map_sub]; rfl
  have ht := projection_count hs.convexOn hd hl hz (lipschitz k) P (-P c) hp
    (stdGaussian_map A) (fun z ↦ by rw [hT]; exact (rotated_derivative A c).2 z)
    (by simp_rw [hT]; exact (rotated_gibbs A c).2) x₀ he
  rwa [hT] at ht

/-- A fixed flat direction perpendicular to the starting displacement gives
the sharp order in d, the tolerance, and the initial distance. -/
theorem rotated_lower (k : ℕ) (c x₀ : E k) :
    ∃ e : E k, ‖e‖ = 1 ∧ ⟪e, x₀ - c⟫ = 0 ∧
      let U := rotated c e
      StrictConvexOn ℝ univ U ∧ Differentiable ℝ U ∧ LipschitzWith 1 (gradient U) ∧
      gibbsPartition U ≠ ⊤ ∧ IsMinOn U univ c ∧ MidpointGap U (1 / 8) 8 ∧
      (¬ ∃ m : ℝ, 0 < m ∧ StrongConvexOn univ m U) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ Real.sqrt ((k : ℝ) + 2) / 32 →
        let b := Real.sqrt ((k : ℝ) + 2)
        b / (96 * ε) * Real.log ((b + ‖x₀ - c‖) / ε) ≤ (coldUlaOptimalCount U x₀ ε : ℝ) := by
  obtain ⟨A, ha⟩ := align (x₀ - c)
  obtain ⟨hs, hd, hl, hz, hm, hg, hn⟩ := rotated_data A c
  refine ⟨direction A, ?_, (direction_coord A _).trans ha, hs, hd, hl, hz, hm, hg, hn, ?_⟩
  · simp [direction, EuclideanSpace.single, PiLp.norm_single]
  · intro ε he hsmall b
    have h := projected_lower (A (x₀ - c)) he hsmall ha
    rw [A.norm_map] at h
    exact h.trans (Nat.cast_le.mpr (rotated_count A c x₀ he))

end ULA.StrictConvex.Witness
