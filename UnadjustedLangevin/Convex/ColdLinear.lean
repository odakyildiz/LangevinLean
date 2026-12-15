import UnadjustedLangevin.Convex.ColdLinearScalar
import UnadjustedLangevin.Convex.ColdMinimax

set_option linter.style.header false

/-! # A normalized target with a long linear tail

The first marginal is a translated hyperbolic secant density. Its slope
is at most 2/2ᵈ in absolute value. The other coordinates are independent
unit Gaussians, which restrict the admissible step size. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

namespace ColdLinear

private abbrev Idx (k : ℕ) := Fin (k + 2)
private abbrev E (k : ℕ) := EuclideanSpace ℝ (Idx k)

private def slope (k : ℕ) := 2 / (2 : ℝ) ^ (k + 2)
private def shift (k : ℕ) (i : Idx k) := if i = 0 then coldMinimaxScale ^ (k + 2) else 0
private def center (k : ℕ) : E k := WithLp.toLp 2 (shift k)
private def piece (k : ℕ) (i : Idx k) (x : ℝ) :=
  if i = 0 then linearPart (slope k) x else (1/2) * x ^ 2
private def drift (k : ℕ) (i : Idx k) (x : ℝ) :=
  if i = 0 then linearSlope (slope k) x else x

/-- One translated soft direction and a stiff Gaussian block of dimension k + 1. -/
def potential (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 2))) :=
  ∑ i, piece k i (x i - shift k i)

private lemma slope_pos (k : ℕ) : 0 < slope k := by unfold slope; positivity

private lemma slope_le (k : ℕ) : slope k ≤ 1 := by
  exact div_le_one_of_le₀ (le_self_pow₀ (by norm_num) (by omega : k + 2 ≠ 0)) (by positivity)

private lemma piece_deriv (k : ℕ) (i : Idx k) (x : ℝ) :
    HasDerivAt (piece k i) (drift k i x) x := by
  change HasDerivAt (fun y ↦ piece k i y) _ _
  by_cases hi : i = 0
  · simpa only [piece, drift, ite_eq_left hi] using linearPart_deriv (slope k) x
  · simp only [piece, drift, ite_eq_right hi]
    apply ((hasDerivAt_pow 2 x).const_mul (1/2 : ℝ)).congr_deriv
    norm_num
    ring

private lemma potential_deriv (k : ℕ) (x : E k) : HasFDerivAt (potential k)
    (∑ i : Idx k, drift k i (x i - shift k i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  apply HasFDerivAt.fun_sum
  intro i _
  let p := EuclideanSpace.proj (𝕜 := ℝ) i
  exact (piece_deriv k i _).comp_hasFDerivAt x (p.hasFDerivAt.sub_const (shift k i))

private lemma potential_diff (k : ℕ) : Differentiable ℝ (potential k) :=
  fun x ↦ (potential_deriv k x).differentiableAt

private lemma potential_gradient (k : ℕ) (x : E k) (i : Idx k) :
    gradient (potential k) x i = drift k i (x i - shift k i) := by
  have h := congrArg (fun f : E k →L[ℝ] ℝ ↦ f (EuclideanSpace.single i (1 : ℝ)))
    (potential_deriv k x).fderiv
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right] at h
  simp only [sum_apply, smul_apply, smul_eq_mul] at h
  change _ = ∑ j, drift k j (x j - shift k j) * ((EuclideanSpace.single i (1:ℝ)) j) at h
  simpa [EuclideanSpace.single, PiLp.single_apply] using h

private lemma potential_convex (k : ℕ) : ConvexOn ℝ univ (potential k) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [potential, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  change piece k i (a * x i + b * y i - shift k i) ≤ _
  have he : a * x i + b * y i - shift k i = a * (x i - shift k i) + b * (y i - shift k i) := by
    nlinarith only [congrArg (fun s : ℝ ↦ s * shift k i) hab]
  rw [he]
  by_cases hi : i = 0
  · simp only [piece, ite_eq_left hi]
    exact (linearPart_convex (slope k)).2 (mem_univ _) (mem_univ _) ha hb hab
  · simp only [piece, ite_eq_right hi]
    generalize x i - shift k i = u
    generalize y i - shift k i = v
    nlinarith only [congrArg (fun z : ℝ ↦ z * (a * u ^ 2 + b * v ^ 2)) hab,
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u-v))]

private lemma potential_lip (k : ℕ) : LipschitzWith 1 (gradient (potential k)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  change (gradient (potential k) x i - gradient (potential k) y i)^2 ≤ (x i - y i)^2
  rw [potential_gradient, potential_gradient]
  by_cases hi : i = 0
  · simp only [drift, ite_eq_left hi]
    have h := (linearSlope_lip (slope_pos k) (slope_le k)).dist_le_mul
      (x i - shift k i) (y i - shift k i)
    simpa only [sq_le_sq, Real.dist_eq, sub_sub_sub_cancel_right, NNReal.coe_one, one_mul] using h
  · simp only [drift, ite_eq_right hi, sub_sub_sub_cancel_right, le_refl]

private def factor (k : ℕ) (i : Idx k) (x : ℝ) := Real.exp (-piece k i (x - shift k i))

private lemma factorization (k : ℕ) (x : Idx k → ℝ) :
    Real.exp (-potential k (WithLp.toLp 2 x)) = ∏ i, factor k i (x i) := by
  unfold potential factor
  rw [← Real.exp_sum, ← Finset.sum_neg_distrib]

private lemma integral_zero (k : ℕ) :
    (∫ y, factor k 0 y) = ∫ y, Real.exp (-linearPart (slope k) y) := by
  simp only [factor, piece, ite_true]
  exact integral_sub_right_eq_self (fun y ↦ Real.exp (-linearPart (slope k) y)) (shift k 0)

private lemma factor_succ (k : ℕ) (i : Fin (k + 1)) (y : ℝ) :
    factor k i.succ y = Real.exp (-(1/2) * y ^ 2) := by
  simp [factor, piece, shift]

private lemma integral_succ (k : ℕ) (i : Fin (k + 1)) :
    (∫ y, factor k i.succ y) = Real.sqrt (2 * Real.pi) := by
  simp_rw [factor_succ]
  rw [integral_gaussian]
  congr 1
  ring

private lemma partition (k : ℕ) :
    gibbsPartition (potential k) ≠ ⊤ ∧
      (gibbsPartition (potential k)).toReal ≤ coldMinimaxScale ^ (k + 2) := by
  have hZ : (gibbsPartition (potential k)).toReal =
      (∫ y, Real.exp (-linearPart (slope k) y)) * Real.sqrt (2 * Real.pi) ^ (k + 1) := by
    have he : (gibbsPartition (potential k)).toReal = ∫ x, Real.exp (-potential k x) := by
      rw [integral_eq_lintegral_of_nonneg_ae (f := fun x : E k ↦ Real.exp (-potential k x))
        (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
        (Real.continuous_exp.comp (potential_diff k).continuous.neg).aestronglyMeasurable]
      rfl
    rw [he, ← (PiLp.volume_preserving_toLp (Idx k)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
    change (∫ x : Idx k → ℝ, Real.exp (-potential k (WithLp.toLp 2 x))) = _
    simp_rw [factorization, integral_fintype_prod_volume_eq_prod]
    rw [Fin.prod_univ_succ, integral_zero]
    simp [integral_succ]
  obtain ⟨hp, hu⟩ := linearPart_partition (slope_pos k)
  constructor
  · intro ht
    rw [ht, ENNReal.toReal_top] at hZ
    exact (show 0 < (∫ y, Real.exp (-linearPart (slope k) y)) *
      Real.sqrt (2 * Real.pi) ^ (k + 1) by positivity).ne hZ
  · rw [hZ, coldMinimaxScale, mul_pow, pow_succ (Real.sqrt _) (k + 1)]
    have hs : 2 ≤ Real.sqrt (2 * Real.pi) := by
      exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by linarith [Real.two_le_pi])
    calc
      _ ≤ (4 / slope k) * Real.sqrt (2 * Real.pi) ^ (k + 1) :=
        mul_le_mul_of_nonneg_right hu (by positivity)
      _ = (2 : ℝ) ^ (k + 2) * (Real.sqrt (2 * Real.pi) ^ (k + 1) * 2) := by
        unfold slope
        field_simp
        norm_num
      _ ≤ _ := by gcongr

private lemma admissible (k : ℕ) : coldMinimaxAdmissible (potential k) := by
  have hz : potential k (center k) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    change piece k i (shift k i - shift k i) = 0
    simp [piece, linearPart]
  refine ⟨potential_convex k, potential_diff k, potential_lip k, (partition k).1, center k,
    ?_, ?_, ?_⟩
  · intro y _
    change potential k (center k) ≤ potential k y
    rw [hz]
    unfold potential
    apply Finset.sum_nonneg
    intro i _
    unfold piece
    split_ifs
    · exact Real.log_nonneg (Real.one_le_cosh _)
    · positivity
  · rw [convexNormalizedPartition, hz, Real.exp_zero, one_mul]
    exact (partition k).2
  · have he : center k = EuclideanSpace.single (0 : Idx k) (coldMinimaxScale ^ (k + 2)) := by
      ext i
      simp [center, shift, EuclideanSpace.single, PiLp.single_apply]
    rw [zero_sub, norm_neg, he]
    have hp : 0 < coldMinimaxScale := by unfold coldMinimaxScale; positivity
    exact (PiLp.norm_single 2 (fun _ : Idx k ↦ ℝ) (0 : Idx k) _).le.trans
      (Real.norm_of_nonneg (pow_nonneg hp.le _)).le

private lemma coordinateIntegral (k : ℕ) (j : Idx k) (f : ℝ → ℝ) (hj : (∫ y, factor k j y) ≠ 0) :
    (∫ x : E k, f (x j) ∂gibbsMeasure (potential k)) =
      (∫ y, factor k j y * f y) / (∫ y, factor k j y) := by
  let U := potential k
  have hU := potential_diff k
  let := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous (partition k).1
  have hi := integral_product_density_coordinate (factor k) j 1 f hj
  simp only [one_mul] at hi
  have he : (∫ x : E k, Real.exp (-U x) * f (x j)) =
      (∫ x : E k, Real.exp (-U x)) * ((∫ y, factor k j y * f y) / (∫ y, factor k j y)) := by
    rw [← (PiLp.volume_preserving_toLp (Idx k)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding (fun x : E k ↦ Real.exp (-U x) * f (x j)),
      ← (PiLp.volume_preserving_toLp (Idx k)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding (fun x : E k ↦ Real.exp (-U x))]
    change (∫ x : Idx k → ℝ, Real.exp (-U (WithLp.toLp 2 x)) * f (x j)) =
      (∫ x : Idx k → ℝ, Real.exp (-U (WithLp.toLp 2 x))) * _
    dsimp only [U]
    simp_rw [factorization]
    exact hi
  have h1 := integral_gibbs_eq_weighted U hU (fun _ ↦ (1:ℝ))
  simp only [integral_const, probReal_univ, one_smul, mul_one] at h1
  change (∫ x : E k, f (x j) ∂gibbsMeasure U) = _
  rw [integral_gibbs_eq_weighted U hU, he, ← mul_assoc, ← h1, one_mul]

private lemma center_zero (k : ℕ) :
    (∫ x : E k, x 0 - shift k 0 ∂gibbsMeasure (potential k)) = 0 := by
  have hd : (∫ y, factor k 0 y) ≠ 0 := by
    rw [integral_zero]
    exact (linearPart_partition (slope_pos k)).1.ne'
  apply (coordinateIntegral k 0 (fun y ↦ y - shift k 0) hd).trans
  have hz : (∫ y, factor k 0 y * (y - shift k 0)) = 0 := by
    simp only [factor, piece, ite_true]
    exact (integral_sub_right_eq_self
      (fun y ↦ Real.exp (-linearPart (slope k) y) * y) (shift k 0)).trans (linearPart_center _)
  exact div_eq_zero_iff.mpr (Or.inl hz)

private lemma uncenter (k : ℕ) (π : Measure (E k)) [IsProbabilityMeasure π]
    (hi : Integrable (fun x ↦ x) π) (b : ℝ) (hz : (∫ x, x 0 - b ∂π) = 0) :
    (∫ x, x 0 ∂π) = b := by
  have hj : Integrable (fun x : E k ↦ x 0) π :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).integrable_comp hi
  have h := (integral_sub hj (integrable_const b)).symm.trans hz
  simpa only [integral_const, probReal_univ, one_smul, sub_eq_zero] using h

private lemma mean (k : ℕ) :
    (∫ x : E k, x 0 ∂gibbsMeasure (potential k)) = coldMinimaxScale ^ (k + 2) := by
  have hZ := (partition k).1
  have hU := (potential_diff k).continuous
  have := isProbabilityMeasure_gibbs_of_finite_partition _ hU hZ
  have hM := convex_gibbs_memLp_id _ hU (potential_convex k) hZ 2 (by norm_num)
  have h := uncenter k _ (hM.integrable (by norm_num)) (shift k 0) (center_zero k)
  simpa only [shift, ↓reduceIte] using h

private lemma stiff_moment (k : ℕ) (i : Fin (k + 1)) :
    (∫ x : E k, x i.succ ^ 2 ∂gibbsMeasure (potential k)) = 1 := by
  have hd : (∫ y, factor k i.succ y) ≠ 0 := by rw [integral_succ]; positivity
  rw [coordinateIntegral k i.succ (fun y ↦ y ^ 2) hd]
  have h : (∫ y, factor k i.succ y * y ^ 2) = ∫ y, factor k i.succ y := by
    simp_rw [factor_succ]
    exact integral_gaussian_density_sq
  rw [h, div_self hd]

end ColdLinear

/-- A member of the fixed scale class with maximum permitted displacement,
small drift along the first axis, and k + 1 unit-variance stiff axes. -/
theorem coldLinear_data (k : ℕ) :
    ∃ U : EuclideanSpace ℝ (Fin (k + 2)) → ℝ, coldMinimaxAdmissible U ∧
      (∀ x, -(2 / (2 : ℝ) ^ (k + 2)) ≤ gradient U x 0) ∧
      (coldMinimaxScale ^ (k + 2) ≤ ∫ x, x 0 ∂gibbsMeasure U) ∧
      (∀ x (i : Fin (k + 1)), gradient U x i.succ = x i.succ) ∧
      (∀ i : Fin (k + 1), (∫ x, (x i.succ) ^ 2 ∂gibbsMeasure U) ≤ 1) := by
  open ColdLinear in
  refine ⟨potential k, admissible k, ?_, (mean k).ge, ?_, fun i ↦ (stiff_moment k i).le⟩
  · intro x
    rw [ColdLinear.potential_gradient, ColdLinear.drift, ite_eq_left rfl]
    exact ColdLinear.linearSlope_lower (ColdLinear.slope_pos k) _
  · intro x i
    simp [ColdLinear.potential_gradient, ColdLinear.drift, ColdLinear.shift]

end ULA.Convex
