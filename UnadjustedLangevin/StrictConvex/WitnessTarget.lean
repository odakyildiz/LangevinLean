import UnadjustedLangevin.StrictConvex.Example
import UnadjustedLangevin.Convex.ColdGaussianSharpLower

set_option linter.style.header false

/-! # A flat coordinate adjoining a Gaussian block

The first coordinate has the one-dimensional flat-core potential. The remaining
coordinates are standard Gaussian. The constants for long secants are independent
of the dimension. The Gaussian block will give a sharp lower bound even after
all strongly convex potentials are excluded.
-/

noncomputable section

open MeasureTheory Set ULA.Convex
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.StrictConvex

namespace Witness

private abbrev Line := EuclideanSpace ℝ (Fin 1)
private def line (t : ℝ) : Line := WithLp.toLp 2 (fun _ ↦ t)

private lemma norm_line (t : ℝ) : ‖line t‖ = ‖t‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.real_norm_sq_eq, line, Real.norm_eq_abs]

private def soft (t : ℝ) := flatCore 1 (line t)
private def slope (t : ℝ) := gradient (flatCore 1) (line t) 0

private lemma soft_formula (t : ℝ) :
    soft t = t ^ 2 / 2 - Real.sqrt (1 + t ^ 2) + 1 := by
  simp only [soft, flatCore, harrisRadius, norm_line, Real.norm_eq_abs, sq_abs]

private lemma soft_deriv (t : ℝ) : HasDerivAt soft (slope t) t := by
  have hf : HasDerivAt line (line 1) t := by
    have h := (hasDerivAt_id' t).smul_const (line 1)
    rw [one_smul] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      ext i
      exact (mul_one s).symm)
  have hd := ((flatCore_hasGradientAt (line t)).differentiableAt.hasFDerivAt).comp_hasDerivAt t hf
  apply hd.congr_deriv
  rw [← inner_gradient_left, PiLp.inner_apply]
  simp [line, slope]

private lemma soft_strict : StrictConvexOn ℝ univ soft := by
  refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
  have h : line x ≠ line y := fun he ↦ hne (congrArg (fun z : Line ↦ z 0) he)
  exact (flatCore_strict 1).2 (mem_univ _) (mem_univ _) h ha hb hab

private lemma slope_sq (x y : ℝ) : (slope x - slope y) ^ 2 ≤ (x - y) ^ 2 := by
  have h := (flatCore_lipschitz 1).norm_sub_le (line x) (line y)
  rw [NNReal.coe_one, one_mul, show line x - line y = line (x - y) by rfl,
    norm_line] at h
  have hc := (PiLp.norm_apply_le _ (0 : Fin 1)).trans h
  simpa only [slope, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using
    pow_le_pow_left₀ (norm_nonneg _) hc 2

private lemma slope_error (t : ℝ) : (slope t - t) ^ 2 ≤ 1 := by
  have hr := zero_lt_one.trans_le (one_le_harrisRadius (line t))
  have h : ‖(harrisRadius (line t))⁻¹ • line t‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hr, mul_one]
    exact norm_le_harrisRadius _
  have he := (PiLp.norm_apply_le _ (0 : Fin 1)).trans h
  unfold slope
  rw [(flatCore_hasGradientAt _).gradient, PiLp.sub_apply, show line t 0 = t by rfl,
    sub_right_comm, sub_self, zero_sub, neg_sq, ← sq_abs, ← Real.norm_eq_abs]
  exact pow_le_one₀ (norm_nonneg _) he

local notation:max "Idx" k:max => Fin (k + 2)
local notation:max "E" k:max => EuclideanSpace ℝ (Fin (k + 2))

variable {k : ℕ}

private def piece (i : Idx k) (t : ℝ) : ℝ := if i = 0 then soft t else (1/2) * t ^ 2
private def drift (i : Idx k) (t : ℝ) : ℝ := if i = 0 then slope t else t

/-- A standard Gaussian block and a flat direction, both centered. -/
def potential (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 2))) : ℝ :=
  ∑ i, piece i (x i)

private lemma piece_deriv (i : Idx k) (t : ℝ) :
    HasDerivAt (piece i) (drift i t) t := by
  change HasDerivAt (fun s ↦ piece i s) _ _
  by_cases hi : i = 0
  · simpa only [piece, drift, ite_eq_left hi] using soft_deriv t
  simp only [piece, drift, ite_eq_right hi]
  apply ((hasDerivAt_pow 2 t).const_mul (1/2 : ℝ)).congr_deriv
  norm_num
  ring

private lemma potential_deriv (x : E k) : HasFDerivAt (potential k)
    (∑ i : Idx k, drift i (x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  apply HasFDerivAt.fun_sum
  intro i _
  exact (piece_deriv i _).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

theorem differentiable (k : ℕ) : Differentiable ℝ (potential k) :=
  fun x ↦ (potential_deriv x).differentiableAt

private lemma potential_gradient (x : E k) (i : Idx k) :
    gradient (potential k) x i = drift i (x i) := by
  have h := congrArg (fun f : E k →L[ℝ] ℝ ↦ f (EuclideanSpace.single i (1 : ℝ)))
    (potential_deriv x).fderiv
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right] at h
  simp only [sum_apply, smul_apply, smul_eq_mul] at h
  change _ = ∑ j, drift j (x j) * ((EuclideanSpace.single i (1:ℝ)) j) at h
  simpa [EuclideanSpace.single, PiLp.single_apply] using h

theorem projected_gradient (x : E k) :
    stiffProjection k (gradient (potential k) x) = stiffProjection k x := by
  ext i
  change gradient (potential k) x i.succ = x i.succ
  simp [potential_gradient, drift]

private theorem piece_strict (i : Idx k) : StrictConvexOn ℝ univ (piece i) := by
  by_cases hi : i = 0
  · convert soft_strict using 1
    ext t
    simp [piece, hi]
  refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
  simp only [piece, ite_eq_right hi, smul_eq_mul]
  linarith only [congrArg (fun s ↦ s * (a * x ^ 2 + b * y ^ 2)) hab,
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]

theorem strict (k : ℕ) : StrictConvexOn ℝ univ (potential k) := by
  refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
  have h : ∃ i, x i ≠ y i := by
    by_contra! he
    exact hne (by ext i; exact he i)
  obtain ⟨j, hj⟩ := h
  simp only [potential, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · exact fun i _ ↦ (piece_strict i).convexOn.2 (mem_univ (x i)) (mem_univ (y i))
      ha.le hb.le hab
  · exact ⟨j, Finset.mem_univ _, (piece_strict j).2 (mem_univ _) (mem_univ _) hj ha hb hab⟩

theorem lipschitz (k : ℕ) : LipschitzWith 1 (gradient (potential k)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  simp only [PiLp.sub_apply, potential_gradient, drift]
  split_ifs
  · exact slope_sq _ _
  · exact le_rfl

private lemma error_norm (x : E k) : ‖gradient (potential k) x - x‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simpa [PiLp.sub_apply, potential_gradient, drift] using slope_error (x 0)

theorem far (x y : E k) (hxy : 4 ≤ ‖x - y‖) :
    1 / 2 * ‖x - y‖ ^ 2 ≤ ⟪gradient (potential k) x - gradient (potential k) y, x - y⟫ := by
  have hn := (norm_sub_le _ _).trans (add_le_add (error_norm y) (error_norm x))
  have hi := (real_inner_le_norm _ (x-y)).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  rw [show gradient (potential k) y - y - (gradient (potential k) x - x) =
    x - y - (gradient (potential k) x - gradient (potential k) y) by abel,
    inner_sub_left, real_inner_self_eq_norm_sq] at hi
  linarith only [hi, mul_le_mul_of_nonneg_right hxy (norm_nonneg (x - y))]

/-- The nonquadratic part acts only on the first coordinate. -/
theorem formula (x : E k) :
    potential k x = ‖x‖ ^ 2 / 2 - Real.sqrt (1 + x 0 ^ 2) + 1 := by
  rw [potential, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,
    Fin.sum_univ_succ (fun i : Idx k ↦ x i ^ 2)]
  simp only [piece, ite_true, soft_formula, Fin.succ_ne_zero, ite_false, ← Finset.mul_sum]
  ring

theorem min_zero (k : ℕ) : IsMinOn (potential k) univ 0 := by
  intro x _
  change potential k 0 ≤ potential k x
  rw [show potential k 0 = 0 by simp [formula], formula]
  have hx : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa [Real.norm_eq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x 0) 2
  linarith only [hx, Real.sq_sqrt (show 0 ≤ 1 + x 0 ^ 2 by positivity),
    sq_nonneg (Real.sqrt (1 + x 0 ^ 2) - 1)]

theorem partition (k : ℕ) : gibbsPartition (potential k) ≠ ⊤ := by
  have hi := (integrable_exp_neg_mul_norm_sq (H := E k) (1 / 4) (by norm_num)).const_mul
    (Real.exp 1)
  have h : Integrable (fun x ↦ Real.exp (-potential k x)) volume := by
    have hc := Real.continuous_exp.comp (differentiable k).continuous.neg
    refine hi.mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, formula]
    apply Real.exp_le_exp.mpr
    have hx : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by
      simpa [Real.norm_eq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x 0) 2
    linarith only [hx, Real.sq_sqrt (show 0 ≤ 1 + x 0 ^ 2 by positivity),
      sq_nonneg (Real.sqrt (1 + x 0 ^ 2) - 2)]
  exact ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦
    Real.exp_nonneg _)).mp h.hasFiniteIntegral).ne

private def axis (k : ℕ) (x : Line) : E k := EuclideanSpace.single 0 (x 0)

private lemma axis_norm (x : Line) : ‖axis k x‖ = ‖x‖ := by
  have he : line (x 0) = x := by ext i; rw [Subsingleton.elim i 0]; rfl
  rw [axis, PiLp.norm_single, ← norm_line, he]

private lemma axis_value (x : Line) : potential k (axis k x) = flatCore 1 x := by
  have h := axis_norm (k := k) x
  have hn := PiLp.norm_single 2 (fun _ : Idx k ↦ ℝ) 0 (x 0)
  rw [formula, axis_norm, flatCore, harrisRadius]
  have hx : ‖x‖ = ‖x 0‖ := h.symm.trans hn
  simp [axis, EuclideanSpace.single, hx, Real.norm_eq_abs]

/-- Restriction to the first axis recovers the one-dimensional flat core. -/
theorem not_strong (k : ℕ) :
    ¬ ∃ m : ℝ, 0 < m ∧ StrongConvexOn univ m (potential k) := by
  rintro ⟨m, hm, hs⟩
  apply flatCore_not_strong 1
  refine ⟨m, hm, convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have h := hs.2 (mem_univ (axis k x)) (mem_univ (axis k y)) ha hb hab
  have h₁ : a • axis k x + b • axis k y = axis k (a • x + b • y) := by
    ext i
    by_cases hi : i = 0 <;> simp [axis, EuclideanSpace.single, hi]
  have h₂ : axis k x - axis k y = axis k (x - y) := by
    ext i
    by_cases hi : i = 0 <;> simp [axis, EuclideanSpace.single, hi]
  rw [h₁, h₂, axis_norm, axis_value, axis_value, axis_value] at h
  exact h

private def factor (i : Idx k) (t : ℝ) := Real.exp (-piece i t)

private lemma factorization (x : Idx k → ℝ) :
    Real.exp (-potential k (WithLp.toLp 2 x)) = ∏ i, factor i (x i) := by
  unfold potential factor
  rw [← Real.exp_sum, ← Finset.sum_neg_distrib]

private lemma unit_moment (i : Fin (k + 1)) :
    (∫ x, x i.succ ^ 2 ∂gibbsMeasure (potential k)) = 1 := by
  have hd := differentiable k
  have := isProbabilityMeasure_gibbs_of_finite_partition _ hd.continuous (partition k)
  have hg (t : ℝ) : factor i.succ t = Real.exp (-(1/2) * t ^ 2) := by
    simp [factor, piece]
  have hn : (∫ t, factor i.succ t) ≠ 0 := by
    simp_rw [hg]
    rw [integral_gaussian]
    positivity
  have hm : (∫ t, factor i.succ t * t ^ 2) = ∫ t, factor i.succ t := by
    simp_rw [hg]
    exact integral_gaussian_density_sq
  have h := integral_product_density_coordinate factor i.succ 1 (fun t ↦ t ^ 2) hn
  simp only [one_mul, hm, div_self hn, mul_one] at h
  have he : (∫ x : E k, Real.exp (-potential k x) * x i.succ ^ 2) =
      (∫ x : E k, Real.exp (-potential k x)) := by
    rw [← (PiLp.volume_preserving_toLp (Idx k)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding
      (fun x : E k ↦ Real.exp (-potential k x) * x i.succ ^ 2),
      ← (PiLp.volume_preserving_toLp (Idx k)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding (fun x : E k ↦ Real.exp (-potential k x))]
    change (∫ x : Idx k → ℝ, Real.exp (-potential k (WithLp.toLp 2 x)) * x i.succ ^ 2) =
      (∫ x : Idx k → ℝ, Real.exp (-potential k (WithLp.toLp 2 x)))
    simp_rw [factorization]
    exact h
  have h₁ := integral_gibbs_eq_weighted (potential k) hd (fun _ ↦ (1:ℝ))
  simp only [integral_const, probReal_univ, one_smul, mul_one] at h₁
  rw [integral_gibbs_eq_weighted (potential k) hd, he, ← h₁]

/-- Exactly one unit of second moment per Gaussian coordinate. -/
theorem projected_moment (k : ℕ) :
    (∫ x, ‖stiffProjection k x‖ ^ 2 ∂gibbsMeasure (potential k)) = (k : ℝ) + 1 := by
  have hπ : MemLp id 2 (gibbsMeasure (potential k)) :=
    convex_gibbs_memLp_id _ (differentiable k).continuous (strict k).convexOn (partition k) 2
      (by norm_num)
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  change (∫ x, ∑ i : Fin (k + 1), x i.succ ^ 2 ∂gibbsMeasure (potential k)) = _
  rw [integral_finsetSum]
  · simp [unit_moment]
  · intro i _
    let T := EuclideanSpace.proj (𝕜 := ℝ) i.succ
    exact (T.lipschitzWith.comp_memLp (map_zero T) hπ).integrable_sq

end Witness

end ULA.StrictConvex
