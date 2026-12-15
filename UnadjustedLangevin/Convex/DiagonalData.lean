import UnadjustedLangevin.Convex.ColdA1

set_option linter.style.header false

/-! # Positive diagonal Gaussian targets under A1 -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace ULA.Convex.Diagonal

variable {d : ℕ} {α : Fin d → ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A quadratic potential with arbitrary positive coordinate precisions and translation. -/
def potential (α : Fin d → ℝ) (c x : E) :=
  ∑ i, (α i / 2) * (x i - c i) ^ 2

private lemma potential_deriv (α : Fin d → ℝ) (c x : E) : HasFDerivAt (potential α c)
    (∑ i, (α i * (x i - c i)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  apply HasFDerivAt.fun_sum
  intro i _
  let p := EuclideanSpace.proj (𝕜 := ℝ) i
  have h : HasDerivAt (fun s : ℝ ↦ (α i / 2) * s ^ 2)
      (α i * (x i - c i)) (x i - c i) := by
    convert ((hasDerivAt_pow 2 (x i - c i)).const_mul (α i / 2)) using 1
    ring
  have hh := h.comp_hasFDerivAt x (p.hasFDerivAt.sub_const (c i))
  exact hh

/-- Each coordinate has its own scalar precision. -/
theorem potential_gradient (α : Fin d → ℝ) (c x : E)
    (i : Fin d) : gradient (potential α c) x i = α i * (x i - c i) := by
  have h := congrArg (fun f : E →L[ℝ] ℝ ↦ f (EuclideanSpace.single i (1 : ℝ)))
    (potential_deriv α c x).fderiv
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right] at h
  simp only [sum_apply, smul_apply, smul_eq_mul] at h
  change _ = ∑ j, (α j * (x j - c j)) * ((EuclideanSpace.single i (1 : ℝ)) j) at h
  simpa [EuclideanSpace.single, PiLp.single_apply] using h

theorem minimizer (ha : ∀ i, 0 < α i) (c : E) : IsMinOn (potential α c) univ c := by
  intro x _
  change potential α c c ≤ potential α c x
  simp only [potential, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, Finset.sum_const_zero]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (half_pos (ha i)).le (sq_nonneg _)

private lemma convex (ha : ∀ i, 0 < α i) (c : E) :
    ConvexOn ℝ univ (potential α c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha' hb hab ↦ ?_⟩
  simp only [potential, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  change (α i / 2) * (a * x i + b * y i - c i) ^ 2 ≤ _
  have he : a * x i + b * y i - c i = a * (x i - c i) + b * (y i - c i) := by
    nlinarith only [congrArg (fun s : ℝ ↦ s * c i) hab]
  rw [he]
  have hj := sq_convex a b ha' hb hab (x i - c i) (y i - c i)
  linarith only [mul_le_mul_of_nonneg_left hj (half_pos (ha i)).le]
where
  sq_convex (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : ℝ) :
      (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
    nlinarith only [congrArg (fun z : ℝ ↦ z * (a * u ^ 2 + b * v ^ 2)) hab,
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]

theorem gradient_lipschitz (ha : ∀ i, 0 < α i) (c : E) (L : ℝ≥0)
    (hL : ∀ i, α i ≤ L) : LipschitzWith L (gradient (potential α c)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change (gradient (potential α c) x i - gradient (potential α c) y i) ^ 2 ≤
    (L : ℝ) ^ 2 * (x i - y i) ^ 2
  rw [potential_gradient, potential_gradient, ← mul_sub, sub_sub_sub_cancel_right, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha i).le (hL i) 2) (sq_nonneg _)

private lemma partition_finite [NeZero d] (ha : ∀ i, 0 < α i) (c : E) :
    gibbsPartition (potential α c) ≠ ⊤ := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ α Finset.univ_nonempty
  let a := α j / 2
  have hp : 0 < a := half_pos (ha j)
  have hi := (integrable_exp_neg_mul_norm_sq (H := E) a hp).comp_sub_right c
  have hdom (x : E) : a * ‖x - c‖ ^ 2 ≤ potential α c x := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hj i (Finset.mem_univ i))
      (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg (x i - c i))
  have hdiff : Differentiable ℝ (potential α c) :=
    fun x ↦ (potential_deriv α c x).differentiableAt
  have hI : Integrable (fun x : E ↦ Real.exp (-potential α c x)) := by
    apply hi.mono' (Real.continuous_exp.comp hdiff.continuous.neg).aestronglyMeasurable
    filter_upwards with x
    change ‖Real.exp (-potential α c x)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    simpa only [neg_mul] using Real.exp_le_exp.mpr (neg_le_neg (hdom x))
  exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mp
    hI.hasFiniteIntegral).ne

/-- The admissible Lipschitz bound is the largest coordinate precision. -/
theorem admissible [NeZero d] (ha : ∀ i, 0 < α i) (c : E) : A1 (potential α c) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ α Finset.univ_nonempty
  exact ⟨convex ha c, fun x ↦ (potential_deriv α c x).differentiableAt,
    ⟨⟨α j, (ha j).le⟩, ha j, gradient_lipschitz ha c _ fun i ↦ hj i (Finset.mem_univ i)⟩,
    partition_finite ha c⟩

end ULA.Convex.Diagonal
