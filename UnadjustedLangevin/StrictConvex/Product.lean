import UnadjustedLangevin.StrictConvex.Obstruction
import UnadjustedLangevin.StrictConvex.Projection
import UnadjustedLangevin.Convex.InverseProblems

set_option linter.style.header false

/-! # Failure of every uniform midpoint gap

A coordinate with asymptotically linear potential makes the gap arbitrarily
small at any fixed length. The slow Gaussian block still controls the count.
-/

noncomputable section
open MeasureTheory Set ULA.Convex
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.StrictConvex.Product

private def tail : ℝ → ℝ := inversePosterior (0 : ℝ →L[ℝ] ℝ) 0 1

private lemma tail_formula (s : ℝ) : tail s = Real.sqrt (1 + s ^ 2) := by
  simp [tail, inversePosterior, harrisRadius, Real.norm_eq_abs]

private lemma tail_sq (s : ℝ) : tail s ^ 2 = 1 + s ^ 2 := by
  rw [tail_formula, Real.sq_sqrt (by positivity)]

private lemma tail_pos (s : ℝ) : 0 < tail s := by
  rw [tail_formula]
  positivity

private lemma tail_strict : StrictConvexOn ℝ univ tail := by
  refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
  have hc : 1 + x * y < tail x * tail y := by
    have hs : (1 + x * y) ^ 2 < (tail x * tail y) ^ 2 := by
      rw [mul_pow, tail_sq, tail_sq]
      linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
    exact lt_of_not_ge fun he ↦ (not_le_of_gt hs)
      (pow_le_pow_left₀ (mul_pos (tail_pos x) (tail_pos y)).le he 2)
  simp only [smul_eq_mul]
  apply (sq_lt_sq₀ (tail_pos _).le (by have := tail_pos x; have := tail_pos y; positivity)).mp
  rw [tail_sq]
  have he : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
  linarith only [he, congrArg (fun z ↦ a ^ 2 * z) (tail_sq x),
    congrArg (fun z ↦ b ^ 2 * z) (tail_sq y), mul_lt_mul_of_pos_left hc (mul_pos ha hb)]

private lemma tail_smooth : LipschitzWith 1 (gradient tail) := by
  simpa [tail, inversePosteriorLipschitzBound] using
    inversePosterior_gradient_lipschitz (0 : ℝ →L[ℝ] ℝ) 0 1

private lemma tail_diff : Differentiable ℝ tail :=
  inversePosterior_differentiable _ _ _

private lemma tail_finite : gibbsPartition tail ≠ ⊤ :=
  inversePosterior_partition_finite (0 : ℝ →L[ℝ] ℝ) 0 1 (by norm_num)

local notation:max "E" k:max => EuclideanSpace ℝ (Fin (k + 3))
local notation:max "B" k:max => EuclideanSpace ℝ (Fin (k + 2))
variable (k : ℕ) {v ε : ℝ}

/-- The additional coordinate has potential √(1+s²). On the remaining
coordinates the Gaussian has variances v, 1, …, 1. -/
def potential (k : ℕ) (v : ℝ) (x : E k) : ℝ :=
  tail (x 0) + flatAxis k v (stiffProjection (k + 1) x)

theorem formula (x : E k) : potential k v x =
    Real.sqrt (1 + x 0 ^ 2) + flatAxis k v (stiffProjection (k + 1) x) := by
  rw [potential, tail_formula]

private lemma product_strict (hv : 1 ≤ v) :
    StrictConvexOn ℝ univ (potential k v) := by
  have hs := (flatAxis_data k hv).1
  let P := stiffProjection (k + 1)
  refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
  have h : tail (a • x 0 + b • y 0) + flatAxis k v (a • P x + b • P y) <
      a • tail (x 0) + b • tail (y 0) + (a • flatAxis k v (P x) + b • flatAxis k v (P y)) := by
    by_cases he : x 0 = y 0
    · have hp : P x ≠ P y := by
        intro hp
        apply hne
        ext i
        refine Fin.cases he (fun j ↦ ?_) i
        exact congrArg (fun z : B k ↦ z j) hp
      exact add_lt_add_of_le_of_lt (tail_strict.convexOn.2 (mem_univ _) (mem_univ _)
        ha.le hb.le hab) (hs.2 (mem_univ _) (mem_univ _) hp ha hb hab)
    exact add_lt_add_of_lt_of_le (tail_strict.2 (mem_univ _) (mem_univ _) he ha hb hab)
      (hs.convexOn.2 (mem_univ _) (mem_univ _) ha.le hb.le hab)
  simp only [potential, PiLp.add_apply, PiLp.smul_apply, map_add, map_smul, smul_add]
  exact h.trans_eq (by unfold P; abel)

private lemma derivative (hv : 1 ≤ v) (x : E k) :
    let P := stiffProjection (k + 1)
    HasFDerivAt (potential k v)
      ((fderiv ℝ tail (x 0)).comp (EuclideanSpace.proj (𝕜 := ℝ) 0) +
      (fderiv ℝ (flatAxis k v) (P x)).comp P) x := by
  intro P
  exact ((tail_diff (x 0)).hasFDerivAt.comp x
    (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt).add
    (((flatAxis_data k hv).2.1 (P x)).hasFDerivAt.comp x P.hasFDerivAt)

private lemma product_inner (hv : 1 ≤ v) (x z : E k) :
    let P := stiffProjection (k + 1)
    ⟪gradient (potential k v) x, z⟫ =
    ⟪gradient tail (x 0), z 0⟫ + ⟪gradient (flatAxis k v) (P x), P z⟫ := by
  intro P
  rw [inner_gradient_left, inner_gradient_left, inner_gradient_left, (derivative k hv x).fderiv]
  rfl

private lemma head_gradient (hv : 1 ≤ v) (x : E k) :
    gradient (potential k v) x 0 = gradient tail (x 0) := by
  have h := product_inner k hv x (EuclideanSpace.single 0 1)
  have he : stiffProjection (k + 1) (EuclideanSpace.single 0 1) = 0 := by
    ext i
    change (EuclideanSpace.single (0 : Fin (k+3)) (1:ℝ)) i.succ = 0
    simp [EuclideanSpace.single]
  dsimp only at h
  rw [he, EuclideanSpace.inner_single_right] at h
  simpa [EuclideanSpace.single] using h

theorem projected_gradient (hv : 1 ≤ v) (x : E k) :
    stiffProjection (k + 1) (gradient (potential k v) x) =
      gradient (flatAxis k v) (stiffProjection (k + 1) x) := by
  ext i
  change gradient (potential k v) x i.succ = gradient (flatAxis k v) (stiffProjection (k + 1) x) i
  have h := product_inner k hv x (EuclideanSpace.single i.succ 1)
  have he : stiffProjection (k + 1) (EuclideanSpace.single i.succ 1) =
      EuclideanSpace.single i 1 := by
    ext j
    change (EuclideanSpace.single i.succ (1:ℝ)) j.succ = (EuclideanSpace.single i (1:ℝ)) j
    simp [EuclideanSpace.single]
  dsimp only at h
  rw [he, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right] at h
  simpa [EuclideanSpace.single] using h

private lemma split_norm (x : E k) :
    ‖x‖ ^ 2 = x 0 ^ 2 + ‖stiffProjection (k+1) x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  rfl

private lemma product_smooth (hv : 1 ≤ v) : LipschitzWith 1 (gradient (potential k v)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [split_norm, split_norm k (x - y)]
  simp only [PiLp.sub_apply, map_sub, head_gradient k hv, projected_gradient k hv]
  apply add_le_add
  · have h := tail_smooth.norm_sub_le (x 0) (y 0)
    simpa only [NNReal.coe_one, one_mul, Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) h 2
  · have h := (flatAxis_data k hv).2.2.1.norm_sub_le
      (stiffProjection (k + 1) x) (stiffProjection (k + 1) y)
    simpa only [NNReal.coe_one, one_mul] using pow_le_pow_left₀ (norm_nonneg _) h 2

/-- The product is strictly convex, smooth with Lipschitz constant one,
normalizable and minimized at the origin. -/
theorem data (hv : 1 ≤ v) :
    StrictConvexOn ℝ univ (potential k v) ∧ Differentiable ℝ (potential k v) ∧
      LipschitzWith 1 (gradient (potential k v)) ∧ gibbsPartition (potential k v) ≠ ⊤ ∧
      IsMinOn (potential k v) univ 0 := by
  obtain ⟨_, hd, _, _, hz, hm, _⟩ := flatAxis_data k hv
  refine ⟨product_strict k hv, fun x ↦ (derivative k hv x).differentiableAt,
      product_smooth k hv, ?_, ?_⟩
  · rw [projection_partition (potential k v) (flatAxis k v) tail tail_diff.continuous
      hd.continuous (fun _ ↦ rfl)]
    exact ENNReal.mul_ne_top tail_finite hz
  · intro x _
    change potential k v 0 ≤ potential k v x
    rw [formula, formula, map_zero]
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, Real.sqrt_one]
    exact add_le_add (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _)))
      (hm (mem_univ _))

private def axis (s : ℝ) : E k := EuclideanSpace.single 0 s

private lemma axis_value (s : ℝ) :
    potential k v (axis k s) = tail s + flatAxis k v 0 := by
  have hz : stiffProjection (k+1) (axis k s) = 0 := by
    ext i
    change axis k s i.succ = 0
    simp [axis, EuclideanSpace.single]
  rw [potential, hz]
  simp [axis, EuclideanSpace.single]

private lemma tail_small {δ s : ℝ} (hd : 0 < δ) (hs : 1 / δ ≤ s) :
    tail s - s < δ := by
  have he : 1 ≤ s * δ := (div_le_iff₀ hd).mp hs
  have hp : 0 < s := (by positivity : 0 < 1 / δ).trans_le hs
  rw [sub_lt_iff_lt_add']
  apply (sq_lt_sq₀ (tail_pos s).le (by positivity)).mp
  rw [tail_sq]
  linarith only [he, sq_nonneg δ]

/-- At each fixed distance the gap tends to zero along the additional axis. -/
theorem no_gap (v : ℝ) {μ R : ℝ} (hm : 0 < μ) (hr : 0 < R) :
    ¬ MidpointGap (potential k v) μ R := by
  intro hg
  let δ := μ * R ^ 2 / 4
  have hd : 0 < δ := by unfold δ; positivity
  let s := 1 / δ
  have he : axis k (s + R) - axis k s = axis k R := by
    ext i
    by_cases hi : i = 0 <;> simp [axis, EuclideanSpace.single, hi]
  have hmid : midpoint ℝ (axis k (s + R)) (axis k s) = axis k (s + R/2) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    ext i
    by_cases hi : i = 0 <;> simp [axis, EuclideanSpace.single, hi]
    ring
  have hlen : ‖axis k (s + R) - axis k s‖ = R := by
    rw [he]
    simpa only [axis, Real.norm_of_nonneg hr.le] using PiLp.norm_single 2
      (fun _ : Fin (k + 3) ↦ ℝ) (0 : Fin (k + 3)) R
  have h := hg _ _ hlen
  rw [hmid, axis_value, axis_value, axis_value] at h
  have hl : s + R/2 ≤ tail (s + R/2) := by
    rw [tail_formula]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have h₁ := tail_small hd (le_rfl : 1 / δ ≤ s)
  have h₂ := tail_small hd (show 1 / δ ≤ s + R from le_add_of_nonneg_right hr.le)
  change tail s - s < δ at h₁
  change δ ≤ _ at h
  linarith only [h, hl, h₁, h₂]

/-- Deleting the asymptotically linear coordinate preserves both the target
and the recursion of the Gaussian block. -/
theorem projected_count (hv : 1 ≤ v) (x : E k) (he : 0 < ε) :
    coldUlaOptimalCount (flatAxis k v) (stiffProjection (k+1) x) ε ≤
      coldUlaOptimalCount (potential k v) x ε := by
  obtain ⟨hsc, hd, hs, hz, _⟩ := data k hv
  obtain ⟨_, hV, hl, _⟩ := flatAxis_data k hv
  have ht := projection_gibbs (potential k v) (flatAxis k v) tail tail_diff tail_finite
    hV.continuous (fun _ ↦ rfl)
  have h := projection_count hsc.convexOn hd hs hz hl (stiffProjection (k+1)) 0
    (stiffProjection_bound (k+1)) (projection_noise (k+1))
    (fun y ↦ by simpa only [add_zero] using projected_gradient k hv y)
    (by simpa only [add_zero] using ht) x he
  simpa only [add_zero] using h

/-- The slow coordinate still enforces the full Gaussian lower bound. -/
theorem count_lower (hv : (k : ℝ) + 2 ≤ v) (he : 0 < ε) (he' : ε ≤ 1 / 8) :
    v * Real.sqrt ((k : ℝ) + 2) * Real.log (Real.sqrt v / ε) / ε / 96 ≤
      (coldUlaOptimalCount (potential k v) 0 ε : ℝ) := by
  have hv₁ : 1 ≤ v := by linarith only [hv, Nat.cast_nonneg (α := ℝ) k]
  have h := projected_count k hv₁ 0 he
  rw [map_zero] at h
  exact (flatAxis_matching k hv he he').1.trans (Nat.cast_le.mpr h)

/-- The cost is unbounded even when every member individually fails every
positive midpoint condition. The dimension and tolerance stay fixed. -/
theorem unbounded_no_gap (he : 0 < ε) (he' : ε ≤ 1 / 8) (M : ℕ) :
    ∃ U : E k → ℝ, StrictConvexOn ℝ univ U ∧ Differentiable ℝ U ∧
      LipschitzWith 1 (gradient U) ∧ gibbsPartition U ≠ ⊤ ∧ IsMinOn U univ 0 ∧
      (∀ μ R : ℝ, 0 < μ → 0 < R → ¬ MidpointGap U μ R) ∧ M < coldUlaOptimalCount U 0 ε := by
  let v := (k : ℝ) + 3 + 96 * (M : ℝ)
  have hv : (k : ℝ) + 2 ≤ v := by unfold v; linarith [Nat.cast_nonneg (α := ℝ) M]
  have hv₁ : 1 ≤ v := by linarith only [hv, Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨hc, hd, hl, hz, hm⟩ := data k hv₁
  refine ⟨potential k v, hc, hd, hl, hz, hm, fun _ _ h₁ h₂ ↦ no_gap k v h₁ h₂,
    Nat.cast_lt (α := ℝ) |>.mp ?_⟩
  apply lt_of_lt_of_le _ (count_lower k hv he he')
  have hlog : 1 ≤ Real.log (Real.sqrt v / ε) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ he]
    exact le_trans ((mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le he.le).trans
      (by linarith only [he'] : 3 * ε ≤ 1)) (Real.one_le_sqrt.mpr hv₁)
  have hdim := Real.one_le_sqrt.mpr (show 1 ≤ (k : ℝ) + 2 by
    linarith only [Nat.cast_nonneg (α := ℝ) k])
  rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ he]
  refine lt_of_lt_of_le ?_ ((le_mul_of_one_le_right (by positivity : 0 ≤ v) hdim).trans
    (le_mul_of_one_le_right (by positivity) hlog))
  unfold v
  linarith only [Nat.cast_nonneg (α := ℝ) k,
    mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ M * 96) (by linarith only [he'] : ε ≤ 1)]

end ULA.StrictConvex.Product
