import UnadjustedLangevin.Convex.ColdGaussianExample

set_option linter.style.header false

/-! # A logarithmically sharp lower bound for a cold Gaussian family

Taking all stiff coordinates together controls the step through their joint
root mean square radius. The flat coordinate's exact variance recurrence
then supplies the logarithm in the elapsed-time lower bound.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

private abbrev Full (k : ℕ) := EuclideanSpace ℝ (Fin (k + 2))

/-- Projection onto the d−1 unit-curvature coordinates. -/
def stiffProjection (k : ℕ) : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin (k + 1)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin (k + 1) ↦ x i.succ)
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; rfl }

theorem stiffProjection_bound (k : ℕ) :
    ‖stiffProjection k‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ (fun i : Fin (k + 2) ↦ (x i) ^ 2)]
  exact le_add_of_nonneg_left (sq_nonneg (x 0))

private def targetCenter (k : ℕ) : Full k :=
  WithLp.toLp 2 (fun i : Fin (k + 2) ↦ if i = 1 then (1 : ℝ) else 0)

private theorem targetCenter_zero (k : ℕ) : targetCenter k 0 = 0 := by
  change (if (0 : Fin (k + 2)) = 1 then (1 : ℝ) else 0) = 0
  simp

private theorem stiff_radial_identity (k : ℕ) (x : Full k) :
    ⟪gradient (coldGaussianPotential k) x, x - targetCenter k⟫ =
      coldGaussianAlpha k * (x 0) ^ 2 +
        ‖stiffProjection k x - stiffProjection k (targetCenter k)‖ ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq]
  congr 1
  · simp only [RCLike.inner_apply, conj_trivial, coldGaussianPotential_gradient,
      PiLp.sub_apply, targetCenter_zero, ite_true, sub_zero, Fin.zero_ne_one, ite_false]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [coldGaussianPotential_gradient, ite_eq_right (Fin.succ_ne_zero i), one_mul,
      RCLike.inner_apply, conj_trivial, sq]
    rfl

private lemma flat_mem (k : ℕ) (μ : Measure (Full k)) (hm : MemLp id 2 μ) :
    MemLp (fun x : Full k ↦ x 0) 2 μ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 2))).lipschitzWith.comp_memLp
    (map_zero _) hm

private lemma stiff_mem (k : ℕ) (μ : Measure (Full k)) [IsProbabilityMeasure μ]
    (hm : MemLp id 2 μ) : MemLp
      (fun x ↦ stiffProjection k x - stiffProjection k (targetCenter k)) 2 μ :=
  ((stiffProjection k).lipschitzWith.comp_memLp (map_zero _) hm).sub (memLp_const _)

private theorem stiff_target_moment (k : ℕ) :
    (∫ x, ‖stiffProjection k x - stiffProjection k (targetCenter k)‖ ^ 2
      ∂gibbsMeasure (coldGaussianPotential k)) = (k : ℝ) + 1 := by
  let U := coldGaussianPotential k
  let π := gibbsMeasure U
  obtain ⟨hU, hL, hconv, hZ⟩ := coldGaussianPotential_data k
  have := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hm : MemLp id 2 π := convex_gibbs_memLp_id U hU.continuous hconv hZ 2 (by decide)
  have hcrit : gradient (coldGaussianPotential k) (targetCenter k) = 0 := by
    ext i
    rw [coldGaussianPotential_gradient]
    simp [targetCenter]
  have he := convex_gibbs_integral_radial_score _ 1 hconv hU hL hZ (targetCenter k) hcrit
  simp_rw [stiff_radial_identity] at he
  rw [integral_add ((flat_mem k π hm).integrable_sq.const_mul _)
      (stiff_mem k π hm).norm.integrable_sq, integral_const_mul,
    (coldGaussianPotential_secondMoments k).1,
    mul_one_div_cancel (coldGaussianAlpha_pos k).ne', finrank_euclideanSpace_fin] at he
  push_cast at he
  linarith only [he]

private theorem projection_transfer {k : ℕ} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [SecondCountableTopology F]
    (μ π : Measure (Full k)) [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (T : Full k →L[ℝ] F) (hT : ‖T‖ ≤ 1) (b : F)
    (hm : MemLp id 2 μ) (hp : MemLp id 2 π) {ε : ℝ} (hε : 0 < ε)
    (hacc : wasserstein2 μ π ≤ ENNReal.ofReal ε) :
    Real.sqrt (∫ x, ‖T x - b‖ ^ 2 ∂μ) ≤ ε + Real.sqrt (∫ x, ‖T x - b‖ ^ 2 ∂π) := by
  have hμ : MemLp (fun x ↦ T x - b) 2 μ :=
    (T.lipschitzWith.comp_memLp (map_zero _) hm).sub (memLp_const b)
  have hπ : MemLp (fun x ↦ T x - b) 2 π :=
    (T.lipschitzWith.comp_memLp (map_zero _) hp).sub (memLp_const b)
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hacc
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hacc
  rw [ENNReal.toReal_ofReal hε.le] at hr
  have hc := Hilbert.projectedRMS_le_of_secondMoment π T b
    (Real.sqrt (∫ x, ‖T x - b‖ ^ 2 ∂π)) (Real.sqrt_nonneg _) hπ
    (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).ge
  have he := Hilbert.projectedRMSReal_le_wasserstein2Real_add T hT b _ (Real.sqrt_nonneg _) hf hc
  rw [Hilbert.projectedRMSReal_eq_sqrt_integral _ _ _ hμ.eLpNorm_ne_top] at he
  exact he.trans (add_le_add_left hr _)

private theorem cold_chain_mem (k : ℕ) (h : ℝ) (n : ℕ) :
    MemLp id 2 ((ulaLawStep (coldGaussianPotential k) h)^[n] (Measure.dirac 0)) := by
  have hL := (coldGaussianPotential_data k).2.1
  induction n with
  | zero =>
    apply (integrable_norm_rpow_iff (p := 2) measurable_id.aestronglyMeasurable
      (by norm_num) (by norm_num)).mp
    exact integrable_dirac (by simp)
  | succ n ih =>
    have := ulaLawStep_iterate_isProbability _ 1 hL h (Measure.dirac 0) n
    rw [Function.iterate_succ_apply']
    exact ulaLawStep_memLp_two _ 1 hL h _ ih

private theorem stiff_moment_sum (k : ℕ) (μ : Measure (Full k)) [IsProbabilityMeasure μ]
    (hm : MemLp id 2 μ) :
    (∫ x, ‖stiffProjection k x - stiffProjection k (targetCenter k)‖ ^ 2 ∂μ) =
      ∑ i : Fin (k + 1), ∫ x : Full k, (x i.succ - targetCenter k i.succ) ^ 2 ∂μ := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  apply integral_finsetSum
  intro i _
  let T := EuclideanSpace.proj (𝕜 := ℝ) i.succ
  exact ((T.lipschitzWith.comp_memLp (map_zero T) hm).sub
    (memLp_const (targetCenter k i.succ))).integrable_sq

private theorem stiff_moment_recursion (k : ℕ) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    let ν := fun i : ℕ ↦ (ulaLawStep (coldGaussianPotential k) h)^[i] (Measure.dirac 0)
    let m := fun i ↦ ∫ x, ‖stiffProjection k x - stiffProjection k (targetCenter k)‖ ^ 2 ∂ν i
    m (n + 1) = (1 - h) ^ 2 * m n + 2 * h * ((k : ℝ) + 1) := by
  intro ν m
  have hL := (coldGaussianPotential_data k).2.1
  have hp (i : ℕ) : IsProbabilityMeasure (ν i) :=
    ulaLawStep_iterate_isProbability _ 1 hL h (Measure.dirac 0) i
  have := hp n
  have := hp (n + 1)
  have hi (i : Fin (k + 1)) :
      (∫ x, (x i.succ - targetCenter k i.succ) ^ 2 ∂ν (n + 1)) =
        (1 - h) ^ 2 * (∫ x, (x i.succ - targetCenter k i.succ) ^ 2 ∂ν n) + 2 * h := by
    let T := EuclideanSpace.proj (𝕜 := ℝ) i.succ
    have hgrad (x : Full k) :
        T (gradient (coldGaussianPotential k) x) = 1 * (T x - targetCenter k i.succ) := by
      change gradient (coldGaussianPotential k) x i.succ = 1 * (x i.succ - targetCenter k i.succ)
      simp [coldGaussianPotential_gradient, targetCenter]
    have he := ula_centered_coordinate_second_moment _ 1 hL T (cold_coordinate_stdGaussian _)
      (targetCenter k i.succ) 1 hgrad (ν n)
      ((T.lipschitzWith.comp_memLp (map_zero T) (cold_chain_mem k h n)).sub (memLp_const _)) hh.le
    rw [one_mul] at he
    unfold ν
    rw [Function.iterate_succ_apply']
    exact he
  unfold m
  rw [stiff_moment_sum k (ν (n + 1)) (cold_chain_mem k h (n + 1)),
    stiff_moment_sum k (ν n) (cold_chain_mem k h n)]
  simp_rw [hi]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [mul_comm]

/-- Persistent accuracy constrains the step by the combined bias of all d−1
unit-curvature directions, even though the cold start has a nonzero mean error. -/
theorem coldGaussian_stiff_step (k : ℕ) {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (N : ℕ) (hacc : ∀ n ≥ N, wasserstein2
      ((ulaLawStep (coldGaussianPotential k) h)^[n] (Measure.dirac 0))
      (gibbsMeasure (coldGaussianPotential k)) ≤ ENNReal.ofReal ε) :
    Real.sqrt ((k : ℝ) + 1) * h ≤ 4 * ε := by
  let U := coldGaussianPotential k
  let π := gibbsMeasure U
  let ν := fun n : ℕ ↦ (ulaLawStep U h)^[n] (Measure.dirac 0)
  let m := fun n ↦ ∫ x, ‖stiffProjection k x - stiffProjection k (targetCenter k)‖ ^ 2 ∂ν n
  let b := Real.sqrt ((k : ℝ) + 1)
  obtain ⟨hU, hL, hconv, hZ⟩ := coldGaussianPotential_data k
  have := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hm : MemLp id 2 π := convex_gibbs_memLp_id U hU.continuous hconv hZ 2 (by decide)
  have hb : 0 < b := by unfold b; positivity
  have hsq : b ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hbd (i : ℕ) : m (N + i) ≤ (b + ε) ^ 2 := by
    have := ulaLawStep_iterate_isProbability U 1 hL h (Measure.dirac 0) (N + i)
    have hdist := projection_transfer (ν (N + i)) π (stiffProjection k) (stiffProjection_bound k)
      (stiffProjection k (targetCenter k)) (cold_chain_mem k h _) hm hε
      (hacc _ (Nat.le_add_right ..))
    rw [show π = gibbsMeasure (coldGaussianPotential k) from rfl,
      stiff_target_moment k, add_comm ε] at hdist
    exact (Real.sqrt_le_iff.mp hdist).2
  have hfix := affine_variance_ceiling (fun i ↦ m (N + i))
    (by positivity : 0 < 2 * h * ((k : ℝ) + 1))
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbd
    (fun i ↦ stiff_moment_recursion k hh (N + i))
  have hlim := (coldGaussian_exponential_iteration_lower k hh hε N hacc).1
  have h1 : b ^ 2 ≤ (1 - h / 2) * (b + ε) ^ 2 := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * h)).mp
    rw [← hsq] at hfix
    nlinarith only [hfix]
  have hroot : b ≤ (1 - h / 4) * (b + ε) := by
    apply (sq_le_sq₀ hb.le (mul_nonneg (by linarith) (by positivity))).mp
    rw [mul_pow]
    apply h1.trans (mul_le_mul_of_nonneg_right _ (sq_nonneg _))
    nlinarith [sq_nonneg h]
  change b * h ≤ 4 * ε
  nlinarith only [hroot, mul_nonneg hh.le hε.le]

/-- The exact variance recurrence retains a geometric deficit. Persistent
accuracy keeps the invariant variance inflation too small to mask that deficit. -/
private theorem flat_geometric_deficit {σ α h ε : ℝ} (hσ : 4 ≤ σ)
    (hα : 0 < α) (ha : α * σ ^ 2 = 1) (hh : 0 < h) (hlim : h < 2)
    (hcap : h ≤ 4 * ε) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (v : ℕ → ℝ) (h0 : v 0 = 0)
    (hrec : ∀ n, v (n + 1) = (1 - α * h) ^ 2 * v n + 2 * h)
    (N : ℕ) (hv : (σ - ε) ^ 2 ≤ v N) :
    σ ^ 2 * Real.log (σ / ε) ≤ 20 * h * (N : ℝ) := by
  let z := (1 - α * h) ^ 2
  have hs : 0 < σ := by linarith
  have ha₁ : α * h ≤ 1 / 2 := by
    have hss : 4 ≤ σ ^ 2 := by nlinarith only [hσ]
    nlinarith only [mul_le_mul_of_nonneg_left hss hα.le,
      mul_le_mul_of_nonneg_left hlim.le hα.le, ha]
  have hz : 0 < 1 - α * h := by linarith
  have hz₀ : 0 < z := sq_pos_of_pos hz
  have hscale : σ ^ 2 * (1 - z) = 2 * h * (1 - α * h / 2) := by
    unfold z
    linear_combination (2 * h - α * h ^ 2) * ha
  have hvar (n : ℕ) : v n * (1 - α * h / 2) = σ ^ 2 * (1 - z ^ n) := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [hrec, pow_succ]
      change (z * v n + 2 * h) * _ = _
      linear_combination z * ih - hscale
  have hdef : σ ^ 2 * z ^ N ≤ 3 * ε * σ := by
    have h1 := mul_le_mul_of_nonneg_right hv (by linarith : 0 ≤ 1 - α * h / 2)
    have h2 : (σ - ε) ^ 2 ≤ σ ^ 2 := by
      exact (sq_le_sq₀ (by linarith) hs.le).2 (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ α * h / 2)
    rw [hvar N] at h1
    have h4 : σ ^ 2 * (α * h / 2) = h / 2 := by
      linear_combination h / 2 * ha
    nlinarith only [h1, h3, h4, sq_nonneg ε, hcap, hε, mul_le_mul_of_nonneg_right hσ hε.le]
  have hratio : (σ / ε) * z ^ N ≤ 3 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hε).2
    apply (mul_le_mul_iff_left₀ hs).mp
    nlinarith only [hdef]
  have hlog : Real.log (σ / ε) + (N : ℝ) * Real.log z ≤ Real.log 3 := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) hratio
  have hlog3 : 5 * Real.log 3 ≤ 4 * Real.log (σ / ε) := by
    have h4 : 4 ≤ σ / ε := (le_div_iff₀ hε).mpr (by linarith)
    have hpow : (3 : ℝ) ^ 5 ≤ (σ / ε) ^ 4 := by
      exact le_trans (by norm_num : (3 : ℝ) ^ 5 ≤ 4 ^ 4)
        (pow_le_pow_left₀ (by norm_num) h4 _)
    have h := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    exact h
  have hzlog : -(4 * (α * h)) ≤ Real.log z := by
    have hi : (1 - α * h)⁻¹ ≤ 1 + 2 * (α * h) := by
      rw [← one_div]
      apply (div_le_iff₀ hz).mpr
      nlinarith only [mul_nonneg (mul_nonneg hα.le hh.le) (sub_nonneg.mpr ha₁)]
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
    rw [Real.log_inv] at hl
    unfold z
    rw [Real.log_pow]
    norm_num
    linarith only [hi, hl]
  have hj : Real.log (σ / ε) ≤ 20 * (α * h) * (N : ℝ) := by
    linarith only [hlog, hlog3, mul_le_mul_of_nonneg_left hzlog (Nat.cast_nonneg (α := ℝ) N)]
  apply (mul_le_mul_of_nonneg_left hj (sq_nonneg σ)).trans_eq
  linear_combination 20 * h * (N : ℝ) * ha

/-- The slow coordinate needs elapsed time at least
4^d log(2^d/ε)/20 under the persistent accuracy requirement. -/
theorem coldGaussian_slow_time (k : ℕ) {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (N : ℕ) (hacc : ∀ n ≥ N, wasserstein2
      ((ulaLawStep (coldGaussianPotential k) h)^[n] (Measure.dirac 0))
      (gibbsMeasure (coldGaussianPotential k)) ≤ ENNReal.ofReal ε) :
    (4 : ℝ) ^ (k + 2) * Real.log ((2 : ℝ) ^ (k + 2) / ε) ≤ 20 * h * (N : ℝ) := by
  let U := coldGaussianPotential k
  let π := gibbsMeasure U
  let ν := fun n : ℕ ↦ (ulaLawStep U h)^[n] (Measure.dirac 0)
  let T := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 2))
  let σ := (2 : ℝ) ^ (k + 2)
  let α := coldGaussianAlpha k
  let v := fun n ↦ ∫ x : Full k, (x 0) ^ 2 ∂ν n
  obtain ⟨hU, hL, hconv, hZ⟩ := coldGaussianPotential_data k
  have := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hm : MemLp id 2 π := convex_gibbs_memLp_id U hU.continuous hconv hZ 2 (by decide)
  have hp (n : ℕ) : IsProbabilityMeasure (ν n) :=
    ulaLawStep_iterate_isProbability _ 1 hL h (Measure.dirac 0) n
  have hσ : 4 ≤ σ := by
    apply le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hσ₂ : σ ^ 2 = (4 : ℝ) ^ (k + 2) := by unfold σ; rw [sq, ← mul_pow]; norm_num
  have hgrad (x : Full k) : T (gradient U x) = α * (T x - 0) := by
    change gradient (coldGaussianPotential k) x 0 = α * (x 0 - 0)
    simp [coldGaussianPotential_gradient, α]
  have hrec (n) : v (n + 1) = (1 - α * h) ^ 2 * v n + 2 * h := by
    have := hp n
    have he := ula_centered_coordinate_second_moment _ 1 hL T (cold_coordinate_stdGaussian _)
      0 α hgrad (ν n)
      ((T.lipschitzWith.comp_memLp (map_zero T) (cold_chain_mem k h n)).sub (memLp_const _)) hh.le
    simp only [sub_zero] at he
    unfold v ν
    rw [Function.iterate_succ_apply']
    exact he
  have h0 : v 0 = 0 := by simp [v, ν]
  have := hp N
  have he := projection_transfer π (ν N) T (cold_coordinate_opNorm_le_one _) 0
    hm (cold_chain_mem k h N) hε (by rw [WassersteinMixing.wasserstein2_symm]; exact hacc N le_rfl)
  simp only [sub_zero, Real.norm_eq_abs, sq_abs] at he
  change Real.sqrt (∫ x : Full k, (x 0) ^ 2 ∂gibbsMeasure (coldGaussianPotential k)) ≤
    ε + Real.sqrt (v N) at he
  rw [(coldGaussianPotential_secondMoments k).1, coldGaussianAlpha,
    one_div_one_div, ← hσ₂, Real.sqrt_sq (by linarith)] at he
  have hlow : (σ - ε) ^ 2 ≤ v N := by
    apply (pow_le_pow_left₀ (by linarith : 0 ≤ σ - ε)
      (by linarith : σ - ε ≤ Real.sqrt (v N)) 2).trans_eq
    exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have ha : α * σ ^ 2 = 1 := by
    unfold α coldGaussianAlpha
    rw [hσ₂, one_div_mul_cancel (by positivity)]
  obtain ⟨hlim, hcap, _⟩ := coldGaussian_exponential_iteration_lower k hh hε N hacc
  rw [← hσ₂]
  exact flat_geometric_deficit hσ (coldGaussianAlpha_pos k) ha hh hlim hcap hε hε₁ v h0 hrec N hlow

/-- Lower bound for the actual Gaussian Gibbs target and cold-start ULA, valid
for every positive fixed step. Combining the joint stiff-coordinate bias with
the slow variance relaxation yields the factor √d and the logarithm. -/
theorem coldGaussian_sharp_count (k : ℕ) {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (N : ℕ) (hacc : ∀ n ≥ N, wasserstein2
      ((ulaLawStep (coldGaussianPotential k) h)^[n] (Measure.dirac 0))
      (gibbsMeasure (coldGaussianPotential k)) ≤ ENNReal.ofReal ε) :
    (4 : ℝ) ^ (k + 2) * Real.sqrt ((k : ℝ) + 2) * Real.log ((2 : ℝ) ^ (k + 2) / ε) /
      (160 * ε) ≤ (N : ℝ) := by
  have htime := coldGaussian_slow_time k hh hε hε₁ N hacc
  have hcap := coldGaussian_stiff_step k hh hε N hacc
  have hd : Real.sqrt ((k : ℝ) + 2) ≤ 2 * Real.sqrt ((k : ℝ) + 1) := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hh' : Real.sqrt ((k : ℝ) + 2) * h ≤ 8 * ε := by
    linarith only [mul_le_mul_of_nonneg_right hd hh.le, hcap]
  apply (div_le_iff₀ (by positivity)).2
  linarith only [mul_le_mul_of_nonneg_left htime (Real.sqrt_nonneg ((k : ℝ) + 2)),
    mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg (α := ℝ) N)]

end ULA.Convex
