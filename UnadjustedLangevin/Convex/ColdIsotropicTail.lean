import UnadjustedLangevin.Convex.ColdIsotropicExact
import UnadjustedLangevin.Convex.ColdEnvelope
import UnadjustedLangevin.Convex.ColdMatching

set_option linter.style.header false

/-! # Exact persistent error on displaced spherical Gaussians

For a stable step the squared distance is quadratic in the standard deviation
relative to the limiting standard deviation. This ratio increases towards one.
A positive secant slope at any time implies all subsequent slopes are positive,
so only the first iterate and the limiting bias enter the supremum.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace ULA.Convex

private def isotropicQuad (a b t r : ℝ) : ℝ :=
  (1 - r ^ 2) * a ^ 2 + b ^ 2 * (r * t - 1) ^ 2

private theorem isotropic_secant (a b t r s : ℝ) :
    isotropicQuad a b t s - isotropicQuad a b t r =
      (s - r) * ((b ^ 2 * t ^ 2 - a ^ 2) * (s + r) - 2 * b ^ 2 * t) := by
  unfold isotropicQuad
  ring

private theorem isotropic_endpoint (a b : ℝ) {t r s : ℝ} (ht : 1 ≤ t)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ 1) :
    isotropicQuad a b t s ≤ isotropicQuad a b t r ∨
      isotropicQuad a b t s ≤ isotropicQuad a b t 1 := by
  rcases le_or_gt (isotropicQuad a b t s) (isotropicQuad a b t r) with h | h
  · exact Or.inl h
  right
  have hinc := sub_pos.mpr h
  rw [isotropic_secant] at hinc
  have hsl := pos_of_mul_pos_right hinc (sub_nonneg.mpr hrs)
  have hcoeff : 0 < b ^ 2 * t ^ 2 - a ^ 2 := by
    have ht₀ : 0 ≤ t := zero_le_one.trans ht
    exact pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) (sub_pos.mp hsl))
      (add_nonneg (hr.trans hrs) hr)
  rw [← sub_nonneg, isotropic_secant]
  apply mul_nonneg (sub_nonneg.mpr hs)
  apply hsl.le.trans
  linarith only [mul_le_mul_of_nonneg_left (by linarith only [hrs, hs] : s + r ≤ 1 + s)
    hcoeff.le]

private theorem isotropic_endpoint_sup (a : ℝ) {b t z : ℝ} (hb : 0 ≤ b)
    (ht : 1 ≤ t) (hz : 0 ≤ z) (hz₁ : z < 1) (N : ℕ) :
    let f (n : ℕ) := ENNReal.ofReal (Real.sqrt (z ^ n * a ^ 2 +
      b ^ 2 * (Real.sqrt (1 - z ^ n) * t - 1) ^ 2))
    (⨆ n ≥ N, f n) = max (f N) (ENNReal.ofReal (b * (t - 1))) := by
  intro f
  let g (u : ℝ) := ENNReal.ofReal (Real.sqrt (isotropicQuad a b t u))
  let r (n : ℕ) := Real.sqrt (1 - z ^ n)
  have he (n : ℕ) : f n = g (r n) := by
    unfold g r isotropicQuad
    rw [Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hz hz₁.le)), sub_sub_cancel]
  have hone : g 1 = ENNReal.ofReal (b * (t - 1)) := by
    unfold g isotropicQuad
    rw [one_pow, sub_self, zero_mul, zero_add, one_mul, ← mul_pow,
      Real.sqrt_sq (mul_nonneg hb (sub_nonneg.mpr ht))]
  simp_rw [he, ← hone]
  apply le_antisymm
  · refine iSup₂_le fun n hn ↦ ?_
    have hmon : r N ≤ r n :=
      Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_of_le_one hz hz₁.le hn) 1)
    have hr : r n ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (pow_nonneg hz n))
    rcases isotropic_endpoint a b ht (Real.sqrt_nonneg _) hmon hr with h | h
    · exact le_max_of_le_left (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt h))
    · exact le_max_of_le_right (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt h))
  · refine max_le (le_iSup₂_of_le N le_rfl le_rfl) ?_
    have hlim : Tendsto r atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one hz hz₁)
      simpa only [sub_zero, Real.sqrt_one, r] using h.sqrt
    have hg : Continuous g := by
      unfold g isotropicQuad
      apply ENNReal.continuous_ofReal.comp
      fun_prop
    apply le_of_tendsto ((hg.tendsto 1).comp hlim)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact le_iSup₂_of_le n hn le_rfl

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- At and beyond the stability threshold the error of the tail is infinite,
regardless of the chosen point and starting index. -/
theorem displaced_flat_tail_unstable [NeZero d] (c x : E) {α h : ℝ}
    (ha : 0 < α) (hh : 0 < h) (hs : 2 ≤ α * h) (N : ℕ) :
    coldUlaTailError (displacedFlatPotential α c) x h N = ⊤ := by
  let U := displacedFlatPotential α c
  let L : ℝ≥0 := ⟨α, ha.le⟩
  let π := gibbsMeasure U
  let ν (n : ℕ) := (ulaLawStep U h)^[n] (Measure.dirac x)
  let m (n : ℕ) := ∫ y, ‖y - c‖ ^ 2 ∂ν n
  obtain ⟨hconv, hU, hLip, hZ, _, hg⟩ := displaced_flat_data_of_le (L := L) ha le_rfl c
  have hprobπ : IsProbabilityMeasure π :=
    isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hπ : MemLp id 2 π := convex_gibbs_memLp_id U hU.continuous hconv hZ 2 (by norm_num)
  have hprob (n : ℕ) : IsProbabilityMeasure (ν n) :=
    ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac x) n
  have hmem (n : ℕ) : MemLp id 2 (ν n) := by
    induction n with
    | zero =>
      apply (integrable_norm_rpow_iff (p := 2) measurable_id.aestronglyMeasurable
        (by norm_num) (by norm_num)).mp
      exact integrable_dirac (by simp)
    | succ n ih =>
      have := hprob n
      change MemLp _ 2 ((ulaLawStep U h)^[n + 1] _)
      rw [Function.iterate_succ_apply']
      exact ulaLawStep_memLp_two U L hLip h (ν n) ih
  have hrec (n : ℕ) : m (n + 1) = (1 - α * h) ^ 2 * m n + 2 * h * d := by
    have := hprob n
    unfold m
    rw [show ν (n + 1) = ulaLawStep U h (ν n) from Function.iterate_succ_apply' ..,
      displaced_moment_step U hLip c α hg hh (ν n) (hmem n), finrank_euclideanSpace_fin]
  by_contra hfin
  let ε := (coldUlaTailError U x h N).toReal + 1
  have hε : 0 < ε := by unfold ε; positivity
  have hbd (i : ℕ) : m (N + i) ≤ (ε + Real.sqrt (∫ y, ‖y - c‖ ^ 2 ∂π)) ^ 2 := by
    have := hprob (N + i)
    have hle : wasserstein2 (ν (N + i)) π ≤ coldUlaTailError U x h N :=
      le_iSup₂_of_le (N + i) (Nat.le_add_right ..) le_rfl
    have hacc : wasserstein2 (ν (N + i)) π ≤ ENNReal.ofReal ε :=
      hle.trans ((ENNReal.ofReal_toReal hfin).symm.le.trans
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)))
    exact (Real.sqrt_le_iff.mp (center_rms_transfer c (hmem _) hπ hε hacc)).2
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hpos : 0 < 2 * h * d := by positivity
  have hfix := affine_variance_ceiling (fun i ↦ m (N + i)) hpos
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbd (fun i ↦ hrec (N + i))
  have hneg : 1 - (1 - α * h) ^ 2 ≤ 0 := by nlinarith only [hs]
  exact hpos.not_ge (hfix.trans (mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)))

private theorem isotropic_cap_iff {b u ε : ℝ} (hb : 0 < b)
    (hε : 0 < ε) (hu : u < 2) :
    b * ((Real.sqrt (1 - u / 2))⁻¹ - 1) ≤ ε ↔ u ≤ 2 * (1 - (b / (b + ε)) ^ 2) := by
  have hs : 0 < Real.sqrt (1 - u / 2) := Real.sqrt_pos.mpr (by linarith)
  have hsum : 0 < b + ε := by positivity
  have h : b * ((Real.sqrt (1 - u / 2))⁻¹ - 1) ≤ ε ↔ b / (b + ε) ≤ Real.sqrt (1 - u / 2) := by
    rw [mul_sub, mul_one, ← div_eq_mul_inv, sub_le_iff_le_add, div_le_iff₀ hs,
      div_le_iff₀ hsum, add_comm ε b, mul_comm (b + ε)]
  rw [h, ← sq_le_sq₀ (by positivity) hs.le, Real.sq_sqrt (by linarith)]
  constructor <;> intro hh <;> linarith

/-- The exact supremum over the entire tail equals the larger of the error
at its first index and the limiting bias. This holds for every stable step,
including steps that reverse the sign of the mean discrepancy. -/
theorem displaced_flat_tail_exact (c x : E) {α h : ℝ}
    (ha : 0 < α) (hh : 0 < h) (hs : α * h < 2) (N : ℕ) :
    let b := Real.sqrt (d : ℝ) / Real.sqrt α
    let q := (1 - α * h) ^ N
    let t := (Real.sqrt (1 - α * h / 2))⁻¹
    coldUlaTailError (displacedFlatPotential α c) x h N =
      max (ENNReal.ofReal (Real.sqrt (q ^ 2 * ‖x - c‖ ^ 2 +
        b ^ 2 * (Real.sqrt (1 - q ^ 2) * t - 1) ^ 2))) (ENNReal.ofReal (b * (t - 1))) := by
  intro b q t
  let z := (1 - α * h) ^ 2
  have hz₁ : z < 1 := by
    unfold z
    nlinarith only [mul_pos (mul_pos ha hh) (sub_pos.mpr hs)]
  have ht : 1 ≤ t := by
    unfold t
    rw [← one_div]
    exact (one_le_div (Real.sqrt_pos.mpr (by linarith))).mpr
      (Real.sqrt_le_one.mpr (sub_le_self _ (by positivity)))
  have hb : 0 ≤ b := by unfold b; positivity
  have he (n : ℕ) : ((1 - α * h) ^ n) ^ 2 = z ^ n := by
    unfold z
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  unfold coldUlaTailError q
  simp_rw [displaced_flat_exact c x ha hh hs, he]
  exact isotropic_endpoint_sup ‖x - c‖ hb ht (sq_nonneg _) hz₁ N

/-- Feasibility at a given budget reduces to two scalar inequalities for a
single step. The explicit upper limit on the step is necessary and sufficient
for the limiting bias constraint. -/
theorem displaced_flat_count_iff [NeZero d] (c x : E) {α ε : ℝ}
    (ha : 0 < α) (hε : 0 < ε) (N : ℕ) :
    let b := Real.sqrt (d : ℝ) / Real.sqrt α
    N ∈ coldUlaCounts (displacedFlatPotential α c) x ε ↔
      ∃ h : ℝ, 0 < h ∧ α * h ≤ 2 * (1 - (b / (b + ε)) ^ 2) ∧
        let q := (1 - α * h) ^ N
        let t := (Real.sqrt (1 - α * h / 2))⁻¹
        q ^ 2 * ‖x - c‖ ^ 2 + b ^ 2 * (Real.sqrt (1 - q ^ 2) * t - 1) ^ 2 ≤ ε ^ 2 := by
  intro b
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hb : 0 < b := by unfold b; positivity
  unfold coldUlaCounts
  simp only [mem_ofPred_eq]
  apply exists_congr
  intro h
  apply and_congr_right
  intro hh
  rw [← iSup₂_le_iff]
  change coldUlaTailError (displacedFlatPotential α c) x h N ≤ ENNReal.ofReal ε ↔ _
  rcases lt_or_ge (α * h) 2 with hs | hs
  · rw [displaced_flat_tail_exact c x ha hh hs N, max_le_iff, ENNReal.ofReal_le_ofReal_iff hε.le,
      ENNReal.ofReal_le_ofReal_iff hε.le, Real.sqrt_le_iff, isotropic_cap_iff hb hε hs]
    simp only [hε.le, true_and, and_comm, b]
  · have hlt : 2 * (1 - (b / (b + ε)) ^ 2) < α * h := by
      linarith only [hs, show 0 < (b / (b + ε)) ^ 2 by positivity]
    rw [displaced_flat_tail_unstable c x ha hh hs]
    exact iff_of_false ENNReal.ofReal_lt_top.not_ge (fun h ↦ hlt.not_ge h.1)

end ULA.Convex
