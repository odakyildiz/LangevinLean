import UnadjustedLangevin.StrongConvex.Counts
import UnadjustedLangevin.Convex.DiagRateCount
import UnadjustedLangevin.StrictConvex.Theorem
import UnadjustedLangevin.StrictConvex.Example
import UnadjustedLangevin.StrictConvex.Rotation
import UnadjustedLangevin.Convex.ColdTheorem
import UnadjustedLangevin.Convex.InverseProblems
import UnadjustedLangevin.GaussianMoments
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Integration

set_option linter.style.header false

/-! # Examples and consequences of the matching Wasserstein bounds

The statements here connect the three ULA developments. They use the same
sequence of marginals and the same optimal count for persistent accuracy.
The identifier c in a minimizer hypothesis denotes the point called x⋆ in the paper.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter ULA.Convex
open scoped ENNReal NNReal Topology

namespace ULA.StrongConvex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
/-- At a half step from the origin, the variance in each coordinate tends
to four thirds. The Gaussian laws specify the whole trajectory of marginals. -/
theorem half_step_variance (d : ℕ) :
    let U := displacedFlatPotential 1 (0 : EuclideanSpace ℝ (Fin d))
    let v := fun n : ℕ ↦ (1 - ((1 / 2 : ℝ) ^ n) ^ 2) / (3 / 4)
    (∀ n : ℕ, (ulaLawStep U (1 / 2))^[n] (Measure.dirac 0) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ Real.sqrt (v n) • z)) ∧
    Tendsto v atTop (𝓝 (4 / 3)) := by
  intro U v
  constructor
  · intro n
    have hq : ((1 / 2 : ℝ) ^ n) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    simpa only [U, v, sub_self, smul_zero, add_zero, zero_add, one_mul, Real.sqrt_one,
      inv_one, mul_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (1 : ℝ) - 1 / 2 / 2 = 3 / 4 by norm_num, ← div_eq_mul_inv,
      Real.sqrt_div (sub_nonneg.mpr hq)] using
      displaced_flat_law (0 : EuclideanSpace ℝ (Fin d)) 0 zero_lt_one
        (show 0 < (1 : ℝ) / 2 by norm_num) (by norm_num) n
  · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
    have hc := ((tendsto_const_nhds (x := (1 : ℝ))).sub (ht.pow 2)).div_const (3 / 4)
    norm_num at hc
    exact hc

/-- For unit precision, the mean is the slowest transient exactly when
the starting point differs from the minimizer. -/
theorem unit_gaussian_count_limit (c x : E) :
    Tendsto (fun ε : ℝ ↦ ε * (coldUlaOptimalCount (displacedFlatPotential 1 c) x ε : ℝ) /
      Real.log (1 / ε)) (𝓝[>] 0) (𝓝 (if x = c then Real.sqrt d / 8 else Real.sqrt d / 4)) := by
  let α : Fin d → ℝ := fun _ ↦ 1
  have hU : Diagonal.potential α c = displacedFlatPotential 1 c := by
    funext y
    simp only [Diagonal.potential, α, displacedFlatPotential, EuclideanSpace.real_norm_sq_eq,
      Finset.mul_sum, PiLp.sub_apply]
  have hb : Diagonal.slope α = Real.sqrt d / 4 := by simp [Diagonal.slope, α]
  obtain ⟨i, hi⟩ := Diagonal.slowest α c x
  have hr : Diagonal.rate α c x = if x = c then 2 else 1 := by
    split_ifs with hx
    · simpa [hx, Diagonal.speed, α] using hi
    · have hdiff : ∃ j, x j - c j ≠ 0 := by
        by_contra! hall
        exact hx (by ext j; exact sub_eq_zero.mp (hall j))
      obtain ⟨j, hj⟩ := hdiff
      have hle : Diagonal.rate α c x ≤ Diagonal.speed (α j) (x j - c j) :=
        Finset.inf'_le (fun k ↦ Diagonal.speed (α k) (x k - c k)) (Finset.mem_univ j)
      apply le_antisymm
      · simpa [Diagonal.speed, α, hj] using hle
      · rw [hi]
        unfold Diagonal.speed α
        split <;> norm_num
  have ht := Diagonal.count_limit (α := α) (fun _ ↦ zero_lt_one) c x
  rw [hU, hb, hr] at ht
  split_ifs at ht ⊢
  · convert ht using 2
    ring
  · simpa using ht

end ULA.StrongConvex
end

noncomputable section
open MeasureTheory Set ULA.Convex Asymptotics
open scoped ENNReal NNReal Topology

namespace ULA.StrictConvex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Translating the radial example to any prescribed minimizer preserves the
midpoint condition and still rules out every positive strong convexity modulus. -/
theorem translated_flatCore (c : E) :
    let U := fun x ↦ flatCore d (x - c)
    U ∈ gapClass c ∧ ¬ ∃ m : ℝ, 0 < m ∧ StrongConvexOn univ m U := by
  intro U
  obtain ⟨hs, hd, hl, hz, hm, hg, hn⟩ := flatCore_separates d
  have hcomb (x y : E) (a b : ℝ) (h : a + b = 1) :
      a • x + b • y - c = a • (x - c) + b • (y - c) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, h, one_smul]
  have hstrict : StrictConvexOn ℝ univ U := by
    refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
    have hne' : x - c ≠ y - c := fun e ↦ hne (sub_left_injective e)
    unfold U
    rw [hcomb x y a b hab]
    exact hs.2 (mem_univ _) (mem_univ _) hne' ha hb hab
  have hT (x : E) : HasFDerivAt (fun y ↦ y - c) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const c
  have hgrad (x : E) : gradient U x = gradient (flatCore d) (x - c) := by
    apply ext_inner_right ℝ
    intro y
    change inner ℝ (gradient (flatCore d ∘ fun y ↦ y - c) x) y =
      inner ℝ (gradient (flatCore d) (x - c)) y
    rw [inner_gradient_left, inner_gradient_left,
      ((hd (x - c)).hasFDerivAt.comp x (hT x)).fderiv]
    rfl
  have hsmooth : LipschitzWith 1 (gradient U) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [hgrad, hgrad]
    simpa only [dist_sub_right] using hl.dist_le_mul (x - c) (y - c)
  have ht := measurePreserving_sub_right (volume : Measure E) c
  have hw : Measurable (gibbsWeight (flatCore d)) :=
    hd.continuous.measurable.neg.exp.ennreal_ofReal
  have hp : gibbsPartition U = gibbsPartition (flatCore d) := ht.lintegral_comp hw
  have hmin : IsMinOn U univ c := by
    intro x _
    change flatCore d (c - c) ≤ flatCore d (x - c)
    rw [sub_self]
    exact hm (mem_univ _)
  have hgap : MidpointGap U (1 / 8) 8 := by
    intro x y hxy
    have he : midpoint ℝ x y - c = midpoint ℝ (x - c) (y - c) := by
      rw [midpoint_eq_smul_add, midpoint_eq_smul_add, smul_add, smul_add]
      apply hcomb
      norm_num
    unfold U
    rw [he]
    exact hg (x - c) (y - c) (by rw [sub_sub_sub_cancel_right]; exact hxy)
  refine ⟨⟨hstrict, hd.comp (fun x ↦ (hT x).differentiableAt), hsmooth,
    hp.trans_ne hz, hmin, hgap⟩, ?_⟩
  rintro ⟨m, hm', hstrong⟩
  apply hn
  refine ⟨m, hm', convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := hstrong.2 (mem_univ (x + c)) (mem_univ (y + c)) ha hb hab
  simpa only [U, hcomb _ _ a b hab, add_sub_cancel_right, add_sub_add_right_eq_sub] using h

/-- With the same prescribed mode, the normalized strongly convex class is a
proper subset of the one-distance midpoint class in every positive dimension. -/
theorem strongClass_ssubset_gapClass (c : E) :
    ULA.StrongConvex.strongClass c ⊂ gapClass c := by
  constructor
  · rintro U ⟨p, hc⟩
    refine ⟨p.strong.strictConvexOn p.curvature, p.diff, p.smooth, p.target.2.1, hc, ?_⟩
    convert strongConvex_midpointGap p.strong 8 using 1
    norm_num
  · intro he
    obtain ⟨hg, hn⟩ := translated_flatCore c
    have hp := (he hg).1
    exact hn ⟨1 / 4, hp.curvature, hp.strong⟩

end ULA.StrictConvex
end

noncomputable section
open MeasureTheory Set ULA.Convex
open scoped ENNReal NNReal

namespace ULA.StrictConvex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The Gaussian shift bound for bounded tests, written in terms of the
initial distance and elapsed time. -/
theorem bounded_shift (U : E → ℝ) (L : ℝ≥0) (hU : Differentiable ℝ U)
    (hconv : ConvexOn ℝ univ U) (hLip : LipschitzWith L (gradient U))
    {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (n : ℕ) (hn : 0 < n) (x y : E) (hxy : ‖x - y‖ ≤ Real.sqrt ((n : ℝ) * h))
    (f : E → ℝ) (hf : Measurable f) (B : ℝ) (hb : ∀ z, ‖f z‖ ≤ B) :
    |(∫ z, f z ∂((ulaLawStep U h)^[n] (Measure.dirac x))) -
      (∫ z, f z ∂((ulaLawStep U h)^[n] (Measure.dirac y)))| ≤
      2 * ‖x - y‖ / Real.sqrt ((n : ℝ) * h) * B := by
  let μ := fun z ↦ (ulaLawStep U h)^[n] (Measure.dirac z)
  have hp (z : E) : IsProbabilityMeasure (μ z) :=
    ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac z) n
  have hi (z : E) : MemLp f 2 (μ z) :=
    MemLp.of_bound hf.aestronglyMeasurable _ (ae_of_all _ hb)
  have hsq : (∫ z, f z ^ 2 ∂μ y) ≤ B ^ 2 := by
    calc
      _ ≤ ∫ _z, B ^ 2 ∂μ y := integral_mono (hi y).integrable_sq
        (integrable_const _) (fun z ↦ by
          simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hb z) 2)
      _ = _ := by simp
  have hB := (norm_nonneg (f x)).trans (hb x)
  have hsep := pow_le_pow_left₀ (norm_nonneg _) hxy 2
  rw [Real.sq_sqrt (by positivity)] at hsep
  have hbound := convex_ula_shift_mean U L hU hconv hLip hh hstep n hn x y hsep f hf (hi x) (hi y)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  norm_num
  exact hbound.trans (mul_le_mul_of_nonneg_left hsq (by positivity))

end ULA.StrictConvex
end

noncomputable section
open MeasureTheory Set ULA.Convex
open scoped ENNReal NNReal

namespace ULA.StrictConvex

/-- Removing every strongly convex potential leaves the same order of the
worst count at any prescribed minimizer and starting point in dimension at least two. -/
theorem matching_without_strong (k : ℕ) (c x₀ : EuclideanSpace ℝ (Fin (k + 2)))
    (ε : ℝ) (he : 0 < ε) (he' : ε ≤ Real.sqrt ((k : ℝ) + 2) / 32) :
    let b := Real.sqrt ((k : ℝ) + 2)
    let C := 2 * countFactor 1 (1 / 16) 8 1
    let counts := (fun U ↦ (coldUlaOptimalCount U x₀ ε : ℝ)) ''
      {U ∈ gapClass c | ¬ ∃ m : ℝ, 0 < m ∧ StrongConvexOn univ m U}
    0 < C ∧ b / (96 * ε) * Real.log ((b + ‖x₀ - c‖) / ε) ≤ sSup counts ∧
      sSup counts ≤ C * (b / ε) * Real.log ((b + ‖x₀ - c‖) / ε) := by
  intro b C counts
  have hb : Real.sqrt ((k + 2 : ℕ) : ℝ) = b := by unfold b; push_cast; rfl
  have hsmall : ε ≤ Real.sqrt ((k + 2 : ℕ) : ℝ) / 32 := by rw [hb]; exact he'
  have hC : 0 < C := (matching_from_point c x₀ ε he hsmall).1
  obtain ⟨e, _, _, hs, hd, hl, hz, hc, hg, hn, heps⟩ := Witness.rotated_lower k c x₀
  have hmem : (coldUlaOptimalCount (Witness.rotated c e) x₀ ε : ℝ) ∈ counts :=
    ⟨_, ⟨⟨hs, hd, hl, hz, hc, hg⟩, hn⟩, rfl⟩
  have hlog : 1 ≤ Real.log ((b + ‖x₀ - c‖) / ε) := by
    have hratio : 32 ≤ (b + ‖x₀ - c‖) / ε := by
      apply (le_div_iff₀ he).mpr
      unfold b
      linarith only [he', norm_nonneg (x₀ - c)]
    exact (Real.le_log_iff_exp_le (by linarith only [hratio])).mpr
      (by linarith only [hratio, Real.exp_one_lt_three])
  have hub : ∀ n ∈ counts, n ≤ C * (b / ε) * Real.log ((b + ‖x₀ - c‖) / ε) := by
    rintro _ ⟨U, ⟨⟨hs', hd', hl', hz', hc', hg'⟩, _⟩, rfl⟩
    have hu := one_scale_from_point U hs' hd' 1 (by norm_num) hl' hz' (1 / 8) 8
      (by norm_num) (by norm_num) hg' c hc' x₀ ε he (by linarith only [he, hsmall])
    rw [hb, show (1 / 8 : ℝ) / 2 = 1 / 16 by norm_num] at hu
    refine hu.trans ?_
    have hn : 0 ≤ C * (b / ε) := mul_nonneg hC.le (div_nonneg (Real.sqrt_nonneg _) he.le)
    have h := mul_le_mul_of_nonneg_left hlog hn
    unfold C at *
    linarith only [h]
  exact ⟨hC, (heps ε he he').trans (le_csSup ⟨_, hub⟩ hmem), csSup_le ⟨_, hmem⟩ hub⟩

end ULA.StrictConvex
end

noncomputable section
open Filter Asymptotics
open scoped NNReal Topology

namespace ULA.Convex
section PaperExamples
variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The smooth radial prior gives the fixed-target rate from any prescribed point,
including when the observation map has a nontrivial kernel. -/
theorem inversePosterior_count [NeZero d] (A : E →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ≥0) (hlam : 0 < (lam : ℝ)) (x : E) :
    let U := inversePosterior A y lam
    A1 U ∧ (fun ε ↦ (coldUlaOptimalCount U x ε : ℝ)) =Θ[𝓝[>] 0]
      (fun ε ↦ Real.log (1 / ε) / ε) := by
  have hL : 0 < (inversePosteriorLipschitzBound A lam : ℝ) := by
    change 0 < ‖A‖ ^ 2 + (lam : ℝ)
    positivity
  have hU : A1 (inversePosterior A y lam) :=
    ⟨inversePosterior_convex A y lam, inversePosterior_differentiable A y lam,
      ⟨_, hL, inversePosterior_gradient_lipschitz A y lam⟩,
      inversePosterior_partition_finite A y lam hlam⟩
  exact ⟨hU, (hU.cold_matching x).2.1⟩

end PaperExamples
end ULA.Convex
end

noncomputable section
open Filter
open scoped Topology

namespace ULA.Convex
section UnitDisplacement
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A Gaussian of radius b at unit displacement has separate obstructions
from its mean and variance. The second applies even when the tolerance exceeds one. -/
theorem spherical_count_lower (x c : E) (hc : ‖x - c‖ = 1)
    {α ε : ℝ} (ha : 0 < α) (he : 0 < ε)
    (hs : 8 * ε ≤ Real.sqrt (d : ℝ) / Real.sqrt α) :
    let b := Real.sqrt (d : ℝ) / Real.sqrt α
    let N := coldUlaOptimalCount (displacedFlatPotential α c) x ε
    b * Real.log (1 / ε) / (8 * ε) ≤ (N : ℝ) ∧ b / (32 * ε) ≤ (N : ℝ) := by
  intro b N
  have hb : 0 < b := lt_of_lt_of_le (by positivity : 0 < 8 * ε) hs
  obtain ⟨hconv, hU, hLip, hZ, _⟩ := displaced_flat_data_of_le (L := ⟨α, ha.le⟩) ha le_rfl c
  have hmin := (coldUlaOptimalCount_isLeast d _ ⟨α, ha.le⟩ ha hconv hU hLip hZ x he).1
  have hpass : N ∈ coldUlaCounts (displacedFlatPotential α (x - c)) 0 ε := by
    apply (displaced_flat_count_iff _ _ ha he N).mpr
    simpa only [zero_sub, norm_neg] using (displaced_flat_count_iff c x ha he N).mp hmin
  obtain ⟨h, hh, hacc⟩ := hpass
  obtain ⟨hcap, hm, hv⟩ := coldIsotropic_lower ha _ hc hh he N hacc
  let t := α * h
  have ht : t ≤ 1 / 2 := (mul_le_mul_iff_left₀ hb).mp (by linarith only [hcap, hs])
  have hz : 0 < 1 - t := by linarith
  have hcost : (N : ℝ) * t * b ≤ (N : ℝ) * (4 * ε) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg _)
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have hlog := Real.log_le_log (pow_pos hz _) hm
    rw [Real.log_pow] at hlog
    have hrec := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
    rw [Real.log_inv] at hrec
    have hmul := mul_le_mul_of_nonneg_right hrec hz.le
    rw [sub_mul, inv_mul_cancel₀ hz.ne', one_mul] at hmul
    have ht₀ : 0 < t := mul_pos ha hh
    have hneg : Real.log (1 - t) ≤ 0 := Real.log_nonpos hz.le (by linarith)
    have hpart : -Real.log (1 - t) ≤ 2 * t := by
      nlinarith only [hmul, mul_nonneg (neg_nonneg.mpr hneg)
        (show 0 ≤ 1 - t - 1 / 2 by linarith)]
    rw [one_div, Real.log_inv]
    have hfin : -Real.log ε ≤ 2 * (N : ℝ) * t := by
      linarith only [hlog, mul_le_mul_of_nonneg_left hpart (Nat.cast_nonneg (α := ℝ) N)]
    linarith only [hcost, mul_le_mul_of_nonneg_right hfin hb.le]
  · rw [div_le_iff₀ (by positivity)]
    have hv' := (le_div_iff₀ hb).mp hv
    have hpow := one_add_mul_le_pow (show (-2 : ℝ) ≤ -t by linarith) (2 * N)
    rw [← sub_eq_add_neg] at hpow
    push_cast at hpow
    linarith only [hcost, mul_le_mul_of_nonneg_right hpow hb.le, hv', hs, hb.le]

end UnitDisplacement
end ULA.Convex
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal Topology

namespace ULA.Convex
section PaperExamples
-- The two elementary moment calculations follow the argument of
-- KineticLangevin.GaussianFourth, kept local to avoid a cross-library import.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
/-- The standard real Gaussian has fourth moment three. -/
private theorem scalarGaussian_fourth :
    (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1) = 3 := by
  let F (t : ℝ) := Real.exp (t ^ 2 / 2)
  have hF (t : ℝ) : HasDerivAt F (t * F t) t := by
    convert (((hasDerivAt_id t).pow 2).div_const 2).exp using 1
    · simp [F, id]
    · simp [F, id]; ring
  have h₁ : deriv F = fun t ↦ t * F t := funext fun t ↦ (hF t).deriv
  have h₂ : deriv (fun t ↦ t * F t) = fun t ↦ (1 + t ^ 2) * F t := by
    ext t
    have h : HasDerivAt (fun u ↦ u * F u) _ t := (hasDerivAt_id t).mul (hF t)
    rw [h.deriv]
    dsimp
    ring
  have h₃ : deriv (fun t ↦ (1 + t ^ 2) * F t) = fun t ↦ (3 * t + t ^ 3) * F t := by
    ext t
    have h : HasDerivAt (fun u ↦ (1 + u ^ 2) * F u) _ t :=
      (((hasDerivAt_id t).pow 2).const_add 1).mul (hF t)
    rw [h.deriv]
    dsimp
    ring
  have h₄ : deriv (fun t ↦ (3 * t + t ^ 3) * F t) =
      fun t ↦ (3 + 6 * t ^ 2 + t ^ 4) * F t := by
    ext t
    have h : HasDerivAt (fun u ↦ (3 * u + u ^ 3) * F u) _ t :=
      (((hasDerivAt_id t).const_mul 3).add ((hasDerivAt_id t).pow 3)).mul (hF t)
    rw [h.deriv]
    dsimp
    ring
  calc
    _ = iteratedDeriv 4 (mgf (fun x : ℝ ↦ x) (gaussianReal 0 1)) 0 :=
      (iteratedDeriv_mgf_zero (by simp) 4).symm
    _ = iteratedDeriv 4 F 0 := by simp [mgf_fun_id_gaussianReal, F]
    _ = 3 := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h₁,
        h₂, h₃, h₄]
      norm_num [F]

/-- The exact Gaussian norm fourth moment retains the `2p` term, including
one-dimensional targets where replacing it by `p²` would be invalid. -/
private theorem stdGaussian_norm_fourth_moment (ι : Type*) [Fintype ι] :
    (∫ z : EuclideanSpace ℝ ι, ‖z‖^4 ∂stdGaussian (EuclideanSpace ℝ ι)) =
      (Fintype.card ι : ℝ)^2+2*(Fintype.card ι : ℝ) := by
  classical
  let μ : Measure (ι → ℝ) := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
  have hlaw (i : ι) : HasLaw (fun w : ι → ℝ ↦ w i) (gaussianReal 0 1) μ :=
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).hasLaw
  have hmem4 (i : ι) : MemLp (fun w : ι → ℝ ↦ w i) 4 μ :=
    (hlaw i).memLp (memLp_id_gaussianReal (4 : ℝ≥0))
  have hi4 (i : ι) : Integrable (fun w : ι → ℝ ↦ (w i)^4) μ := by
    convert (hmem4 i).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0) using 1
    funext w
    simp only [Real.norm_eq_abs,show (4 : ℕ)=2*2 by rfl,pow_mul,sq_abs]
  have hi (i j : ι) : Integrable (fun w : ι → ℝ ↦ (w i)^2*(w j)^2) μ := by
    apply ((hi4 i).add (hi4 j)).mono' (by fun_prop)
    filter_upwards [] with w
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    change (w i)^2*(w j)^2 ≤ (w i)^4+(w j)^4
    nlinarith [sq_nonneg ((w i)^2-(w j)^2)]
  have hsecond (i : ι) : (∫ w : ι → ℝ, (w i)^2 ∂μ)=1 := by
    have he := (hlaw i).integral_comp (f := fun x : ℝ ↦ x^2) (by fun_prop)
    change (∫ w : ι → ℝ, (w i)^2 ∂μ) = ∫ x : ℝ,x^2 ∂gaussianReal 0 1 at he
    exact he.trans (ULA.centered_gaussian_second_moment 1)
  have hfourth (i : ι) : (∫ w : ι → ℝ, (w i)^4 ∂μ)=3 := by
    have he := (hlaw i).integral_comp (f := fun x : ℝ ↦ x^4) (by fun_prop)
    change (∫ w : ι → ℝ, (w i)^4 ∂μ) = ∫ x : ℝ,x^4 ∂gaussianReal 0 1 at he
    exact he.trans scalarGaussian_fourth
  have hind : iIndepFun (fun i (w : ι → ℝ) ↦ w i) μ :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hcross (i j : ι) : (∫ w : ι → ℝ, (w i)^2*(w j)^2 ∂μ) = if i=j then 3 else 1 := by
    by_cases hij : i=j
    · subst j
      simpa [← pow_add] using hfourth i
    · rw [ite_eq_right hij]
      have hsq := (hind.indepFun hij).comp (φ := fun x : ℝ ↦ x^2) (ψ := fun x : ℝ ↦ x^2)
        (by fun_prop) (by fun_prop)
      change IndepFun (fun w : ι → ℝ ↦ (w i)^2) (fun w : ι → ℝ ↦ (w j)^2) μ at hsq
      rw [hsq.integral_fun_mul_eq_mul_integral
        (by exact (show Measurable (fun w : ι → ℝ ↦ (w i)^2) by fun_prop).aestronglyMeasurable)
        (by exact (show Measurable (fun w : ι → ℝ ↦ (w j)^2) by fun_prop).aestronglyMeasurable),
        hsecond i, hsecond j, one_mul]
  rw [← map_pi_eq_stdGaussian,integral_map (by fun_prop) (by fun_prop)]
  change (∫ w : ι → ℝ, ‖WithLp.toLp 2 w‖^4 ∂μ) = _
  have hexpand (w : ι → ℝ) : ‖WithLp.toLp 2 w‖^4 =
      ∑ i : ι, ∑ j : ι, (w i)^2*(w j)^2 := by
    rw [show ‖WithLp.toLp 2 w‖^4=(‖WithLp.toLp 2 w‖^2)^2 by ring,
      EuclideanSpace.real_norm_sq_eq,pow_two,Finset.sum_mul_sum]
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hi _ j),hcross]
  have he (i j : ι) : (if i=j then (3 : ℝ) else 1)=1+(if i=j then 2 else 0) := by
    split_ifs <;> norm_num
  simp_rw [he,Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A spherical quadratic attains the fourth-moment bound for the Gibbs gradient. -/
theorem spherical_fourth_moment {L : ℝ} (hL : 0 < L) (c : E) :
    let U := displacedFlatPotential L c
    (∫ x, ‖gradient U x‖ ^ 4 ∂gibbsMeasure U) = L ^ 2 * d * ((d : ℝ) + 2) := by
  obtain ⟨_, _, hLip, _, _, hg⟩ := displaced_flat_data_of_le (L := ⟨L, hL.le⟩) hL le_rfl c
  dsimp only
  rw [displaced_flat_gibbs c hL, integral_map (by fun_prop)
    (show AEStronglyMeasurable (fun x ↦ ‖gradient (displacedFlatPotential L c) x‖ ^ 4) _ from
     (hLip.continuous.norm.pow 4).aestronglyMeasurable)]
  have he (z : E) :
      ‖gradient (displacedFlatPotential L c) (c + (Real.sqrt L)⁻¹ • z)‖ ^ 4 =
        L ^ 2 * ‖z‖ ^ 4 := by
    rw [hg, add_sub_cancel_left, smul_smul,
      show L * (Real.sqrt L)⁻¹ = Real.sqrt L by
        rw [← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.mpr hL).ne', ← sq, Real.sq_sqrt hL.le],
      norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hL.le]
  simp_rw [he]
  rw [integral_const_mul, stdGaussian_norm_fourth_moment, Fintype.card_fin]
  ring

end PaperExamples
end ULA.Convex
end
