import UnadjustedLangevin.Convex.ColdA1
import UnadjustedLangevin.Convex.InverseProblems
import Mathlib.Analysis.Convex.Deriv

set_option linter.style.header false

/-! # A fully specified quadratic core with exactly linear tails -/

noncomputable section

open MeasureTheory Module Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ULA.Convex

local notation "E" => EuclideanSpace ℝ (Fin 1)

private def huberScalar (t : ℝ) := if |t| ≤ 10 then t ^ 2 / 2 else 10 * |t| - 50

/-- A translated Huber potential with threshold ten. -/
def huberPotential (c z : E) := huberScalar (z 0 - c 0)

private def positiveQuadratic (t : ℝ) := (max 0 t) ^ 2 / 2

private lemma positiveQuadratic_deriv (t : ℝ) :
    HasDerivAt positiveQuadratic (max 0 t) t := by
  have hr (u : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) u u := by
    convert (hasDerivAt_pow 2 u).div_const (2 : ℝ) using 1
    ring
  have hl (u : ℝ) : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 u := hasDerivAt_const u _
  have he (u : ℝ) (hu : u ≤ 0) : positiveQuadratic u = 0 := by
    norm_num [positiveQuadratic, max_eq_left hu]
  have hf (u : ℝ) (hu : 0 ≤ u) : positiveQuadratic u = u ^ 2 / 2 := by
    rw [positiveQuadratic, max_eq_right hu]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_left ht.le]
    exact (hl t).congr_of_eventuallyEq ((gt_mem_nhds ht).mono fun u hu ↦ he u (le_of_lt hu))
  · rw [max_self, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact ((hl 0).hasDerivWithinAt.congr_of_mem he self_mem_Iic).union
      ((hr 0).hasDerivWithinAt.congr_of_mem hf self_mem_Ici)
  · rw [max_eq_right ht.le]
    exact (hr t).congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun u hu ↦ hf u (le_of_lt hu))

private lemma huberScalar_deriv (t : ℝ) :
    HasDerivAt huberScalar (max (-10) (min 10 t)) t := by
  have he : huberScalar =
      fun y ↦ positiveQuadratic (y + 10) - positiveQuadratic (y - 10) - 10 * y - 50 := by
    funext y
    unfold huberScalar positiveQuadratic
    rcases le_total y 0 with hy | hy
    · rw [abs_of_nonpos hy]
      split_ifs <;> simp only [max_def] <;> split_ifs <;> nlinarith
    · rw [abs_of_nonneg hy]
      split_ifs <;> simp only [max_def] <;> split_ifs <;> nlinarith
  rw [he]
  have h₁ := (positiveQuadratic_deriv (t + 10)).comp t ((hasDerivAt_id' t).add_const 10)
  have h₂ := (positiveQuadratic_deriv (t - 10)).comp t ((hasDerivAt_id' t).sub_const 10)
  have h₃ := (hasDerivAt_id' t).const_mul (10 : ℝ)
  refine (((h₁.sub h₂).sub h₃).sub_const 50).congr_deriv ?_
  simp only [max_def, min_def]
  split_ifs <;> linarith

private lemma huber_fderiv (c z : E) : HasFDerivAt (huberPotential c)
    (max (-10) (min 10 (z 0 - c 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) z := by
  let p := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have h := (huberScalar_deriv (z 0 - c 0)).comp_hasFDerivAt z (p.hasFDerivAt.sub_const (c 0))
  exact h

private lemma huber_gradient (c z : E) :
    gradient (huberPotential c) z 0 = max (-10) (min 10 (z 0 - c 0)) := by
  have h := congrArg (fun f : E →L[ℝ] ℝ ↦ f (EuclideanSpace.single 0 (1 : ℝ)))
    (huber_fderiv c z).fderiv
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right] at h
  simpa [EuclideanSpace.single, PiLp.single_apply] using h

private lemma huber_convex (c : E) : ConvexOn ℝ univ (huberPotential c) := by
  have hc : ConvexOn ℝ univ huberScalar := by
    apply Monotone.convexOn_univ_of_deriv (fun t ↦ (huberScalar_deriv t).differentiableAt)
    intro x y hxy
    rw [(huberScalar_deriv x).deriv, (huberScalar_deriv y).deriv]
    gcongr
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  change huberScalar (a * x 0 + b * y 0 - c 0) ≤ _
  rw [show a * x 0 + b * y 0 - c 0 = a * (x 0 - c 0) + b * (y 0 - c 0) by
    linarith only [congrArg (fun z : ℝ ↦ z * c 0) hab]]
  exact hc.2 (mem_univ (x 0 - c 0)) (mem_univ (y 0 - c 0)) ha hb hab

private lemma huber_norm (z : E) : ‖z‖ = |z 0| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]

private lemma huber_lip (c : E) : LipschitzWith 1 (gradient (huberPotential c)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := ((LipschitzWith.id.const_min 10).const_max (-10)).dist_le_mul
    (x 0 - c 0) (y 0 - c 0)
  simp only [dist_eq_norm, huber_norm, PiLp.sub_apply, huber_gradient]
  simpa only [dist_eq_norm, Real.norm_eq_abs, id_eq, sub_sub_sub_cancel_right] using h

/-- Exact core values. -/
theorem huber_core (c z : E) (hz : |z 0 - c 0| ≤ 10) :
    huberPotential c z = (z 0 - c 0) ^ 2 / 2 := ite_eq_left hz

/-- Both tails are exactly affine outside the quadratic core. -/
theorem huber_tail (c z : E) (hz : 10 ≤ |z 0 - c 0|) :
    huberPotential c z = 10 * |z 0 - c 0| - 50 := by
  unfold huberPotential huberScalar
  split_ifs with h
  · rw [← sq_abs (z 0 - c 0), le_antisymm h hz]
    norm_num
  · rfl

private lemma huber_lower (c z : E) : 10 * ‖z - c‖ - 50 ≤ huberPotential c z := by
  rw [huber_norm, PiLp.sub_apply]
  rcases le_total 10 |z 0 - c 0| with h | h
  · exact (huber_tail c z h).ge
  rw [huber_core c z h, ← sq_abs (z 0 - c 0)]
  linarith only [sq_nonneg (|z 0 - c 0| - 10)]

private lemma huber_partition (c : E) : gibbsPartition (huberPotential c) ≠ ⊤ := by
  have ht : Integrable (fun z : E ↦ Real.exp (-(10 : ℝ) * ‖z‖)) volume := by
    apply (integrable_fun_norm_addHaar (volume : Measure E)
      (f := fun r ↦ Real.exp (-10 * r))).mpr
    simpa only [smul_eq_mul, Real.rpow_natCast, Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow
        (s := ((finrank ℝ E - 1 : ℕ) : ℝ)) (p := 1)
        (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)) zero_lt_one
        (by norm_num : (0 : ℝ) < 10))
  have hd : Differentiable ℝ (huberPotential c) := fun z ↦ (huber_fderiv c z).differentiableAt
  have hi : Integrable (fun z ↦ Real.exp (-huberPotential c z)) volume := by
    apply ((ht.comp_sub_right c).const_mul (Real.exp 50)).mono'
      (Real.continuous_exp.comp hd.continuous.neg).aestronglyMeasurable
    filter_upwards with z
    change ‖Real.exp (-huberPotential c z)‖ ≤ Real.exp 50 * Real.exp (-10 * ‖z - c‖)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [huber_lower c z])
  exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mp
    hi.hasFiniteIntegral).ne

/-- The Huber target satisfies A1 with unit smoothness. -/
theorem huber_data (c : E) :
    A1 (huberPotential c) ∧ LipschitzWith 1 (gradient (huberPotential c)) ∧
    IsMinOn (huberPotential c) univ c ∧ ∀ z : E,
      gradient (huberPotential c) z 0 = max (-10) (min 10 (z 0 - c 0)) := by
  refine ⟨⟨huber_convex c, fun z ↦ (huber_fderiv c z).differentiableAt,
      ⟨1, by norm_num, huber_lip c⟩, huber_partition c⟩, huber_lip c, ?_, huber_gradient c⟩
  intro z _
  change huberPotential c c ≤ huberPotential c z
  rw [huber_core c c (by simp), sub_self]
  rcases le_total 10 |z 0 - c 0| with h | h
  · rw [huber_tail c z h]
    linarith
  rw [huber_core c z h]
  linarith only [sq_nonneg (z 0 - c 0)]

/-- Every positive modulus fails as the gradient is constant on the positive tail. -/
theorem huber_not_stronglyConvex (c : E) {m : ℝ} (hm : 0 < m) :
    ¬ StrongConvexOn univ m (huberPotential c) := by
  intro hc
  let x := c + EuclideanSpace.single 0 (11 : ℝ)
  let y := c + EuclideanSpace.single 0 (12 : ℝ)
  have hx : x 0 - c 0 = 11 := by simp [x, EuclideanSpace.single]
  have hy : y 0 - c 0 = 12 := by simp [y, EuclideanSpace.single]
  have hp := strong_first_order (huber_data c).1.2.1 hc x y
  rw [huber_tail c y (by rw [hy]; norm_num), huber_tail c x (by rw [hx]; norm_num),
    PiLp.inner_apply, Fin.sum_univ_one, Real.inner_apply, huber_gradient, huber_norm,
    PiLp.sub_apply, hx, hy, show y 0 - x 0 = 1 by linarith only [hx, hy]] at hp
  norm_num at hp
  linarith

end ULA.Convex
