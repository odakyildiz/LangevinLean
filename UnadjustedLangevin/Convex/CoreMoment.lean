import UnadjustedLangevin.Convex.OrbitResidual
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

set_option linter.style.header false

/-! # A comparison that still works with linear tails

The moment argument is one-dimensional. Each side of the target is
treated separately, without requiring symmetry of either tail.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

local notation "E" => EuclideanSpace ℝ (Fin 1)

/-- Inside radius ten the gradient is exactly the displacement. Outside
the interval it lies anywhere between the clipped and linear gradients. -/
def UnitCore (U : E → ℝ) (c : E) : Prop :=
  ∀ z, min (z 0 - c 0) 10 ≤ gradient U z 0 ∧ gradient U z 0 ≤ max (z 0 - c 0) (-10)

theorem unit_norm_eq (z : E) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

/-- Convexity and a one-Lipschitz gradient extend a local test to both tails. -/
theorem unitCore_of_local {U : E → ℝ} {c : E}
    (hc : ConvexOn ℝ univ U) (hd : Differentiable ℝ U)
    (hl : LipschitzWith 1 (gradient U))
    (he : ∀ z : E, ‖z - c‖ ≤ 10 → gradient U z = z - c) : UnitCore U c := by
  have hmono (x y : E) (hxy : x 0 ≤ y 0) :
      gradient U x 0 ≤ gradient U y 0 ∧ gradient U y 0 - gradient U x 0 ≤ y 0 - x 0 := by
    have h := convex_gradient_cocoercive U 1 hc hd hl y x
    simp only [NNReal.coe_one, one_mul, unit_norm_eq, PiLp.sub_apply, sq_abs,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, star_trivial] at h
    constructor
    · by_contra! hk
      nlinarith only [h, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy)
        (sub_nonpos.mpr hk.le), sq_pos_of_ne_zero (sub_ne_zero.mpr hk.ne')]
    · by_contra! hk
      nlinarith only [h, mul_lt_mul_of_pos_left hk ((sub_nonneg.mpr hxy).trans_lt hk)]
  have hp (v : ℝ) (hv : |v| ≤ 10) :
      gradient U (c + EuclideanSpace.single 0 v) 0 = v := by
    have h0 : (EuclideanSpace.single (0 : Fin 1) v : E) 0 = v := by simp
    rw [he, add_sub_cancel_left, h0]
    rw [add_sub_cancel_left, unit_norm_eq, h0]
    exact hv
  intro z
  by_cases hz : ‖z - c‖ ≤ 10
  · rw [he z hz]
    exact ⟨min_le_left _ _, le_max_left _ _⟩
  rw [unit_norm_eq, PiLp.sub_apply, abs_le] at hz
  have hh (v : ℝ) : (c + EuclideanSpace.single 0 v : E) 0 = c 0 + v := by simp
  rcases lt_or_ge (z 0 - c 0) (-10) with h | h
  · obtain ⟨h₁,h₂⟩ := hmono z (c + EuclideanSpace.single 0 (-10)) (by rw [hh]; linarith)
    rw [hp _ (by norm_num)] at h₁ h₂
    rw [hh] at h₂
    exact ⟨(min_le_left _ _).trans (by linarith), h₁.trans (le_max_right _ _)⟩
  · have hu : 10 < z 0 - c 0 := lt_of_not_ge fun hv ↦ hz ⟨h, hv⟩
    obtain ⟨h₁,h₂⟩ := hmono (c + EuclideanSpace.single 0 10) z (by rw [hh]; linarith)
    rw [hp _ (by norm_num)] at h₁ h₂
    rw [hh] at h₂
    exact ⟨(min_le_right _ _).trans h₁, le_max_of_le_left (by linarith)⟩

private lemma unit_exp_drift {t g h : ℝ} (hh : 0 < h) (hh' : h ≤ 3 / 4)
    (hg : min t 10 ≤ g) :
    Real.exp (5 * (t - h * g) + 25 * h) ≤
      (1 - h) * Real.exp (5 * t) + h * Real.exp 25 := by
  rcases le_or_gt t 10 with ht | ht
  · rw [min_eq_left ht] at hg
    have hv := convexOn_exp.2 (Set.mem_univ (5 * t)) (Set.mem_univ 25)
      (show 0 ≤ 1 - h by linarith) hh.le (by ring)
    simp only [smul_eq_mul] at hv
    exact (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hg hh.le])).trans hv
  · rw [min_eq_right ht.le] at hg
    have hb : Real.exp (-(25*h)) ≤ 1 - h := by
      rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
      have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (25*h))
        (show 0 ≤ 1-h by linarith)
      linarith only [h₁, mul_le_mul_of_nonneg_left hh' hh.le, hh]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hh.le (Real.exp_pos _).le))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hg hh.le]

private lemma unit_exp_integral (a b : ℝ) :
    (∫⁻ ξ : E, ENNReal.ofReal (Real.exp (a + b * ξ 0)) ∂stdGaussian E) =
      ENNReal.ofReal (Real.exp (a + b ^ 2 / 2)) := by
  have hmap : (stdGaussian E).map (fun ξ : E ↦ ξ 0) = gaussianReal 0 1 := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    exact (measurePreserving_eval (μ := fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq
  have ht : Integrable (fun t : ℝ ↦ Real.exp (a + b*t)) (gaussianReal 0 1) := by
    simp_rw [Real.exp_add]
    exact (integrable_exp_mul_gaussianReal b).const_mul _
  have hi : (∫ t : ℝ, Real.exp (a+b*t) ∂gaussianReal 0 1) = Real.exp (a + b ^ 2 / 2) := by
    simp_rw [Real.exp_add]
    rw [integral_const_mul]
    congr 1
    change mgf (fun t : ℝ ↦ t) (gaussianReal 0 1) b = _
    simp [mgf_fun_id_gaussianReal]
  rw [← hi, ofReal_integral_eq_lintegral_ofReal ht (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← hmap, lintegral_map (by fun_prop) (by fun_prop)]

/-- Even when the tails have constant slope, the two exponential moments
of the actual chain stay below exp(25) uniformly in time. -/
theorem UnitCore.moment {U : E → ℝ} {c x : E} (hc : UnitCore U c)
    {L : ℝ≥0} (hl : LipschitzWith L (gradient U)) (hx : ‖x - c‖ ≤ 5)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 3 / 4)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (n : ℕ) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (5 * (s * (z 0 - c 0))))
      ∂((ulaLawStep U h)^[n] (Measure.dirac x))) ≤ ENNReal.ofReal (Real.exp 25) := by
  let V (z : E) := Real.exp (5 * (s * (z 0 - c 0)))
  refine ulaLawStep_iterate_radial_moment_le U L hl h V (by unfold V; fun_prop)
    (fun _ ↦ (Real.exp_pos _).le) (1-h) (h * Real.exp 25) (Real.exp 25)
    (by linarith) (by positivity) (by positivity) (by linarith) ?_ _ ?_ n
  · intro z
    have hg : min (s * (z 0 - c 0)) 10 ≤ s * gradient U z 0 := by
      rcases hs with rfl | rfl
      · simpa using (hc z).1
      · rw [neg_one_mul, neg_one_mul]
        have hb := (hc z).2
        rcases le_total (z 0 - c 0) (-10) with h | h
        · rw [max_eq_right h] at hb
          exact (min_le_right _ _).trans (by linarith)
        · rw [max_eq_left h] at hb
          exact (min_le_left _ _).trans (by linarith)
    have h₀ := unit_exp_drift hh hh' hg
    let a := 5 * (s * (z 0 - c 0) - h * (s * gradient U z 0))
    let b := 5 * s * Real.sqrt (2*h)
    have he (ξ : E) : V (malaProposal U h z ξ) = Real.exp (a + b * ξ 0) := by
      unfold V malaProposal a b
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      congr 1
      ring
    have hb : b ^ 2 / 2 = 25 * h := by
      unfold b
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      rcases hs with rfl | rfl <;> ring
    simp_rw [he]
    rw [unit_exp_integral, hb]
    exact ENNReal.ofReal_le_ofReal h₀
  · rw [lintegral_dirac]
    apply ENNReal.ofReal_le_ofReal
    unfold V
    rw [Real.exp_le_exp]
    rw [unit_norm_eq, PiLp.sub_apply, abs_le] at hx
    rcases hs with rfl | rfl <;> linarith

end ULA.Convex
