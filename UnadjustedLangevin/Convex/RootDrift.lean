import UnadjustedLangevin.Convex.BlockMoments

set_option linter.style.header false

/-! # Exponential drift with the Euler dissipation retained -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

/-- Radial exponent before taking a fractional power of the weight. -/
def rootExponent (η : ℝ) : ℝ := η / 6

/-- Drift rate for the original weight. -/
def rootRate (η : ℝ) : ℝ := rootExponent η * η / 10

/-- Radius beyond which the negative radial drift dominates the Gaussian increment. -/
def rootRadius (d : ℕ) (η b : ℝ) : ℝ := max 2 ((3 * b + 8 * (d : ℝ)) / η)

/-- Simultaneous ceiling for the Gaussian and deterministic parts of the step. -/
def rootMaxStep (L : ℝ≥0) (η : ℝ) : ℝ :=
  min (1 / 2) (min (1 / (4 * rootExponent η)) (1 / (4 * (L : ℝ))))

/-- Additive drift per unit time. -/
def rootIncrement (d : ℕ) (η b H : ℝ) : ℝ :=
  let u := rootExponent η
  let M := 2 * u ^ 2 + 2 * u * (d : ℝ)
  (M * Real.exp (H * M) + rootRate η) *
    Real.exp (u * Real.sqrt (1 + rootRadius d η b ^ 2))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma root_euler_radius (z g : H) (L h : ℝ) (hh : 0 < h) (hstep : h * L ≤ 1 / 4)
    (hgrad : ‖g‖ ≤ L * ‖z‖) (hcoco : ‖g‖ ^ 2 ≤ L * inner ℝ g z)
    (hq : 0 ≤ inner ℝ g z) :
    let y := z - h • g
    3 * harrisRadius z ≤ 4 * harrisRadius y ∧ harrisRadius y ≤ harrisRadius z ∧
    7 / 8 * h * inner ℝ g z ≤ (harrisRadius z - harrisRadius y) * harrisRadius z := by
  intro y
  have hsq (v : H) : harrisRadius v ^ 2 = 1 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hysq : ‖y‖ ^ 2 ≤ ‖z‖ ^ 2 - 7 / 4 * h * inner ℝ g z := by
    unfold y
    rw [norm_sub_sq_real, real_inner_smul_right, ← real_inner_comm z g, norm_smul,
      Real.norm_eq_abs, abs_of_pos hh, mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hcoco (sq_nonneg h),
      mul_le_mul_of_nonneg_right hstep (mul_nonneg hh.le hq)]
  have hyle : harrisRadius y ≤ harrisRadius z := by
    apply Real.sqrt_le_sqrt
    linarith only [hysq, mul_nonneg hh.le hq]
  refine ⟨?_, hyle, ?_⟩
  · have ht : 3 * ‖z‖ ≤ 4 * ‖y‖ := by
      have htri := norm_add_le y (h • g)
      rw [show y + h • g = z by unfold y; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hh] at htri
      linarith only [htri, mul_le_mul_of_nonneg_left hgrad hh.le,
        mul_le_mul_of_nonneg_right hstep (norm_nonneg z)]
    apply (sq_le_sq₀ (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_harrisRadius z)))
      (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_harrisRadius y)))).mp
    rw [mul_pow, mul_pow, hsq, hsq]
    linarith only [pow_le_pow_left₀ (by positivity) ht 2]
  · linarith only [hsq z, hsq y, hysq, sq_nonneg (harrisRadius z - harrisRadius y)]

omit [InnerProductSpace ℝ H] in
private lemma root_outside (z y : H) (η b h : ℝ) (d : ℕ)
    (hη : 0 < η) (hb : 0 ≤ b) (hh : 0 < h) (hz : rootRadius d η b ≤ ‖z‖)
    (hr : 3 * harrisRadius z ≤ 4 * harrisRadius y)
    (hloss : 7 / 8 * h * (η * ‖z‖ - b) ≤
      (harrisRadius z - harrisRadius y) * harrisRadius z) :
    let u := rootExponent η
    harrisLyapunov u y * Real.exp (h * (2 * u ^ 2 + 2 * u * (d : ℝ) / harrisRadius y)) ≤
      Real.exp (-rootRate η * h) * harrisLyapunov u z := by
  intro u
  have hu : 0 < u := by unfold u rootExponent; positivity
  have hrz := zero_lt_one.trans_le (one_le_harrisRadius z)
  have hry := zero_lt_one.trans_le (one_le_harrisRadius y)
  have hratio : 8 * harrisRadius z ≤ 9 * ‖z‖ := by
    have hz₂ : 2 ≤ ‖z‖ := (le_max_left _ _).trans hz
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hs : harrisRadius z ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
    rw [mul_pow, mul_pow, hs]
    linarith only [pow_le_pow_left₀ (by norm_num) hz₂ 2]
  have hscale : 3 * b + 8 * (d : ℝ) ≤ η * harrisRadius z := by
    have h : (3 * b + 8 * (d : ℝ)) / η ≤ harrisRadius z :=
      ((le_max_right _ _).trans hz).trans (norm_le_harrisRadius _)
    simpa only [mul_comm] using (div_le_iff₀ hη).mp h
  have hnoise : 2 * (d : ℝ) / harrisRadius y * harrisRadius z ≤ 8 * d / 3 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hry).mpr
    linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) d)]
  have hcoeff : (2 * u + 2 * d / harrisRadius y + η / 10) * harrisRadius z ≤
      7 / 8 * (η * ‖z‖ - b) := by
    unfold u rootExponent
    linarith only [hnoise, hscale, hb, mul_le_mul_of_nonneg_left hratio hη.le,
      mul_nonneg hη.le hrz.le]
  have hdecline : h * (2 * u + 2 * d / harrisRadius y + η / 10) ≤
      harrisRadius z - harrisRadius y := by
    apply (mul_le_mul_iff_left₀ hrz).mp
    linarith only [hloss, mul_le_mul_of_nonneg_left hcoeff hh.le]
  unfold harrisLyapunov
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change u * harrisRadius y + h * _ ≤ -(u * η / 10) * h + u * harrisRadius z
  rw [show 2 * u * (d : ℝ) / harrisRadius y = u * (2 * d / harrisRadius y) by ring]
  linarith only [mul_le_mul_of_nonneg_left hdecline hu.le]

omit [InnerProductSpace ℝ H] in
private lemma root_inside (z y : H) (u k h t R : ℝ) (d : ℕ)
    (hu : 0 < u) (hk : 0 < k) (hh : 0 < h) (ht : h ≤ t)
    (hz : ‖z‖ ≤ R) (hy : harrisRadius y ≤ harrisRadius z) :
    let M := 2 * u ^ 2 + 2 * u * (d : ℝ)
    harrisLyapunov u y * Real.exp (h * (2 * u ^ 2 + 2 * u * (d : ℝ) / harrisRadius y)) ≤
      Real.exp (-k * h) * harrisLyapunov u z +
      h * ((M * Real.exp (t * M) + k) * Real.exp (u * Real.sqrt (1 + R ^ 2))) := by
  intro M
  have hM : 0 ≤ M := by unfold M; positivity
  have hry := one_le_harrisRadius y
  have hnoise : 2 * u ^ 2 + 2 * u * (d : ℝ) / harrisRadius y ≤ M := by
    refine add_le_add le_rfl ((div_le_iff₀ (zero_lt_one.trans_le hry)).mpr ?_)
    exact le_mul_of_one_le_right (by positivity) hry
  have hV : harrisLyapunov u y ≤ harrisLyapunov u z :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hu.le)
  have hbound : harrisLyapunov u z ≤ Real.exp (u * Real.sqrt (1 + R ^ 2)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg z) hz 2))) hu.le
  have hdelta : Real.exp (h * M) - Real.exp (-k * h) ≤ h * (M * Real.exp (t * M) + k) := by
    have hdiff := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-h * M))
      (Real.exp_nonneg (h * M))
    rw [← Real.exp_add, show -h * M + h * M = 0 by ring, Real.exp_zero] at hdiff
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht hM)
    linarith only [hdiff, Real.add_one_le_exp (-k * h),
      mul_le_mul_of_nonneg_left he (mul_nonneg hh.le hM)]
  calc
    _ ≤ harrisLyapunov u z * Real.exp (h * M) :=
      mul_le_mul hV (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnoise hh.le))
        (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (-k * h) * harrisLyapunov u z +
        (Real.exp (h * M) - Real.exp (-k * h)) * harrisLyapunov u z := by ring
    _ ≤ _ := by
      rw [← mul_assoc h]
      exact add_le_add le_rfl (mul_le_mul hdelta hbound (Real.exp_nonneg _) (by positivity))

variable [CompleteSpace H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- ULA contracts the exponential radial weight up to an additive term
proportional to the step, throughout the interval of permitted steps. -/
theorem ula_root_radial_drift (U : H → ℝ) (L : ℝ≥0) (hconv : ConvexOn ℝ univ U)
    (hU : Differentiable ℝ U) (hLip : LipschitzWith L (gradient U)) (x₀ : H)
    (hmin : ∀ x, U x₀ ≤ U x) (η b : ℝ) (hη : 0 < η) (hb : 0 ≤ b)
    (htail : ∀ x, η * ‖x - x₀‖ - b ≤ U x - U x₀) :
    let k := rootRate η
    let B := rootIncrement (Module.finrank ℝ H) η b (rootMaxStep L η)
    0 < k ∧ 0 ≤ B ∧ ∀ h, 0 < h → h ≤ rootMaxStep L η → ∀ x,
      (∫⁻ ξ, ENNReal.ofReal (harrisLyapunov (rootExponent η) (malaProposal U h x ξ - x₀))
        ∂stdGaussian H) ≤
        ENNReal.ofReal (Real.exp (-k * h) * harrisLyapunov (rootExponent η) (x - x₀) + h * B) := by
  intro k B
  let d := Module.finrank ℝ H
  let u := rootExponent η
  have hu : 0 < u := by unfold u rootExponent; positivity
  have hk : 0 < k := by unfold k rootRate rootExponent; positivity
  have hB : 0 ≤ B := by unfold B rootIncrement rootRate rootExponent; positivity
  refine ⟨hk, hB, fun h hh hle x ↦ ?_⟩
  have hnoise : 4 * u * h ≤ 1 := by
    have ha : h ≤ 1 / (4 * u) := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [(le_div_iff₀ (by positivity : 0 < 4 * u)).mp ha]
  have hstep : h * (L : ℝ) ≤ 1 / 4 := by
    rcases L.coe_nonneg.eq_or_lt with hL | hL
    · rw [← hL, mul_zero]; norm_num
    have hL' : h ≤ 1 / (4 * (L : ℝ)) :=
      hle.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [(le_div_iff₀ (by positivity : 0 < 4 * (L : ℝ))).mp hL']
  let z := x - x₀
  let g := gradient U x
  let y := z - h • g
  have hcrit : gradient U x₀ = 0 := by
    have hloc : IsLocalMin U x₀ := Filter.Eventually.of_forall hmin
    rw [gradient, hloc.fderiv_eq_zero, map_zero]
  have hgrad : ‖g‖ ≤ (L : ℝ) * ‖z‖ := by
    simpa only [g, z, dist_eq_norm, hcrit, sub_zero] using hLip.dist_le_mul x x₀
  have hcoco : ‖g‖ ^ 2 ≤ (L : ℝ) * inner ℝ g z := by
    simpa only [g, z, hcrit, sub_zero] using convex_gradient_cocoercive U L hconv hU hLip x x₀
  have hfirst : U x - U x₀ ≤ inner ℝ g z := by
    have hs := ULA.convex_first_order hconv hU x x₀
    rw [show x₀ - x = -(x - x₀) by abel, map_neg, ← inner_gradient_left] at hs
    unfold g z
    linarith only [hs]
  obtain ⟨hr, hy, hloss⟩ := root_euler_radius z g L h hh hstep hgrad hcoco
    ((sub_nonneg.mpr (hmin x)).trans hfirst)
  have htranslate (ξ : H) :
      malaProposal U h x ξ - x₀ = y + Real.sqrt (2 * h) • ξ := by
    unfold malaProposal y z g
    abel
  simp_rw [htranslate]
  refine (gaussian_radial_lyapunov_le u h hu.le hh hnoise y).trans (ENNReal.ofReal_le_ofReal ?_)
  by_cases hz : rootRadius d η b ≤ ‖z‖
  · refine (root_outside z y η b h d hη hb hh hz hr ?_).trans
      (le_add_of_nonneg_right (mul_nonneg hh.le hB))
    exact (mul_le_mul_of_nonneg_left ((htail x).trans hfirst) (by positivity)).trans hloss
  · exact root_inside z y u k h _ _ d hu hk hh hle (le_of_not_ge hz) hy

end ULA.Convex
