import UnadjustedLangevin.Convex.QuantitativeCoercivity
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

set_option linter.style.header false

/-! # A single exponential bound for the radius of a convex Gibbs sublevel

Pack balls in the sublevel at height d. Its inscribed ball has radius proportional
to √d, cancelling the dimension dependence of the volume of the unit ball.
The unit sublevel is contained in this larger sublevel. -/

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ULA.Convex

local notation:max "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Log convexity at the midpoint of 1 and d+1 gives Γ(1+d/2)² ≤ d!. -/
private theorem singleExp_gamma (d : ℕ) :
    Real.Gamma ((d : ℝ) / 2 + 1) ≤ Real.sqrt (d : ℝ) ^ d := by
  have hmid := Real.convexOn_log_Gamma.2 (show (1 : ℝ) ∈ Ioi 0 by simp)
    (show (d : ℝ) + 1 ∈ Ioi 0 by rw [mem_Ioi]; positivity)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul, Function.comp_apply, Real.Gamma_one,
    Real.log_one, Real.Gamma_nat_eq_factorial] at hmid
  rw [show (1 : ℝ) / 2 * 1 + 1 / 2 * ((d : ℝ) + 1) = (d : ℝ) / 2 + 1 by ring] at hmid
  have hΓ := Real.Gamma_pos_of_pos (show 0 < (d : ℝ) / 2 + 1 by positivity)
  have hfac : 0 < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hsq : Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 ≤ (d.factorial : ℝ) := by
    apply (Real.log_le_log_iff (by positivity) hfac).mp
    rw [Real.log_pow]
    norm_num
    linarith only [hmid]
  apply (sq_le_sq₀ hΓ.le (by positivity)).mp
  rw [← pow_mul, Nat.mul_comm d 2, pow_mul, Real.sq_sqrt (by positivity)]
  exact hsq.trans (by exact_mod_cast Nat.factorial_le_pow d)

/-- The reciprocal volume of the packing ball costs only a fixed power per dimension. -/
private theorem singleExp_inv_volume (d : ℕ) [NeZero d] (q : ℝ) (hq : 0 < q) :
    ((volume : Measure (E d)).real (ball 0 (q * Real.sqrt d / 2)))⁻¹ ≤
      (max 1 (2 / q)) ^ d := by
  have hπ : 1 ≤ Real.sqrt Real.pi := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  have hΓ := Real.Gamma_pos_of_pos (show 0 < (d : ℝ) / 2 + 1 by positivity)
  rw [show q * Real.sqrt d / 2 = q / 2 * Real.sqrt d by ring,
    convexCoercivity_ballVolume _ (by positivity), finrank_euclideanSpace_fin,
    mul_pow, mul_assoc, mul_inv, ← inv_pow, inv_div]
  have hx : 1 ≤ Real.sqrt (d : ℝ) ^ d *
      (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := by
    rw [← mul_div_assoc, one_le_div hΓ]
    exact (singleExp_gamma d).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hπ))
  exact (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hx)).trans
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) d)

/-- A scale depending only on smoothness and the centered partition bound. -/
def convexUlaSingleExpBase (L : ℝ≥0) (J : ℝ) : ℝ :=
  let q := Real.sqrt (2 / (L : ℝ))
  max (max 10000 J) (max (L : ℝ) (2 * (1 + 2 * q) * Real.exp 1 * J * max 1 (2 / q)))

private theorem singleExp_packing_bound (d : ℕ) [NeZero d] {q J V w : ℝ}
    (hq : 0 < q) (hJ : 1 ≤ J) (hV : 0 ≤ V) (hvol : V ≤ Real.exp (d : ℝ) * J ^ d)
    (hw : 0 ≤ w) (hinv : w⁻¹ ≤ (max 1 (2 / q)) ^ d) :
    1 + 2 * (q * Real.sqrt d) * V / w ≤
      (2 * (1 + 2 * q) * Real.exp 1 * J * max 1 (2 / q)) ^ d := by
  let A := max 1 (2 / q)
  let T := 2 * Real.exp 1 * J * A
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp (by norm_num))) hJ)
    (le_max_left _ _)
  have hs : Real.sqrt (d : ℝ) ≤ (2 : ℝ) ^ d := by
    have hd : 1 ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
    have hsd : Real.sqrt d ≤ (d : ℝ) :=
      (Real.sqrt_le_left (by positivity)).mpr (le_self_pow₀ hd (by decide))
    exact hsd.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le)
  have ht : Real.sqrt (d : ℝ) * V * w⁻¹ ≤ T ^ d := by
    unfold T A
    rw [mul_pow, mul_pow, mul_pow, Real.exp_one_pow, mul_assoc ((2 : ℝ) ^ d)]
    exact mul_le_mul (mul_le_mul hs hvol hV (by positivity)) hinv (by positivity) (by positivity)
  calc
    _ = 1 + 2 * q * (Real.sqrt (d : ℝ) * V * w⁻¹) := by rw [div_eq_mul_inv]; ring
    _ ≤ T ^ d + 2 * q * T ^ d :=
      add_le_add (one_le_pow₀ hT) (mul_le_mul_of_nonneg_left ht (by positivity))
    _ = (1 + 2 * q) * T ^ d := by rw [add_mul, one_mul]
    _ ≤ (1 + 2 * q) ^ d * T ^ d := mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by linarith : 1 ≤ 1 + 2 * q) (NeZero.ne d)) (by positivity)
    _ = _ := by rw [← mul_pow]; unfold T A; ring

/-- A single exponential controls the unit sublevel radius and thus the reciprocal
coercivity rate, uniformly over dimensions at fixed L and centered partition scale J. -/
theorem convex_single_exp_radius (L : ℝ≥0) (hL : 0 < (L : ℝ)) (J : ℝ) (hJ : 1 ≤ J) :
    let K := convexUlaSingleExpBase L J
    10000 ≤ K ∧ J ≤ K ∧ (L : ℝ) ≤ K ∧
      ∀ (d : ℕ) [NeZero d] (U : E d → ℝ) (x₀ : E d),
      ConvexOn ℝ univ U → Differentiable ℝ U → LipschitzWith L (gradient U) →
      gibbsPartition U ≠ ⊤ → IsMinOn U univ x₀ → convexNormalizedPartition U x₀ ≤ J ^ d →
      ∀ x, (K ^ d)⁻¹ * ‖x - x₀‖ - 1 ≤ U x - U x₀ := by
  intro K
  have hK : 10000 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨hK, (le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro d hd U x₀ hconv hU hLip hZ hmin hpart
  let q := Real.sqrt (2 / (L : ℝ))
  let r := q * Real.sqrt (d : ℝ)
  let S := {x | U x ≤ U x₀ + (d : ℝ)}
  have hd₁ : 1 ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  have hd₀ : 0 < (d : ℝ) := zero_lt_one.trans_le hd₁
  have hq : 0 < q := by unfold q; positivity
  have hr : 0 < r := by unfold r; positivity
  have hball : ball x₀ r ⊆ S := by
    intro x hx
    change U x ≤ U x₀ + (d : ℝ)
    rw [mem_ball, dist_eq_norm] at hx
    have hs : ‖x - x₀‖ ^ 2 ≤ (2 / (L : ℝ)) * d := by
      apply (pow_le_pow_left₀ (norm_nonneg _) hx.le 2).trans_eq
      unfold r q
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hcrit : gradient U x₀ = 0 := by
      rw [gradient, hmin.isLocalMin Filter.univ_mem |>.fderiv_eq_zero, map_zero]
    have hupper := Analysis.smooth_upper_bound U L hU hLip x₀ x
    rw [hcrit, inner_zero_left, add_zero] at hupper
    have hmul := mul_le_mul_of_nonneg_left hs hL.le
    rw [← mul_assoc, show (L : ℝ) * (2 / (L : ℝ)) = 2 by field_simp] at hmul
    linarith only [hupper, hmul]
  obtain ⟨hfin, hvol⟩ := convex_sublevel_volume U hU.continuous hZ x₀ (d : ℝ)
  have hvol' : (volume : Measure (E d)).real S ≤ Real.exp (d : ℝ) * J ^ d :=
    hvol.trans (mul_le_mul_of_nonneg_left hpart (Real.exp_nonneg _))
  have hc : Convex ℝ S := by simpa [S] using hconv.convex_le (U x₀ + (d : ℝ))
  have hK' : 0 < K := by linarith only [hK]
  apply convex_coercivity_of_sublevel_radius U hconv x₀ hmin (K ^ d) (by positivity)
  intro x hx
  have hxs : x ∈ S := hx.trans (add_le_add_right hd₁ (U x₀))
  refine (convex_packing_radius hc hr hball hfin hxs).trans_le ?_
  refine (singleExp_packing_bound d hq hJ measureReal_nonneg hvol'
    measureReal_nonneg (singleExp_inv_volume d q hq)).trans ?_
  exact pow_le_pow_left₀ (by positivity)
    ((le_max_right _ _).trans (le_max_right _ _)) d

end ULA.Convex
