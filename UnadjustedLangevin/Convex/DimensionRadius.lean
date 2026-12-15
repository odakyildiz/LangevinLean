import UnadjustedLangevin.Convex.IterationComplexity
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

set_option linter.style.header false

/-! # Dimension bounds for the sublevel radius and the inverse unit ball volume -/

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ULA.Convex

/-- Convexity at the midpoint of 1 and d+1 bounds the Gamma factor by d!. -/
private theorem inverse_unit_volume_bound (d : ℕ) :
    (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))⁻¹ ≤ ((d : ℝ) + 1) ^ d := by
  have hmid := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Ioi 0 by simp)
    (show (d : ℝ) + 1 ∈ Ioi 0 by rw [mem_Ioi]; positivity)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_nat_eq_factorial] at hmid
  rw [show (1 : ℝ) / 2 * 1 + 1 / 2 * ((d : ℝ) + 1) = (d : ℝ) / 2 + 1 by ring] at hmid
  have hfac : 1 ≤ (d.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos d)
  have hpi : 1 ≤ Real.sqrt Real.pi := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  rw [inv_div]
  calc
    _ ≤ Real.Gamma ((d : ℝ) / 2 + 1) :=
      div_le_self (Real.Gamma_pos_of_pos (by positivity)).le (one_le_pow₀ hpi)
    _ ≤ (d.factorial : ℝ) := by linarith
    _ ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
    _ ≤ ((d : ℝ) + 1) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d

private theorem inverse_ball_bound (d : ℕ) [NeZero d] (s : ℝ) (hs : 0 < s) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 s))⁻¹ ≤
      (max 1 s⁻¹ * ((d : ℝ) + 1)) ^ d := by
  rw [convexCoercivity_ballVolume s hs.le, finrank_euclideanSpace_fin, mul_inv,
    ← inv_pow, mul_pow]
  have hΓ := Real.Gamma_pos_of_pos (show 0 < (d : ℝ) / 2 + 1 by positivity)
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (le_max_right _ _) d)
    (inverse_unit_volume_bound d) (by positivity) (by positivity)

/-- Base for the dimension bound, computed from smoothness and the scale J. -/
def convexUlaDimensionBase (L : ℝ≥0) (J : ℝ) : ℝ :=
  let r := Real.sqrt (2 / (L : ℝ))
  max (max 10000 (L : ℝ)) ((1 + 2 * r * Real.exp 1) * (J * max 1 (r / 2)⁻¹))

/-- A common growth bound for the radius and the inverse volume entering the
minorization constant. The parameter K is independent of the dimension and target. -/
theorem convex_dimension_radius (L : ℝ≥0) (hL : 0 < (L : ℝ)) (J : ℝ) (hJ : 1 ≤ J) :
    let K := convexUlaDimensionBase L J
    10000 ≤ K ∧ J ≤ K ∧ (L : ℝ) ≤ K ∧
      ∀ (d : ℕ) [NeZero d] (U : EuclideanSpace ℝ (Fin d) → ℝ)
        (x : EuclideanSpace ℝ (Fin d)), convexNormalizedPartition U x ≤ J ^ d →
        let P := (K * ((d : ℝ) + 1)) ^ d
        convexCoercivityRadius U L x ≤ P ∧ (volume.real (closedBall x 1))⁻¹ ≤ P := by
  let r := Real.sqrt (2 / (L : ℝ))
  let c := 2 * r * Real.exp 1
  let A := max 1 (r / 2)⁻¹
  let K := max (max 10000 (L : ℝ)) ((1 + c) * (J * A))
  have hr : 0 < r := by unfold r; positivity
  have hc : 0 < c := by unfold c; positivity
  have hA : 1 ≤ A := le_max_left _ _
  have hK : 10000 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hJK : J ≤ K := by
    have t : J ≤ J * A := le_mul_of_one_le_right (by linarith) hA
    exact (t.trans (le_mul_of_one_le_left (by linarith)
      (show 1 ≤ 1 + c by linarith))).trans (le_max_right _ _)
  refine ⟨hK, hJK, (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro d hd U x hZ
  dsimp only
  constructor
  · let T := J * A * ((d : ℝ) + 1)
    have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hJ hA) (by simp)
    have hterm : convexNormalizedPartition U x /
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 (r / 2)) ≤ T ^ d := by
      rw [div_eq_mul_inv]
      unfold T
      rw [mul_assoc, mul_pow]
      exact mul_le_mul hZ (inverse_ball_bound d (r / 2) (by positivity))
        (inv_nonneg.mpr measureReal_nonneg) (by positivity)
    change 1 + c * convexNormalizedPartition U x /
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 (r / 2)) ≤ _
    rw [mul_div_assoc]
    calc
      _ ≤ T ^ d + c * T ^ d :=
        add_le_add (one_le_pow₀ hT) (mul_le_mul_of_nonneg_left hterm hc.le)
      _ = (1 + c) * T ^ d := by rw [add_mul, one_mul]
      _ ≤ (1 + c) ^ d * T ^ d := mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by linarith : 1 ≤ 1 + c) (NeZero.ne d)) (by positivity)
      _ = ((1 + c) * (J * A) * ((d : ℝ) + 1)) ^ d := by
        rw [← mul_pow, mul_assoc (1 + c) (J * A)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) d
  · have hΓ := Real.Gamma_pos_of_pos (show 0 < (d : ℝ) / 2 + 1 by positivity)
    have hvol : 0 ≤ Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by positivity
    rw [measureReal_def, InnerProductSpace.volume_closedBall, finrank_euclideanSpace_fin,
      ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal hvol]
    exact (inverse_unit_volume_bound d).trans (pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ K)) d)

end ULA.Convex
