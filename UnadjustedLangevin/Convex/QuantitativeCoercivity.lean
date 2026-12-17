import UnadjustedLangevin.Convex.Coercivity
import UnadjustedLangevin.Analysis.Smooth
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

set_option linter.style.header false

/-!
# Quantitative coercivity for convex Gibbs potentials

The smooth upper model supplies a ball in the unit sublevel set. Any
point in the same sublevel yields disjoint translated copies of a smaller
ball, so the normalized partition bounds its distance to the minimizer.
-/

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal Nat NNReal

namespace ULA.Convex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- The partition function after subtracting the value at the chosen center. -/
def convexNormalizedPartition (U : H → ℝ) (center : H) : ℝ :=
  Real.exp (U center) * (gibbsPartition U).toReal

/-- Shifting the potential multiplies its partition by the corresponding
exponential factor, already at the extended-valued integral level. -/
theorem convex_shifted_partition_eq (U : H → ℝ) (hU : Continuous U) (center : H) :
    gibbsPartition (fun x ↦ U x - U center) =
      ENNReal.ofReal (Real.exp (U center)) * gibbsPartition U := by
  unfold gibbsPartition
  have hMeas : Measurable (gibbsWeight U) :=
    (Real.continuous_exp.comp hU.neg).measurable.ennreal_ofReal
  rw [← lintegral_const_mul _ hMeas]
  congr 1
  ext x
  unfold gibbsWeight
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

/-- The radius enclosing the unit sublevel, from packing equal balls.
The denominator is the volume of a ball of radius \(\sqrt{2/L}/2\). -/
def convexCoercivityRadius (U : H → ℝ) (L : ℝ≥0) (center : H) : ℝ :=
  let r := Real.sqrt (2 / (L : ℝ))
  1 + 2 * r * Real.exp 1 * convexNormalizedPartition U center /
    (volume : Measure H).real (ball 0 (r / 2))

/-- The reciprocal of the explicit enclosing radius is a linear growth rate. -/
def convexCoercivityRate (U : H → ℝ) (L : ℝ≥0) (center : H) : ℝ :=
  (convexCoercivityRadius U L center)⁻¹

/-- In positive dimension, the ball volume in the radius formula is the
usual radial power times the dimension-dependent unit ball volume. -/
theorem convexCoercivity_ballVolume [Nontrivial H] (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure H).real (ball 0 r) =
      r ^ Module.finrank ℝ H *
        (Real.sqrt Real.pi ^ Module.finrank ℝ H /
          Real.Gamma ((Module.finrank ℝ H : ℝ) / 2 + 1)) := by
  rw [measureReal_def, InnerProductSpace.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal]
  positivity

/-- Translates of a ball of half the given radius bound the extent of a convex set. -/
theorem convex_packing_radius {s : Set H} (hConvex : Convex ℝ s)
    {center x : H} {r : ℝ} (hr : 0 < r) (hBall : ball center r ⊆ s)
    (hFinite : volume s ≠ ⊤) (hx : x ∈ s) :
    ‖x - center‖ < 1 + 2 * r * (volume : Measure H).real s /
      (volume : Measure H).real (ball 0 (r / 2)) := by
  by_cases hzero : x = center
  · subst x
    simp only [sub_self, norm_zero]
    positivity
  have hnorm : 0 < ‖x - center‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzero)
  let N := ⌊‖x - center‖ / (2 * r)⌋₊ + 1
  let t (i : ℕ) : ℝ := (i : ℝ) * (r / ‖x - center‖)
  let c (i : ℕ) : H := center + t i • (x - center)
  let balls (i : ℕ) : Set H := ball (c i) (r / 2)
  have ht₀ (i : ℕ) : 0 ≤ t i := by dsimp [t]; positivity
  have ht₁ (i : ℕ) (hi : i ∈ Finset.range N) : t i ≤ 1 / 2 := by
    have hle : i ≤ ⌊‖x - center‖ / (2 * r)⌋₊ :=
      Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hle' : (i : ℝ) ≤ ‖x - center‖ / (2 * r) :=
      (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
    have hProd := (le_div_iff₀ (by positivity : 0 < 2 * r)).mp hle'
    dsimp [t]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hnorm).mpr (by nlinarith only [hProd])
  have hContained (i : ℕ) (hi : i ∈ Finset.range N) : balls i ⊆ s := by
    intro y hy
    have ht : 0 < 1 - t i := by linarith [ht₁ i hi]
    let z := center + (1 - t i)⁻¹ • (y - c i)
    have hz : z ∈ ball center r := by
      have hNear : ‖y - c i‖ < r / 2 := by
        simpa only [dist_eq_norm] using (mem_ball.mp hy)
      rw [mem_ball, dist_eq_norm]
      have hzEq : z - center = (1 - t i)⁻¹ • (y - c i) := by
        dsimp [z]
        abel
      rw [hzEq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_eq_div]
      exact (div_lt_iff₀ ht).mpr (hNear.trans_le (by
        nlinarith only [mul_le_mul_of_nonneg_left (ht₁ i hi) hr.le]))
    have hChord := hConvex hx (hBall hz) (ht₀ i) ht.le (by ring : t i + (1 - t i) = 1)
    have hSum : t i • x + (1 - t i) • z = y := by
      dsimp only [z, c]
      rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, smul_sub, sub_smul, one_smul]
      abel
    exact hSum ▸ hChord
  have hDistance (i j : ℕ) (hij : i < j) : r ≤ dist (c j) (c i) := by
    have hgap : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    have hcoef : 0 ≤ t j - t i := by
      dsimp [t]
      rw [← sub_mul]
      exact mul_nonneg (by linarith) (by positivity)
    rw [dist_eq_norm, show c j - c i = (t j - t i) • (x - center) by
      dsimp [c]
      rw [sub_smul]
      abel, norm_smul, Real.norm_of_nonneg hcoef]
    dsimp [t]
    rw [← sub_mul, mul_assoc, div_mul_cancel₀ r hnorm.ne']
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ (j : ℝ) - (i : ℝ) by linarith) hr.le
  have hDisjoint : (Finset.range N : Set ℕ).PairwiseDisjoint balls := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (ball_disjoint_ball (by linarith [hDistance i j h])).symm
    · exact ball_disjoint_ball (by linarith [hDistance j i h])
  have hUnion : (⋃ i ∈ Finset.range N, balls i) ⊆ s :=
    iUnion_subset fun i ↦ iUnion_subset (hContained i)
  have hPacked := measureReal_mono hUnion hFinite
  rw [measureReal_biUnion_finset hDisjoint (fun _ _ ↦ measurableSet_ball)] at hPacked
  simp only [balls, Measure.addHaar_real_ball_center, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hPacked
  have hBallVol : 0 < (volume : Measure H).real (ball 0 (r / 2)) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 (by positivity)).ne'
      measure_ball_lt_top.ne
  have hN := (le_div_iff₀ hBallVol).mpr hPacked
  have hFloor : ‖x - center‖ / (2 * r) < (N : ℝ) := by
    simpa only [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (‖x - center‖ / (2 * r))
  have hRad := (div_lt_iff₀ (by positivity : 0 < 2 * r)).mp (hFloor.trans_le hN)
  linarith only [hRad, mul_comm (2 * r) ((volume : Measure H).real s /
    (volume : Measure H).real (ball 0 (r / 2))), mul_div_assoc (2 * r)
    ((volume : Measure H).real s) ((volume : Measure H).real (ball 0 (r / 2)))]

/-- Bound the volume of a sublevel using its height above the reference point. -/
theorem convex_sublevel_volume (U : H → ℝ) (hU : Continuous U)
    (hZ : gibbsPartition U ≠ ⊤) (center : H) (height : ℝ) :
    volume {x | U x ≤ U center + height} ≠ ⊤ ∧
    (volume : Measure H).real {x | U x ≤ U center + height} ≤
      Real.exp height * convexNormalizedPartition U center := by
  let s := {x | U x ≤ U center + height}
  let F (x : H) := U x - U center
  have hSet : MeasurableSet s := (isClosed_le hU continuous_const).measurableSet
  have hFMeas : Measurable (gibbsWeight F) := by
    unfold gibbsWeight F
    fun_prop
  have hMass : volume s ≤ ENNReal.ofReal (Real.exp height) * gibbsPartition F := by
    calc
      _ = ∫⁻ _ in s, (1 : ℝ≥0∞) ∂volume := by
        rw [lintegral_const, Measure.restrict_apply_univ, one_mul]
      _ ≤ ∫⁻ x in s, ENNReal.ofReal (Real.exp height) * gibbsWeight F x ∂volume := by
        apply setLIntegral_mono' hSet
        intro x hx
        change U x ≤ U center + height at hx
        unfold gibbsWeight F
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
      _ ≤ _ := (setLIntegral_le_lintegral _ _).trans_eq (lintegral_const_mul _ hFMeas)
  have hPart : gibbsPartition F ≠ ⊤ := by
    rw [convex_shifted_partition_eq U hU center]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ
  have hFinite := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPart) hMass
  refine ⟨hFinite, ?_⟩
  have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPart) hMass
  rwa [convex_shifted_partition_eq U hU center, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hReal

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
/-- An enclosing radius for the unit sublevel gives a linear lower bound. -/
theorem convex_coercivity_of_sublevel_radius (U : H → ℝ) (hConvex : ConvexOn ℝ univ U)
    (x₀ : H) (hMin : IsMinOn U univ x₀) (R : ℝ) (hR : 0 < R)
    (hRadius : ∀ x, U x ≤ U x₀ + 1 → ‖x - x₀‖ < R) :
    ∀ x, R⁻¹ * ‖x - x₀‖ - 1 ≤ U x - U x₀ := by
  intro x
  by_cases hx : R ≤ ‖x - x₀‖
  · have hnorm := hR.trans_le hx
    let t := R / ‖x - x₀‖
    have ht : 0 < t := div_pos hR hnorm
    have ht₁ : t ≤ 1 := (div_le_one hnorm).mpr hx
    let y := (1 - t) • x₀ + t • x
    have hy : ‖y - x₀‖ = R := by
      rw [show y - x₀ = t • (x - x₀) by
        dsimp only [y]
        rw [sub_smul, one_smul, smul_sub]
        abel, norm_smul, Real.norm_of_nonneg ht.le, div_mul_cancel₀ _ hnorm.ne']
    have hAbove : U x₀ + 1 < U y := lt_of_not_ge fun h ↦
      (lt_irrefl R) (hy ▸ hRadius y h)
    have hChord := hConvex.2 (mem_univ x₀) (mem_univ x) (sub_nonneg.mpr ht₁) ht.le
      (sub_add_cancel 1 t)
    change U y ≤ (1 - t) * U x₀ + t * U x at hChord
    have hSlope : 1 ≤ t * (U x - U x₀) := by linarith only [hAbove, hChord]
    have hScale : R⁻¹ * ‖x - x₀‖ ≤ U x - U x₀ := by
      rw [inv_mul_eq_div]
      have htEq : ‖x - x₀‖ / R = 1 / t := by dsimp [t]; field_simp
      rw [htEq]
      exact (div_le_iff₀ ht).mpr (by rwa [mul_comm])
    linarith only [hScale]
  · have hScale : R⁻¹ * ‖x - x₀‖ ≤ 1 := by
      rw [inv_mul_eq_div]
      exact (div_le_one hR).mpr (not_le.mp hx).le
    have hMinx : U x₀ ≤ U x := hMin (mem_univ x)
    linarith only [hScale, hMinx]

/-- The explicit positive linear rate for a convex, smooth, normalizable
target, centered at any minimizer. -/
theorem convex_gibbs_quantitative_coercivity (U : H → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hU : Differentiable ℝ U) (hConvex : ConvexOn ℝ univ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (x₀ : H) (hMin : IsMinOn U univ x₀) :
    0 < convexCoercivityRate U L x₀ ∧
      ∀ x, convexCoercivityRate U L x₀ * ‖x - x₀‖ - 1 ≤ U x - U x₀ := by
  let r := Real.sqrt (2 / (L : ℝ))
  let R := convexCoercivityRadius U L x₀
  let s := {x | U x ≤ U x₀ + 1}
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 < R := by dsimp [R, convexCoercivityRadius, convexNormalizedPartition]; positivity
  have hCrit : gradient U x₀ = 0 := by
    rw [gradient, hMin.isLocalMin Filter.univ_mem |>.fderiv_eq_zero, map_zero]
  have hBall : ball x₀ r ⊆ s := by
    intro x hx
    change U x ≤ U x₀ + 1
    rw [mem_ball, dist_eq_norm] at hx
    have hSq : ‖x - x₀‖ ^ 2 ≤ 2 / (L : ℝ) :=
      (pow_le_pow_left₀ (norm_nonneg _) hx.le 2).trans_eq
        (Real.sq_sqrt (by positivity : 0 ≤ 2 / (L : ℝ)))
    have hUpper := Analysis.smooth_upper_bound U L hU hLip x₀ x
    rw [hCrit, inner_zero_left, add_zero] at hUpper
    have hMul := mul_le_mul_of_nonneg_left hSq hL.le
    rw [show (L : ℝ) * (2 / (L : ℝ)) = 2 by field_simp] at hMul
    linarith only [hUpper, hMul]
  obtain ⟨hFinite, hVolume⟩ := convex_sublevel_volume U hU.continuous hZ x₀ 1
  have hRadius (x : H) (hx : x ∈ s) : ‖x - x₀‖ < R := by
    have hs : Convex ℝ s := by simpa [s] using hConvex.convex_le (U x₀ + 1)
    refine (convex_packing_radius hs hr hBall hFinite hx).trans_le ?_
    dsimp only [R, convexCoercivityRadius]
    have hMul := mul_le_mul_of_nonneg_left hVolume (show 0 ≤ 2 * r by positivity)
    have hDiv := div_le_div_of_nonneg_right hMul
      (show 0 ≤ (volume : Measure H).real (ball 0 (r / 2)) from ENNReal.toReal_nonneg)
    simpa only [mul_assoc] using add_le_add_right hDiv 1
  exact ⟨inv_pos.mpr hR, convex_coercivity_of_sublevel_radius U hConvex x₀ hMin R hR hRadius⟩

end ULA.Convex
