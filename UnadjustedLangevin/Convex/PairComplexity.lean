import UnadjustedLangevin.Convex.PairSecant
import UnadjustedLangevin.Convex.PairConstants
import UnadjustedLangevin.Convex.SingleExpRadius
import UnadjustedLangevin.Convex.DimensionIteration

set_option linter.style.header false

/-! # A single logarithm in the cold-start complexity

The rate and first-order bias coefficient are uniform in the step size.
The prescribed starting point enters only through its displacement. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex
local notation:max "E" d:max => EuclideanSpace ℝ (Fin d)

def pairBias (d : ℕ) (L : ℝ≥0) (P : ℝ) : ℝ :=
  convexUlaUpperConstant L (convexUlaGradientGridCap d L)
    (convexUlaRadialExponent P⁻¹) 1 (1 - (P ^ 51)⁻¹) (convexUlaRadialMoment d L P⁻¹ 1)

def pairStep (d : ℕ) (L : ℝ≥0) (P ε : ℝ) : ℝ :=
  convexUlaAccuracyStep (convexUlaMaxStep L P⁻¹) (pairBias d L P) ε

def pairCount (P ε : ℝ) : ℕ := ⌈P ^ 111 / ε * (1 + Real.log (1 / ε))⌉₊

/-- Uniform first-order bias and geometric convergence under the explicit linear tail
estimate, followed by the complete bound on the iteration count. -/
theorem convex_ula_pair_bounds (d : ℕ) [NeZero d] (U : E d → ℝ)
    (L : ℝ≥0) (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U)
    (hU : Differentiable ℝ U) (hLip : LipschitzWith L (gradient U))
    (hZ : gibbsPartition U ≠ ⊤) (c x : E d) (hm : IsMinOn U univ c)
    (P : ℝ) (hP : 10000 ≤ P) (hLP : (L : ℝ) ≤ P) (he : Real.exp (d : ℝ) ≤ P)
    (hx : ‖x - c‖ ≤ P) (htail : ∀ y, P⁻¹ * ‖y - c‖ - 1 ≤ U y - U c) :
    let a := convexUlaRadialExponent P⁻¹
    let hmax := convexUlaMaxStep L P⁻¹
    let q := 1 - (P ^ 51)⁻¹
    let C := pairBias d L P
    let r := convexUlaDecayRate q
    let b := convexUlaLowerConstant d L a (convexUlaRadialMoment d L P⁻¹ 1)
    0 < hmax ∧ hmax = min (1/2) (1/(2*(L:ℝ))) ∧
    0 < b ∧ 0 < C ∧ C ≤ P ^ 59 ∧ 0 < r ∧ r⁻¹ ≤ P ^ 52 ∧
      ConvexUlaBounds U c a r C b hmax ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        convexUlaIterationCount hmax C r⁻¹ (C * Real.exp (a * ‖x - c‖)) ε ≤ pairCount P ε := by
  intro a hmax q C r b
  let M := convexUlaRadialMoment d L P⁻¹ 1
  have hp : 1 ≤ P := by linarith
  have hp₀ : 0 < P := by linarith
  have hη : 0 < P⁻¹ := by positivity
  have hd : (d : ℝ) ≤ P := by linarith only [he, Real.add_one_le_exp (d : ℝ)]
  have hc : IsLocalMin U c := hm.isLocalMin Filter.univ_mem
  have hcrit : gradient U c = 0 := by rw [gradient, hc.fderiv_eq_zero, map_zero]
  have hsetup := convex_gibbs_ula_explicit_block_moment_setup U L hL hconv hU hLip hZ c
    P⁻¹ 1 hcrit hη zero_le_one htail
  rw [finrank_euclideanSpace_fin] at hsetup
  obtain ⟨ha, _, _, _, hM, hhmax, hh₁, hhL, hπ, hS⟩ := hsetup
  have hM' := (convex_dimension_drift d L P⁻¹ P hη (inv_le_one_of_one_le₀ hp) hP hd he
    (inv_inv P).le).2.2.2.1
  let π : ProbabilityMeasure (E d) := ⟨gibbsMeasure U,
    isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ⟩
  have hq₀ : 0 ≤ q := sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hp))
  have hq₁ : q < 1 := sub_lt_self _ (by positivity)
  have hG := stationaryBrownianDriftConstant_le_gradient_grid_cap U L hconv hU hLip hZ
  rw [Fintype.card_fin] at hG
  have hsec := convex_ula_pair_secant U L hL hconv hU hLip c hm P hP hLP
    (by rw [finrank_euclideanSpace_fin]; exact he) htail
  have hres := convex_ula_first_order_of_weighted_data U L hL hconv hU hLip hZ c _ a 1 q M
    hmax hG hcrit ha zero_le_one hq₀ hq₁ hM hh₁ hhL hπ
    (fun h hh hle ↦ (hS h hh hle).2.1 π hπ)
    (fun h hh hle ↦ (hS h hh hle).2.2.1)
    (fun h hh hle ↦ (hS h hh hle).2.2.2) hsec
  rw [finrank_euclideanSpace_fin] at hres
  obtain ⟨hr, hC, hb, hbounds⟩ := hres
  obtain ⟨hC', hr', hmax', hcount⟩ := convex_ula_pair_constants d L P M ‖x-c‖ hP hL hLP hd
    hM hM' (norm_nonneg _) hx hC (inv_pos.mpr hr)
  exact ⟨hhmax, hmax', hb, hC, hC', hr, hr', hbounds, hcount⟩

/-- The packing estimate gives all radius conditions for synchronous contraction
and for the count, with the same P in both bounds. -/
theorem convex_ula_pair_radius (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (J : ℝ) (hJ : 1 ≤ J) (d : ℕ) [NeZero d] (U : E d → ℝ) (c x : E d)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (hm : IsMinOn U univ c) (hpart : convexNormalizedPartition U c ≤ J ^ d)
    (hx : ‖x - c‖ ≤ J ^ d) :
    let P := (convexUlaSingleExpBase L J) ^ d
    10000 ≤ P ∧ (L : ℝ) ≤ P ∧ Real.exp (d : ℝ) ≤ P ∧ ‖x - c‖ ≤ P ∧
      ∀ y, P⁻¹ * ‖y - c‖ - 1 ≤ U y - U c := by
  intro P
  obtain ⟨hK, hJK, hLK, htail⟩ := convex_single_exp_radius L hL J hJ
  have hKP := le_self_pow₀ (hJ.trans hJK) (NeZero.ne d)
  have he : Real.exp (d : ℝ) ≤ P := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith only [hK, Real.exp_one_lt_three]) d
  exact ⟨hK.trans hKP, hLK.trans hKP, he, hx.trans (pow_le_pow_left₀ (by linarith) hJK d),
    htail d U c hconv hU hLip hZ hm hpart⟩

/-- The actual partition and displacement supply the scale under A1. -/
theorem convexUlaPointScale_spec (d : ℕ) [NeZero d] (U : E d → ℝ) (x c : E d) :
    let J := convexUlaPointScale U x c
    1 ≤ J ∧ convexNormalizedPartition U c ≤ J ^ d ∧ ‖x - c‖ ≤ J ^ d := by
  intro J
  have hpow : J ^ d = max 1 (max (convexNormalizedPartition U c) ‖x - c‖) :=
    Real.rpow_inv_natCast_pow (by positivity) (NeZero.ne d)
  rw [hpow]
  exact ⟨Real.one_le_rpow (le_max_left _ _) (by positivity),
    (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩

/-- Single logarithm, uniformly over all cold starts and targets within the indicated
scale. The bound uses one gradient per update and holds for every subsequent iterate. -/
theorem convex_gibbs_ula_pair_count (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (J : ℝ) (hJ : 1 ≤ J) (d : ℕ) [NeZero d] (U : E d → ℝ) (c x : E d)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (hm : IsMinOn U univ c) (hpart : convexNormalizedPartition U c ≤ J ^ d)
    (hx : ‖x - c‖ ≤ J ^ d) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let P := (convexUlaSingleExpBase L J) ^ d
    let h := pairStep d L P ε
    0 < h ∧ h ≤ min (1 / 2) (1 / (2 * (L : ℝ))) ∧
    ∀ n ≥ pairCount P ε,
      wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        ENNReal.ofReal ε := by
  intro P h
  obtain ⟨hP, hLP, he, hxp, htail⟩ :=
    convex_ula_pair_radius L hL J hJ d U c x hconv hU hLip hZ hm hpart hx
  obtain ⟨hhmax, hmax', _, hC, _, hr, _, hb, hn⟩ :=
    convex_ula_pair_bounds d U L hL hconv hU hLip hZ c x hm P hP hLP he hxp htail
  refine ⟨lt_min hhmax (div_pos hε (mul_pos (by norm_num) hC)),
    (min_le_left _ _).trans_eq hmax', ?_⟩
  intro n htime
  obtain ⟨hf, hl⟩ := (hb.iteration hhmax hr hC hε).1 x n ((hn ε hε hε₁).trans htime)
  exact (ENNReal.ofReal_toReal hf).symm.le.trans (ENNReal.ofReal_le_ofReal hl)


/-- A1 alone, with an arbitrary prescribed point. Every constant other than
the requested tolerance is determined before choosing the step. -/
theorem convex_gibbs_ula_pair_iteration (d : ℕ) [NeZero d] (U : E d → ℝ)
    (x : E d) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) :
    ∃ c : E d, IsMinOn U univ c ∧
      let J := convexUlaPointScale U x c
      let P := (convexUlaSingleExpBase L J) ^ d
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        let h := pairStep d L P ε
        0 < h ∧ h ≤ min (1 / 2) (1 / (2 * (L : ℝ))) ∧
        ∀ n ≥ pairCount P ε,
          wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
            ENNReal.ofReal ε := by
  obtain ⟨c, hmin⟩ := convex_gibbs_exists_minimizer U hU.continuous hconv hZ
  have hm : IsMinOn U univ c := fun y _ ↦ hmin y
  refine ⟨c, hm, ?_⟩
  intro J P ε hε hε₁
  obtain ⟨hJ, hpart, hx⟩ := convexUlaPointScale_spec d U x c
  exact convex_gibbs_ula_pair_count L hL J hJ d U c x hconv hU hLip hZ hm hpart hx hε hε₁

end ULA.Convex
