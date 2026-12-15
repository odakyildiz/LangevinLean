import UnadjustedLangevin.Convex.RootSecant
import UnadjustedLangevin.Convex.RootLocal
import UnadjustedLangevin.Convex.RootSetup
import UnadjustedLangevin.Convex.RootEstimate
import UnadjustedLangevin.Convex.RootRadius
import UnadjustedLangevin.Convex.GradientFourthMoment

set_option linter.style.header false

/-! # Explicit ULA constants from any sublevel of the target

The radius depends only on the centered potential. The prescribed starting
point affects the transient prefactor, never the drift or the stationary bias.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

/-- The data for the two-sided stationary bound and transient upper bound. -/
structure RootData where
  a : ℝ
  H : ℝ
  rate : ℝ
  start : ℝ
  bias : ℝ
  lower : ℝ

/-- Constants for a tail inequality of slope η and intercept b. -/
def rootData (d : ℕ) (L : ℝ≥0) (η b : ℝ) : RootData :=
  let a := rootA d L η b
  let H := rootMaxStep L η
  let T := (75 / 22) / a ^ 2
  let δ := rootLoss L T
  let q := rootRetention T δ
  let β := 4 * δ / 5
  ⟨a, H, rootDecay q H, rootStart a β q (Real.exp 4),
    rootBias L (convexUlaGradientGridCap d L) β q (Real.exp 4),
    rootLower d L a (Real.exp 4)⟩

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- All constants can be computed at any positive sublevel height. -/
def sublevelData (U : E → ℝ) (L : ℝ≥0) (c : E) (b : ℝ) : RootData :=
  rootData d L (b / rootSublevelRadius U c b) b

/-- The quantitative conclusions needed to choose the step and the count. -/
def RootData.Valid (p : RootData) (U : E → ℝ) (c : E) : Prop :=
  0 < p.a ∧ 0 < p.H ∧ p.H ≤ 1 ∧ 0 < p.rate ∧ 0 < p.start ∧ 0 < p.bias ∧ 0 < p.lower ∧
    RootBounds U c p.a p.rate p.start p.bias p.lower p.H

/-- Keep the actual tail slope and intercept throughout the coupling argument. -/
theorem convex_ula_root_data (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (hm : IsMinOn U univ c) (η b : ℝ) (hη : 0 < η) (hb : 0 ≤ b)
    (htail : ∀ x, η * ‖x - c‖ - b ≤ U x - U c) :
    (rootData d L η b).Valid U c := by
  let a := rootA d L η b
  let H := rootMaxStep L η
  let T := (75 / 22) / a ^ 2
  let δ := rootLoss L T
  let q := rootRetention T δ
  let β := 4 * δ / 5
  let V (x : E) := harrisLyapunov a (x - c)
  have hsetup := ula_root_setup U L hL hconv hU hLip hZ c hm η b hη hb htail
  rw [finrank_euclideanSpace_fin] at hsetup
  obtain ⟨ha, hH, hhalf, hHL, hπ, hS⟩ := hsetup
  change 0 < a at ha
  have hT : 0 < T := by unfold T; positivity
  obtain ⟨hd, hd'⟩ := rootLoss_bounds L hT
  obtain ⟨hq, hq'⟩ := rootRetention_bounds hT hd hd'
  have hc : IsLocalMin U c := hm.isLocalMin Filter.univ_mem
  have hcrit : gradient U c = 0 := by rw [gradient, hc.fderiv_eq_zero, map_zero]
  have hG := stationaryBrownianDriftConstant_le_gradient_grid_cap U L hconv hU hLip hZ
  rw [Fintype.card_fin] at hG
  have hV : Continuous V := by unfold V harrisLyapunov harrisRadius; fun_prop
  have hv (z : E) : 1 ≤ V z :=
    Real.one_le_exp_iff.mpr (mul_nonneg ha.le (zero_le_one.trans (one_le_harrisRadius _)))
  have hsec (h : ℝ) (hh : 0 < h) (hle : h ≤ H) :=
    ula_root_secant U L hconv hU hLip hh (hle.trans (hhalf.trans (by norm_num)))
      ((mul_le_mul_of_nonneg_right hle L.coe_nonneg).trans hHL) T hT V hV hv
  have hlocal (h : ℝ) (hh : 0 < h) (hle : h ≤ H) (n : ℕ)
      (ht : T ≤ (n : ℝ) * h) (ht' : (n : ℝ) * h ≤ T + 2) :
      (∀ x, let μ := (ulaLawStep U h)^[n] (Measure.dirac x)
        Integrable V μ ∧ (∫ z, V z ∂μ) ≤ V x / 48 + 15 / 2) ∧
      ∀ x y, (V x + V y) / 2 ≤ 24 →
        (∫ w, ‖synchronousPosition U h x w n - synchronousPosition U h y w n‖ ^ 2
          ∂synchronousGaussian) ≤ (1 - δ) * ‖x - y‖ ^ 2 := by
    have ht₀ : (10 / 3) / a ^ 2 ≤ (n : ℝ) * h :=
      (div_le_div_of_nonneg_right (by norm_num : (10:ℝ) / 3 ≤ 75 / 22) (sq_nonneg a)).trans ht
    have hD := (hS h hh hle).1 n ht₀
    have hcap : H ≤ 1 / (4 * (L : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    have hstep : h * (L : ℝ) ≤ 1 / 4 := by
      linarith only [(le_div_iff₀ (by positivity : 0 < 4 * (L : ℝ))).mp (hle.trans hcap)]
    refine ⟨hD, ula_root_local U L hconv hU hLip c a ha hh hstep n ht δ hd ?_ hD⟩
    unfold δ rootLoss
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ht' L.coe_nonneg]
  have hβ : 0 ≤ β := by unfold β δ; positivity
  have hres := ula_root_estimates U L hL hconv hU hLip hZ c _ a β q (Real.exp 4) H
    hG hcrit ha hβ hq.le hq' (Real.exp_nonneg _) hhalf hHL hπ
    (fun h hh hle ↦ (hS h hh hle).2.1) (fun h hh hle ↦ (hS h hh hle).2.2.1)
    (fun h hh hle ↦ (hS h hh hle).2.2.2)
    (fun h hh hle ↦ hsec h hh hle (hlocal h hh hle)) hq hH
  rw [finrank_euclideanSpace_fin] at hres
  exact ⟨ha, hH, hhalf.trans (by norm_num), hres⟩

/-- A1 provides all the inputs for every positive choice of the height. -/
theorem convex_ula_sublevel_data (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (hm : IsMinOn U univ c) (b : ℝ) (hb : 0 < b) :
    (sublevelData U L c b).Valid U c := by
  obtain ⟨hr, htail⟩ := convex_ula_root_radius U hconv hU hZ c hm b hb
  exact convex_ula_root_data U L hL hconv hU hLip hZ c hm _ b (div_pos hb hr) hb.le htail

end ULA.Convex
