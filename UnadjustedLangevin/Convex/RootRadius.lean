import UnadjustedLangevin.Convex.Coercivity

set_option linter.style.header false

/-! # The exact radius of a Gibbs sublevel

The level can be chosen after fixing the target. Scaling a ray by the
ratio of the level to the potential gap gives a linear tail estimate with
no enlargement of the enclosing ball.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Radius about c of the sublevel at height b above U(c). -/
def rootSublevelRadius (U : E → ℝ) (c : E) (b : ℝ) : ℝ :=
  sSup ((fun y ↦ ‖y - c‖) '' {y | U y ≤ U c + b})

/-- The sublevel radius controls every ray, including rays that meet the
boundary sphere exactly at the specified potential level. -/
theorem rootSublevelRadius_ray (U : E → ℝ) (hconv : ConvexOn ℝ univ U)
    (hU : Differentiable ℝ U) (hZ : gibbsPartition U ≠ ⊤) (c : E)
    (hm : IsMinOn U univ c) (b : ℝ) (hb : 0 < b) (y : E) :
    b / max b (U y - U c) * ‖y - c‖ ≤ rootSublevelRadius U c b := by
  have hK : IsCompact {z | U z ≤ U c + b} := by
    have hK' := convex_gibbs_isCompact_sublevel U hU.continuous hconv hZ
      (c := U 0 + b) (lt_add_of_pos_right _ hb)
    exact hK'.of_isClosed_subset (isClosed_le hU.continuous continuous_const)
      (fun z hz ↦ show U z ≤ U 0 + b from (show U z ≤ U c + b from hz).trans
        (add_le_add_left (show U c ≤ U 0 from hm (mem_univ (0 : E))) b))
  have hB := (hK.image (show Continuous (fun z : E ↦ ‖z - c‖) by fun_prop)).bddAbove
  let t := b / max b (U y - U c)
  have hpos : 0 < max b (U y - U c) := lt_of_lt_of_le hb (le_max_left _ _)
  have ht : 0 < t := div_pos hb hpos
  have ht₁ : t ≤ 1 := (div_le_one hpos).mpr (le_max_left _ _)
  have hs : t * (U y - U c) ≤ b := by
    calc
      _ ≤ t * max b (U y - U c) := mul_le_mul_of_nonneg_left (le_max_right _ _) ht.le
      _ = b := div_mul_cancel₀ _ hpos.ne'
  have hchord := hconv.2 (mem_univ c) (mem_univ y)
    (sub_nonneg.mpr ht₁) ht.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hchord
  apply le_csSup hB
  refine ⟨(1 - t) • c + t • y, ?_, ?_⟩
  · change U ((1 - t) • c + t • y) ≤ U c + b
    linarith only [hchord, hs]
  · change ‖(1 - t) • c + t • y - c‖ = t * ‖y - c‖
    rw [show (1 - t) • c + t • y - c = t • (y - c) by
      rw [sub_smul, one_smul, smul_sub]; abel, norm_smul, Real.norm_of_nonneg ht.le]

/-- Every positive level at a minimizer gives a strictly positive finite
radius and a linear lower bound for the potential. -/
theorem convex_ula_root_radius [Nonempty ι] (U : E → ℝ) (hconv : ConvexOn ℝ univ U)
    (hU : Differentiable ℝ U) (hZ : gibbsPartition U ≠ ⊤) (c : E)
    (hm : IsMinOn U univ c) (b : ℝ) (hb : 0 < b) :
    0 < rootSublevelRadius U c b ∧
      ∀ y, b / rootSublevelRadius U c b * ‖y - c‖ - b ≤ U y - U c := by
  have hray := rootSublevelRadius_ray U hconv hU hZ c hm b hb
  have hpos (y : E) : 0 < max b (U y - U c) := lt_of_lt_of_le hb (le_max_left _ _)
  have hR : 0 < rootSublevelRadius U c b := by
    obtain ⟨y, hy⟩ := exists_ne c
    exact lt_of_lt_of_le (mul_pos (div_pos hb (hpos y))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hy))) (hray y)
  refine ⟨hR, fun y ↦ ?_⟩
  have hu : U c ≤ U y := hm (mem_univ y)
  have hmax : max b (U y - U c) ≤ U y - U c + b := max_le (by linarith) (by linarith)
  apply sub_le_iff_le_add.mpr
  apply le_trans _ hmax
  rw [div_mul_eq_mul_div, div_le_iff₀ hR]
  have h := hray y
  rw [div_mul_eq_mul_div, div_le_iff₀ (hpos y)] at h
  exact h.trans_eq (mul_comm _ _)

end ULA.Convex
