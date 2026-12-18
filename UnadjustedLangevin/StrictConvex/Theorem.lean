import UnadjustedLangevin.StrictConvex.Count
import UnadjustedLangevin.StrictConvex.Gap
import UnadjustedLangevin.StrictConvex.Lower
import UnadjustedLangevin.StrictConvex.Obstruction
import UnadjustedLangevin.StrictConvex.Witness

set_option linter.style.header false

/-! # Project 12. Strict convexity and the dimension dependence of ULA

Strict convexity alone gives the fixed-target accuracy order but permits an
unbounded count even in a fixed dimension. A strict midpoint gap at one
distance suffices for the sharp uniform dimension order. The lower witness
has no positive strong convexity modulus and starts at its minimum.
-/

noncomputable section
open MeasureTheory Set ULA.Convex Asymptotics
open scoped ENNReal NNReal Topology

namespace ULA.StrictConvex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Qualitative strict convexity. All comparison constants may depend on U and x. -/
theorem fixed_target (U : E → ℝ) (hs : StrictConvexOn ℝ univ U)
    (hU : Differentiable ℝ U) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hl : LipschitzWith L (gradient U)) (hz : gibbsPartition U ≠ ⊤) (x : E) :
    (∀ ε : ℝ, 0 < ε → IsLeast (coldUlaCounts U x ε) (coldUlaOptimalCount U x ε)) ∧
    (fun ε ↦ (coldUlaOptimalCount U x ε : ℝ)) =Θ[𝓝[>] 0] (fun ε ↦ Real.log (1 / ε) / ε) := by
  have ha : A1 U := ⟨hs.convexOn, hU, ⟨L, hL, hl⟩, hz⟩
  exact ⟨(ha.cold_matching x).1, (ha.cold_matching x).2.1⟩

/-- One quantitative strict Jensen inequality suffices for the dimension bound.
The coefficient involves only L, μ, R and the normalized starting radius K. -/
theorem one_scale (U : E → ℝ) (hs : StrictConvexOn ℝ univ U)
    (hU : Differentiable ℝ U) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hl : LipschitzWith L (gradient U)) (hz : gibbsPartition U ≠ ⊤)
    (μ R : ℝ) (hμ : 0 < μ) (hR : 0 < R) (hg : MidpointGap U μ R)
    (c : E) (hc : IsMinOn U univ c) (K : ℝ) (hK : 0 ≤ K)
    (x : E) (hx : ‖x - c‖ ≤ K * Real.sqrt d)
    (ε : ℝ) (he : 0 < ε) (he' : ε ≤ Real.sqrt d) :
    (coldUlaOptimalCount U x ε : ℝ) ≤
      countFactor L (μ / 2) R K * (Real.sqrt d / ε) * (1 + Real.log (Real.sqrt d / ε)) := by
  have p : Regular U c L (μ / 2) R := ⟨hs, hU, hl, hz, hc, hL, half_pos hμ, hR.le,
    hg.longSecants hs.convexOn hU hμ hR⟩
  exact p.count_upper hK x hx he he'

/-- Worst-case sharpness for all d = k+2 and 0 < ε ≤ √d/32. The coefficient C is
a fixed numerical constant. The lower example works simultaneously for every
such ε and starts exactly at its mode. -/
theorem matching (k : ℕ) :
    let b := Real.sqrt ((k : ℝ) + 2)
    let C := 2 * countFactor 1 (1 / 2) 4 1
    let V := Witness.potential k
    0 < C ∧ Regular V 0 1 (1 / 2) 4 ∧ MidpointGap V (1 / 8) 8 ∧
    (¬ ∃ m : ℝ, 0 < m ∧ StrongConvexOn univ m V) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ b / 32 →
      b / ε * Real.log (b / ε) / 128 ≤ (coldUlaOptimalCount V 0 ε : ℝ) ∧
      ∀ (U : EuclideanSpace ℝ (Fin (k + 2)) → ℝ) (c x), Regular U c 1 (1 / 2) 4 →
        ‖x - c‖ ≤ b → (coldUlaOptimalCount U x ε : ℝ) ≤ C * (b / ε * Real.log (b / ε)) := by
  intro b C V
  obtain ⟨hs, hd, hl, hz, hc, hf, hn, hlo⟩ := Witness.data k
  have hp : Regular V 0 1 (1 / 2) 4 := ⟨hs, hd, hl, hz, hc, by norm_num, by norm_num,
    by norm_num, hf⟩
  have hC := (hp.factors 1).1
  have hgap : MidpointGap V (1 / 8) 8 := by
    convert hf.midpointGap hs.convexOn hd using 1 <;> norm_num
  refine ⟨mul_pos (by norm_num) hC, hp, hgap, hn, fun ε he he' ↦ ⟨hlo ε he he', ?_⟩⟩
  intro U c x h hx
  have hb : Real.sqrt ((k+2 : ℕ) : ℝ) = b := by unfold b; push_cast; rfl
  have hu := h.count_upper (K := 1) zero_le_one x (by rw [one_mul, hb]; exact hx)
    he (by rw [hb]; linarith only [he, he'])
  rw [hb] at hu
  have hlog : 1 ≤ Real.log (b / ε) := by
    have ht : 32 ≤ b / ε := (le_div_iff₀ he).mpr (by linarith only [he'])
    exact (Real.le_log_iff_exp_le (by linarith only [ht])).mpr
      (by linarith only [ht, Real.exp_one_lt_three])
  have hb₀ : 0 < b := by unfold b; positivity
  refine hu.trans ?_
  change _ ≤ 2 * countFactor 1 (1 / 2) 4 1 * (b / ε * Real.log (b / ε))
  linarith only [mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ countFactor 1 (1 / 2) 4 1 * (b / ε) by positivity)]

end ULA.StrictConvex
