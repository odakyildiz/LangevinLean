import UnadjustedLangevin.Convex.ColdUnbounded
import UnadjustedLangevin.Convex.ColdMatching

set_option linter.style.header false

/-! # Unrestricted worst-case cold-start count under A1 -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal ENat

namespace ULA.Convex

local notation:max "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Even after optimizing the step separately for each target, the worst-case
count is infinite at every fixed positive dimension and tolerance. The witnesses
in the proof have a minimizer at unit distance from the prescribed origin. -/
theorem coldUlaOptimalCount_sup_eq_top (d : ℕ) [NeZero d] (ε : ℝ) (hε : 0 < ε) :
    (⨆ (U : E d → ℝ) (_ : ConvexOn ℝ univ U ∧ Differentiable ℝ U ∧
        LipschitzWith 1 (gradient U) ∧ gibbsPartition U ≠ ⊤),
      (coldUlaOptimalCount U 0 ε : ℕ∞)) = ⊤ := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ d =>
    apply top_unique
    refine ENat.iSup_natCast.symm.le.trans (iSup_le ?_)
    intro N
    obtain ⟨U, _, hconv, hU, hLip, hZ, _, _, hbad⟩ := cold_start_unbounded d ε hε N
    refine le_iSup₂_of_le U ⟨hconv, hU, hLip, hZ⟩ (ENat.natCast_le_natCast.mpr ?_)
    obtain ⟨h, hh, hacc⟩ :=
      (coldUlaOptimalCount_isLeast (d + 1) U 1 (by norm_num) hconv hU hLip hZ 0 hε).1
    obtain ⟨n, hn, hfail⟩ := hbad h hh
    exact (lt_of_not_ge fun hle ↦ hfail.not_ge (hacc n (hle.trans hn))).le

end ULA.Convex
