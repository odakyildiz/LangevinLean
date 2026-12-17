import UnadjustedLangevin.Convex.ColdBudget
import UnadjustedLangevin.Convex.ColdNormalization
import UnadjustedLangevin.Convex.ColdUnbounded

set_option linter.style.header false

/-! # Worst-case persistent ULA error and gradient count

Even after imposing partition one and fixing the starting displacement, the
worst-case values of both optimizations over positive constant steps are infinite.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ENat

namespace ULA.Convex

local notation:max "E" d:max => EuclideanSpace ℝ (Fin d)

private theorem normalized_budget_witness (d : ℕ) [NeZero d] (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : E d → ℝ, (ConvexOn ℝ univ U ∧ Differentiable ℝ U ∧
      LipschitzWith 1 (gradient U) ∧ gibbsPartition U = 1 ∧
      ∃ c, IsMinOn U univ c ∧ ‖c‖ = 1) ∧
      ENNReal.ofReal ε ≤ coldUlaOptimalError U 0 N ∧ N < coldUlaOptimalCount U 0 ε := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ d =>
    obtain ⟨U, c, hconv, hU, hLip, hZ, hmin, hc, hbad⟩ := cold_start_unbounded d ε hε N
    obtain ⟨V, hVZ, hVconv, hV, hg, hπ, hQ, hcount, hVmin⟩ :=
      convex_gibbs_ula_cold_normalization (d + 1) U hconv hU hZ
    refine ⟨V, ⟨hVconv, hV, hg.symm ▸ hLip, hVZ, c, (hVmin c).mpr hmin, hc⟩, ?_, ?_⟩
    · refine le_iInf fun h ↦ le_iInf fun hh ↦ ?_
      obtain ⟨n, hn, hfail⟩ := hbad h hh
      unfold coldUlaTailError
      rw [hQ, hπ]
      exact le_iSup₂_of_le n hn hfail.le
    · rw [hcount]
      obtain ⟨h, hh, hacc⟩ :=
        (coldUlaOptimalCount_isLeast (d + 1) U 1 (by norm_num) hconv hU hLip hZ 0 hε).1
      obtain ⟨n, hn, hfail⟩ := hbad h hh
      exact lt_of_not_ge fun hle ↦ hfail.not_ge (hacc n (hle.trans hn))

/-- At every finite budget and in each positive dimension, the supremum of
the best persistent W₂ errors is infinite, even with unit partition, unit
initial displacement and a unit gradient Lipschitz bound. -/
theorem coldUlaOptimalError_sup_eq_top (d : ℕ) [NeZero d] (N : ℕ) :
    (⨆ (U : E d → ℝ) (_ : ConvexOn ℝ univ U ∧ Differentiable ℝ U ∧
        LipschitzWith 1 (gradient U) ∧ gibbsPartition U = 1 ∧
        ∃ c, IsMinOn U univ c ∧ ‖c‖ = 1),
      coldUlaOptimalError U 0 N) = ⊤ := by
  apply top_unique
  refine ENNReal.iSup_natCast.symm.le.trans (iSup_le ?_)
  intro k
  obtain ⟨U, hU, herr, _⟩ := normalized_budget_witness d N (by positivity : 0 < (k : ℝ) + 1)
  refine le_iSup₂_of_le U hU (le_trans ?_ herr)
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

/-- At every positive tolerance the optimal gradient count is unbounded on
the same class, allowing a separate choice of constant step for each target. -/
theorem coldUlaOptimalCount_normalized_sup_eq_top (d : ℕ) [NeZero d] (ε : ℝ) (hε : 0 < ε) :
    (⨆ (U : E d → ℝ) (_ : ConvexOn ℝ univ U ∧ Differentiable ℝ U ∧
        LipschitzWith 1 (gradient U) ∧ gibbsPartition U = 1 ∧
        ∃ c, IsMinOn U univ c ∧ ‖c‖ = 1),
      (coldUlaOptimalCount U 0 ε : ℕ∞)) = ⊤ := by
  apply top_unique
  refine ENat.iSup_natCast.symm.le.trans (iSup_le ?_)
  intro N
  obtain ⟨U, hU, _, hcount⟩ := normalized_budget_witness d N hε
  exact le_iSup₂_of_le U hU (ENat.natCast_le_natCast.mpr hcount.le)

end ULA.Convex
