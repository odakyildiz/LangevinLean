import UnadjustedLangevin.Convex.ColdA1
import UnadjustedLangevin.Convex.ColdRealizationScalar

set_option linter.style.header false

/-! # Exact range of persistent gradient counts under A1

Keep the dimension, accuracy, starting point and center fixed. Vary only the
precision of a spherical Gaussian. The set of possible least counts is all
natural numbers, including zero. Each potential can be normalized to partition one.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal ENat

namespace ULA.Convex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- In a given dimension and at a given accuracy, realize the requested count
exactly, with the same prescribed start and center for every requested count. -/
theorem cold_realize_count (x c : E) {ε : ℝ} (he : 0 < ε) (hc : ‖x - c‖ = ε / 2) (N : ℕ) :
    ∃ U : E → ℝ, A1 U ∧ gibbsPartition U = 1 ∧ IsMinOn U univ c ∧
      IsLeast (coldUlaCounts U x ε) N ∧ coldUlaOptimalCount U x ε = N := by
  obtain ⟨b, hb, hs⟩ := cold_realization_scalar he N
  obtain ⟨α, ha, hr, _⟩ := cold_precision_for_radius d hb
  let U := displacedFlatPotential α c
  have hcrit (M : ℕ) (hM : M ≤ N) : N ≤ M ↔ M ∈ coldUlaCounts U x ε := by
    refine (hs M hM).trans (Iff.trans ?_ (displaced_flat_count_iff c x ha he M).symm)
    simp only [hr, hc]
    constructor
    · rintro ⟨u, hu, hcap, hq⟩
      refine ⟨u / α, div_pos hu ha, ?_⟩
      rw [mul_div_cancel₀ _ ha.ne']
      exact ⟨hcap, hq⟩
    · rintro ⟨h, hh, hcap, hq⟩
      exact ⟨α * h, mul_pos ha hh, hcap, hq⟩
  have hleast : IsLeast (coldUlaCounts U x ε) N := by
    refine ⟨(hcrit N le_rfl).mp le_rfl, ?_⟩
    intro M hm
    exact (le_total N M).elim id (fun hM ↦ (hcrit M hM).mpr hm)
  let L : ℝ≥0 := ⟨α, ha.le⟩
  obtain ⟨hconv, hU, hLip, hZ, hmin, _⟩ := displaced_flat_data_of_le (L := L) ha le_rfl c
  obtain ⟨V, hz, hv, hd, hg, _, _, hcount, hm⟩ :=
    convex_gibbs_ula_cold_normalization d U hconv hU hZ
  have hv1 : A1 V := ⟨hv, hd, ⟨L, ha, hg.symm ▸ hLip⟩, by simp [hz]⟩
  have heq : coldUlaOptimalCount V x ε = N := (hcount x ε).trans
    ((coldUlaOptimalCount_isLeast d U L ha hconv hU hLip hZ x he).unique hleast)
  refine ⟨V, hv1, hz, (hm c).mpr hmin, ?_, heq⟩
  rw [← heq]
  exact (hv1.cold_matching x).1 ε he

/-- The exact range over A1 of the optimized count, at any prescribed point.
Every finite integer occurs, and each target has a genuine least count. -/
theorem cold_A1_counts (x : E) {ε : ℝ} (he : 0 < ε) :
    {N : ℕ | ∃ U : E → ℝ, A1 U ∧ IsLeast (coldUlaCounts U x ε) N} = univ := by
  let u : E := EuclideanSpace.single 0 (ε / 2)
  have hu : ‖u‖ = ε / 2 := by
    simpa only [Real.norm_eq_abs, abs_of_pos (half_pos he)] using
      PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) (0 : Fin d) (ε / 2)
  apply eq_univ_of_forall
  intro N
  obtain ⟨U, hU, _, _, hleast, _⟩ :=
    cold_realize_count x (x - u) he (by rw [sub_sub_cancel, hu]) N
  exact ⟨U, hU, hleast⟩

/-- No choice of a prescribed cold start, even depending on d, gives a finite
uniform bound at any positive tolerance. The step may depend on the target. -/
theorem cold_A1_count_sup (x : E) {ε : ℝ} (he : 0 < ε) :
    (⨆ (U : E → ℝ) (_ : A1 U), (coldUlaOptimalCount U x ε : ℕ∞)) = ⊤ := by
  apply top_unique
  refine ENat.iSup_natCast.symm.le.trans (iSup_le ?_)
  intro N
  obtain ⟨U, hU, hleast⟩ := Set.eq_univ_iff_forall.mp (cold_A1_counts x he) N
  have heq := hleast.unique ((hU.cold_matching x).1 ε he)
  exact le_iSup₂_of_le U hU (ENat.natCast_le_natCast.mpr heq.le)

end ULA.Convex
