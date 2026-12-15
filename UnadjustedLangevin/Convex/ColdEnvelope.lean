import UnadjustedLangevin.Convex.ColdNecessary
import UnadjustedLangevin.Convex.Unconditional

set_option linter.style.header false

/-! # Two-sided bounds before optimizing the step

The error of interest is the supremum over all iterates at or after N.
This avoids any assumption that the distance to the Gibbs law is monotone.
The lower estimate follows by inverting the two necessary conditions. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Absolute Euclidean W₂ error required to hold at every subsequent iterate. -/
def coldUlaTailError (U : E → ℝ) (x : E) (h : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ⨆ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U)

variable [Nonempty ι]

/-- The necessary step and elapsed-time bounds imply a lower bound on the
persistent error, independently of the proof of the upper bound. -/
theorem cold_tail_lower (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (x : E) :
    ∃ a r : ℝ, 0 < a ∧ 0 < r ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ N : ℕ,
      ENNReal.ofReal (a * (h + Real.exp (-(r * (N : ℝ) * h)))) ≤ coldUlaTailError U x h N := by
  obtain ⟨y, hmin⟩ := convex_gibbs_exists_minimizer U hU.continuous hconv hZ
  have hm : IsMinOn U univ y := fun z _ ↦ hmin z
  let D := coldStepSlope (Module.finrank ℝ E) L (coldRadius U y)
  let ε₀ := coldWindow (Module.finrank ℝ E) L (coldRadius U y)
  let c := D * coldLowerFactor U L y x ε₀
  obtain ⟨hD, h₀, h₁, ha, ht⟩ := convex_ula_cold_lower_explicit U L hL hconv hU hLip hZ y hm x
  have hc : 0 < c := mul_pos hD ha
  change ε₀ ≤ 1 at h₁
  change 0 < D at hD
  obtain ⟨_, _, _, _, hcap⟩ := convex_ula_cold_window U L hL hconv hU hLip hZ y hm x
  let b := min ε₀ (1 / (2 * D))
  have hb : 0 < b := lt_min h₀ (by positivity)
  have hb₀ : b ≤ ε₀ := min_le_left _ _
  have hDb : D * b ≤ 1 / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * D by positivity)).mp (show b ≤ 1 / (2 * D) from
      min_le_right _ _)
    linarith only [h]
  refine ⟨b / 2, c⁻¹, by positivity, by positivity, ?_⟩
  intro h hh hh₁ N
  let z := Real.exp (-(c⁻¹ * (N : ℝ) * h))
  let ε := b / 2 * (h + z)
  have hz : 0 < z := Real.exp_pos _
  have hz₁ : z ≤ 1 := Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))
  have hε : 0 < ε := by unfold ε; positivity
  have hε₀ : ε ≤ ε₀ := by
    apply le_trans _ hb₀
    unfold ε
    nlinarith only [hb, hz₁, hh₁]
  by_contra! hl
  have hacc (n : ℕ) (hn : N ≤ n) :
      wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        ENNReal.ofReal ε :=
    le_trans (le_iSup₂_of_le n hn le_rfl) hl.le
  rcases le_total z h with he | he
  · have hhh : h ≤ D * ε := (hcap ε hε hε₀ h hh N hacc).1
    have hsmall : ε ≤ b * h := by unfold ε; nlinarith only [he, hb]
    exact (show D * ε < h from calc
      _ ≤ D * (b * h) := mul_le_mul_of_nonneg_left hsmall hD.le
      _ = D * b * h := by ring
      _ < h := by nlinarith only [hDb, hh]).not_ge hhh
  · have hsmall : ε ≤ z := by
      unfold ε
      nlinarith only [he, hb, hb₀.trans h₁, hz]
    have ht : c * (1 + Real.log (1 / ε)) ≤ (N : ℝ) * h := (ht ε hε hε₀ h hh N hacc).1
    have hlog := Real.log_le_log hε hsmall
    unfold z at hlog
    rw [Real.log_exp] at hlog
    rw [one_div, Real.log_inv] at ht
    have hmul : c * (c⁻¹ * (N : ℝ) * h) = (N : ℝ) * h := by field_simp
    linarith only [ht, mul_le_mul_of_nonneg_left hlog hc.le, hc, hmul]

omit [Nonempty ι] in
/-- Take the supremum of a geometric pointwise bound over all later iterates. -/
theorem cold_tail_upper (U : E → ℝ) (x : E) {h A C r : ℝ}
    (hh : 0 < h) (hA : 0 < A) (hCA : C ≤ A) (hr : 0 < r)
    (hu : ∀ n : ℕ,
      wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≠ ⊤ ∧
      wasserstein2Real ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        A * Real.exp (-(r * n * h)) + C * h) (N : ℕ) :
    coldUlaTailError U x h N ≤ ENNReal.ofReal (A * (h + Real.exp (-(r * N * h)))) := by
  refine iSup₂_le fun n hn ↦ ?_
  obtain ⟨hf, he⟩ := hu n
  apply (ENNReal.ofReal_toReal hf).symm.le.trans
  apply ENNReal.ofReal_le_ofReal
  apply he.trans
  rw [mul_add A, add_comm (A * h)]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (by gcongr))) hA.le) (mul_le_mul_of_nonneg_right hCA hh.le)

/-- For each fixed target and starting point, the persistent error at every
step and horizon in the indicated range has a first-order floor and an
exponential transient. All four constants are independent of h and N. -/
theorem convex_gibbs_ula_cold_envelope (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (x : E) :
    ∃ a A r R h₀ : ℝ, 0 < a ∧ 0 < A ∧ 0 < r ∧ 0 < R ∧ 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ N : ℕ,
        ENNReal.ofReal (a * (h + Real.exp (-(R * (N : ℝ) * h)))) ≤ coldUlaTailError U x h N ∧
        coldUlaTailError U x h N ≤ ENNReal.ofReal (A * (h + Real.exp (-(r * (N : ℝ) * h)))) := by
  obtain ⟨a, R, ha, hR, hl⟩ := cold_tail_lower U L hL hconv hU hLip hZ x
  obtain ⟨y, b, r, C, _, H, _, hb, hr, hC, _, hH, hdata⟩ :=
    convex_gibbs_ula_first_order U L hconv hU hLip hZ
  let A := C * Real.exp (b * ‖x - y‖)
  have hA : 0 < A := by unfold A; positivity
  have hCA : C ≤ A := le_mul_of_one_le_right hC.le (Real.one_le_exp_iff.mpr (by positivity))
  refine ⟨a, A, r, R, min H 1, ha, hA, hr, hR, lt_min hH zero_lt_one, ?_⟩
  intro h hh hle N
  obtain ⟨_, _, _, _, _, _, hu, _⟩ := hdata h hh (hle.trans (min_le_left _ _))
  exact ⟨hl h hh (hle.trans (min_le_right _ _)) N, cold_tail_upper U x hh hA hCA hr (hu x) N⟩

end ULA.Convex
