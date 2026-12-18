import UnadjustedLangevin.Convex.ColdIsotropicCount

set_option linter.style.header false

/-! # A lower bound uniform in dimension and accuracy

The displaced spherical Gaussian has a fixed conditioning scale at every
separation. Its stationary variance constrains the step, while the missing
variance at the first required iterate constrains the elapsed time.
-/

noncomputable section

open MeasureTheory Set ULA.Convex
open scoped ENNReal NNReal

namespace ULA.StrictConvex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The strictly convex quadratic can have arbitrarily small precision. -/
theorem displaced_strict {α : ℝ} (ha : 0 < α) (c : E) :
    StrictConvexOn ℝ univ (displacedFlatPotential α c) := by
  suffices h : StrongConvexOn univ α (displacedFlatPotential α c) from h.strictConvexOn ha
  refine strongConvexOn_iff_convex.mpr ⟨convex_univ, ?_⟩
  intro x _ y _ a b _ _ hab
  simp only [displacedFlatPotential, norm_sub_sq_real, smul_eq_mul, inner_add_left,
    real_inner_smul_left]
  rw [eq_sub_of_add_eq hab]
  exact le_of_eq (by ring)

/-- A numerical bound for all positive steps that achieve persistent accuracy.
Here `b` is the target's root mean square distance from its mode. -/
theorem displaced_count_lower [NeZero d] {α : ℝ} (ha : 0 < α) (c : E) (hc : ‖c‖ = 1)
    {ε : ℝ} (he : 0 < ε) (hsmall : ε ≤ (Real.sqrt (d : ℝ) / Real.sqrt α) / 16) :
    let b := Real.sqrt (d : ℝ) / Real.sqrt α
    b / ε * Real.log (b / ε) / 32 ≤
      (coldUlaOptimalCount (displacedFlatPotential α c) 0 ε : ℝ) := by
  intro b
  change ε ≤ b / 16 at hsmall
  have hb : 0 < b := by linarith
  let U := displacedFlatPotential α c
  let L : ℝ≥0 := ⟨α, ha.le⟩
  obtain ⟨hconv, hU, hLip, hZ, _⟩ := displaced_flat_data_of_le (L := L) ha le_rfl c
  let N := coldUlaOptimalCount U 0 ε
  obtain ⟨h, hh, hacc⟩ := (coldUlaOptimalCount_isLeast d U L ha hconv hU hLip hZ 0 he).1
  obtain ⟨hcap, hm, hv⟩ := coldIsotropic_lower ha c hc hh he N hacc
  have hr := coldIsotropic_rate_lower hb he (by norm_num : (1 : ℝ) / 2 ≤ 1)
    (by linarith) (mul_pos ha hh) hcap hm hv
  have hlog : 4 * Real.log 2 ≤ Real.log (b / ε) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 4)
      (show (2 : ℝ) ^ 4 ≤ b / ε by rw [le_div_iff₀ he]; linarith)
    rw [Real.log_pow] at h
    exact_mod_cast h
  have ht : Real.log (b / ε) / 4 ≤ coldIsotropicTime b ε - Real.log 2 := by
    linarith only [hlog, show Real.log (b / ε) / 2 ≤ coldIsotropicTime b ε from le_max_right _ _]
  change b / ε * Real.log (b / ε) / 32 ≤ (N : ℝ)
  rw [div_mul_eq_mul_div, div_right_comm, div_le_iff₀ he]
  linarith only [hr, mul_le_mul_of_nonneg_right ht hb.le]

variable (d)

/-- One normalized target per positive dimension works simultaneously for all
tolerances up to `√d / 16`. The deterministic starting point is the origin. -/
theorem gaussian_lower [NeZero d] :
    ∃ (U : E → ℝ) (c : E), StrictConvexOn ℝ univ U ∧ Differentiable ℝ U ∧
      LipschitzWith 1 (gradient U) ∧ gibbsPartition U ≠ ⊤ ∧ IsMinOn U univ c ∧ ‖c‖ = 1 ∧
      (∀ x y, 1 * ‖x - y‖ ^ 2 ≤ inner ℝ (gradient U x - gradient U y) (x - y)) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ Real.sqrt (d : ℝ) / 16 →
        Real.sqrt (d : ℝ) / ε * Real.log (Real.sqrt (d : ℝ) / ε) / 32 ≤
          (coldUlaOptimalCount U 0 ε : ℝ) := by
  let c : E := EuclideanSpace.single 0 1
  have hc : ‖c‖ = 1 := by
    simpa only [norm_one] using PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) (0 : Fin d) (1 : ℝ)
  obtain ⟨_, hU, hLip, hZ, hmin, hg⟩ :=
    displaced_flat_data (α := 1) ⟨zero_lt_one, le_rfl⟩ c
  refine ⟨_, c, displaced_strict zero_lt_one c, hU, hLip, hZ, hmin, hc, ?_, ?_⟩
  · intro x y
    rw [hg, hg, one_smul, one_smul, sub_sub_sub_cancel_right,
      real_inner_self_eq_norm_sq, one_mul]
  · intro ε he hsmall
    simpa only [Real.sqrt_one, div_one] using displaced_count_lower zero_lt_one c hc he
      (by simpa only [Real.sqrt_one, div_one] using hsmall)

end ULA.StrictConvex
