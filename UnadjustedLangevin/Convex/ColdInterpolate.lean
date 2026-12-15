import UnadjustedLangevin.Convex.ColdLog

set_option linter.style.header false

/-! # From a correlation estimate and a spread estimate to an explicit coefficient -/

noncomputable section
namespace ULA.Convex

/-- Logarithmic intercept and slope in elapsed time. -/
def coldIntercept (C D t : ℝ) : ℝ :=
  1 + max 0 (max (2 * Real.log C) (Real.log (99 * D / t)))

def coldLower (W C B D t : ℝ) : ℝ :=
  1 / (D * (coldIntercept C D t / W + Real.log B / t))

/-- The finite-tolerance spread estimate pays for the additive intercept,
so the final radius of validity need not be exponentially small. -/
theorem cold_interpolate {W C B D t : ℝ}
    (hW : 0 < W) (hC : 0 < C) (hB : 1 < B) (hD : 0 < D) (ht : 0 < t) :
    0 < coldLower W C B D t ∧ ∀ ε : ℝ, 0 < ε → ∀ h : ℝ, 0 < h → h ≤ D * ε →
      ∀ N : ℕ, W ≤ (N : ℝ) * h →
      (h ≤ t / 99 → ∃ j : ℕ, 2 * (j : ℝ) * t ≤ (N : ℝ) * h ∧
        1 ≤ C * B ^ j * Real.sqrt ε) →
      D * coldLower W C B D t * (1 + Real.log (1 / ε)) ≤ (N : ℝ) * h ∧
      coldLower W C B D t * (1 + Real.log (1 / ε)) / ε ≤ (N : ℝ) := by
  let F := coldIntercept C D t
  have hF : 0 < F := by unfold F coldIntercept; positivity
  have hB₀ := zero_lt_one.trans hB
  have hb := Real.log_pos hB
  let K := F / W + Real.log B / t
  have hK : 0 < K := by unfold K; positivity
  refine ⟨one_div_pos.mpr (mul_pos hD hK), ?_⟩
  intro ε hε h hh hcap N htime hpow
  let T := (N : ℝ) * h
  have hT : 0 < T := hW.trans_le htime
  have hfront : F ≤ F / W * T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hW]
    exact mul_le_mul_of_nonneg_left htime hF.le
  have hsum : 1 + Real.log (1 / ε) ≤ K * T := by
    unfold K
    rw [add_mul]
    by_cases h : h ≤ t / 99
    · obtain ⟨j, hj, hp⟩ := hpow h
      have hsq : 1 / ε ≤ (C * B ^ j) ^ 2 := by
        apply (div_le_iff₀ hε).mpr
        have hs := pow_le_pow_left₀ zero_le_one hp 2
        rwa [one_pow, mul_pow, Real.sq_sqrt hε.le] at hs
      have hu := Real.log_le_log (by positivity) hsq
      rw [Real.log_pow, Real.log_mul hC.ne' (by positivity), Real.log_pow] at hu
      push_cast at hu
      have hlog : 1 + 2 * Real.log C ≤ F :=
        add_le_add le_rfl (le_max_of_le_right (le_max_left _ _))
      have hsl : 2 * (j : ℝ) * Real.log B ≤ Real.log B / t * T := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ht]
        change 2 * (j : ℝ) * t ≤ T at hj
        linarith only [mul_le_mul_of_nonneg_left hj hb.le]
      linarith only [hu, hfront, hlog, hsl]
    · have he : 1 / ε ≤ 99 * D / t := (div_le_div_iff₀ hε ht).mpr (by linarith)
      have hf : 1 + Real.log (99 * D / t) ≤ F :=
        add_le_add le_rfl (le_max_of_le_right (le_max_right _ _))
      exact (add_le_add le_rfl (Real.log_le_log (by positivity) he)).trans
        ((hf.trans hfront).trans (le_add_of_nonneg_right (by positivity)))
  constructor
  · change D * (1 / (D * K)) * _ ≤ T
    rw [show D * (1 / (D * K)) = 1 / K by field_simp,
      one_div, inv_mul_eq_div, div_le_iff₀ hK, mul_comm T]
    exact hsum
  change 1 / (D * K) * _ / ε ≤ _
  rw [one_div, inv_mul_eq_div, div_div, div_le_iff₀ (by positivity)]
  exact hsum.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg N)) hK.le).trans_eq (by ring))

end ULA.Convex
