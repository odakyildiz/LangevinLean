import UnadjustedLangevin.Convex.DimensionConstants
import UnadjustedLangevin.Convex.DimensionRadius
import UnadjustedLangevin.Convex.DimensionDrift
import UnadjustedLangevin.Convex.DimensionSecant

set_option linter.style.header false

/-! # Cold-start dimension dependence of the compact-set ULA bound

The scale parameter J describes the centered partition function per dimension
and the displacement of the prescribed starting point. Any single target with
finite partition and any point have such a finite J. Fixing J makes the
dimension dependence uniform. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

/-- A sufficient count with two exponentials in O(d log(d+1)) and first-order
dependence on the reciprocal tolerance, up to a logarithm. -/
def convexUlaDimensionCount (K : ℝ) (d : ℕ) (ε : ℝ) : ℕ :=
  ⌈Real.exp (((K * ((d : ℝ) + 1)) ^ d) ^ 81) / ε * (1 + Real.log (1 / ε))⌉₊

private theorem dimension_count_le {P h₀ C T a r ε : ℝ}
    (hP : 10000 ≤ P) (hh : 1 / h₀ ≤ P ^ 2)
    (hC : 0 < C) (hC₁ : C ≤ Real.exp (P ^ 80) ^ 40)
    (hT : 0 ≤ T) (hT₁ : T ≤ Real.exp (P ^ 80) ^ 3)
    (ha : a ≤ 1) (hr : 0 ≤ r) (hr₁ : r ≤ P)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    convexUlaIterationCount h₀ C T (C * Real.exp (a * r)) ε ≤
      ⌈Real.exp (P ^ 81) / ε * (1 + Real.log (1 / ε))⌉₊ := by
  let W := Real.exp (P ^ 80)
  have hp : 1 ≤ P := by linarith
  have hp' := le_self_pow₀ hp (by decide : 80 ≠ 0)
  have hle : P ≤ W := hp'.trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hW : 1 ≤ W := hp.trans hle
  have hW₀ : 0 < W := by linarith
  have hW₂ : 2 ≤ W := by linarith
  have hstep : max (1 / h₀) (2 * C / ε) ≤ W ^ 41 / ε := by
    have h2 : P ^ 2 ≤ W ^ 41 := (pow_le_pow_left₀ (by linarith) hle 2).trans
      (pow_le_pow_right₀ hW (by decide))
    apply max_le
    · exact (hh.trans h2).trans (le_div_self (by positivity) hε hε₁)
    · rw [pow_succ' W 40]
      exact div_le_div_of_nonneg_right (mul_le_mul hW₂ hC₁ hC.le hW₀.le) hε.le
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_div hε |>.mpr hε₁)
  have hinit : 2 * (C * Real.exp (a * r)) ≤ W ^ 42 := by
    have he : Real.exp (a * r) ≤ W := Real.exp_le_exp.mpr
      ((mul_le_of_le_one_left hr ha).trans (hr₁.trans hp'))
    calc
      _ ≤ W * (W ^ 40 * W) := by gcongr
      _ = W ^ 42 := by ring
  have hlog' : Real.posLog (2 * (C * Real.exp (a * r)) / ε) ≤
      W ^ 42 * (1 + Real.log (1 / ε)) := by
    have hA : 0 < 2 * (C * Real.exp (a * r)) := by positivity
    apply max_le (by positivity)
    rw [div_eq_mul_one_div, Real.log_mul hA.ne' (by positivity)]
    nlinarith [Real.log_le_self hA.le, show 1 ≤ W ^ 42 from one_le_pow₀ hW]
  have hbudget : W ^ 86 ≤ Real.exp (P ^ 81) := by
    unfold W
    rw [← Real.exp_nat_mul, pow_succ' P 80]
    apply Real.exp_le_exp.mpr
    gcongr
    norm_num
    linarith
  apply Nat.ceil_le_ceil
  calc
    _ ≤ W ^ 3 * (W ^ 41 / ε) * (W ^ 42 * (1 + Real.log (1 / ε))) := by
      apply mul_le_mul _ hlog' Real.posLog_nonneg (by positivity)
      apply (mul_le_mul_of_nonneg_left hstep hT).trans
      exact mul_le_mul_of_nonneg_right hT₁ (by positivity)
    _ = W ^ 86 / ε * (1 + Real.log (1 / ε)) := by ring
    _ ≤ _ := by gcongr

local notation:max "E" d:max => EuclideanSpace ℝ (Fin d)

/-- At fixed smoothness and centered partition scale, one constant K controls
the stationary bias coefficient and the reciprocal elapsed-time rate in all
dimensions. The center is used to measure displacement. -/
theorem convex_gibbs_ula_dimension_bounds (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (J : ℝ) (hJ : 1 ≤ J) :
    let K := convexUlaDimensionBase L J
    10000 ≤ K ∧ J ≤ K ∧ (L : ℝ) ≤ K ∧
      ∀ (d : ℕ) [NeZero d] (U : E d → ℝ) (x₀ : E d),
      ConvexOn ℝ univ U → Differentiable ℝ U → LipschitzWith L (gradient U) →
      gibbsPartition U ≠ ⊤ → IsMinOn U univ x₀ → convexNormalizedPartition U x₀ ≤ J ^ d →
      let h₀ := min (1 / 2) (1 / (2 * (L : ℝ)))
      let P := (K * ((d : ℝ) + 1)) ^ d
      let W := Real.exp (P ^ 80)
      ∃ a c C cb : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < c ∧ 0 < C ∧ 0 < cb ∧
        C ≤ W ^ 40 ∧ c⁻¹ ≤ W ^ 3 ∧ ConvexUlaBounds U x₀ a c C cb h₀ := by
  let K := convexUlaDimensionBase L J
  obtain ⟨hK, hJK, hLK, hrad⟩ := convex_dimension_radius L hL J hJ
  change 10000 ≤ K at hK
  refine ⟨hK, hJK, hLK, ?_⟩
  intro d hd U x₀ hconv hU hLip hZ hMin hJd
  let P := (K * ((d : ℝ) + 1)) ^ d
  let η := convexCoercivityRate U L x₀
  have hKP : K ≤ P := by
    have h : K ≤ K * ((d : ℝ) + 1) :=
      le_mul_of_one_le_right (by linarith) (by simp)
    exact h.trans (le_self_pow₀ (by linarith) (NeZero.ne d))
  have hP := hK.trans hKP
  have hdP : (d : ℝ) ≤ P := by
    have h : (d : ℝ) + 1 ≤ K * ((d : ℝ) + 1) :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    exact (le_add_of_nonneg_right zero_le_one).trans
      (h.trans (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) (NeZero.ne d)))
  have he : Real.exp (d : ℝ) ≤ P := by
    rw [← Real.exp_one_pow]
    apply pow_le_pow_left₀ (by positivity)
    exact le_trans (by linarith [Real.exp_one_lt_three] : Real.exp 1 ≤ K)
      (le_mul_of_one_le_right (by linarith) (by simp))
  obtain ⟨hR, hv⟩ := hrad d U x₀ hJd
  have hr : η⁻¹ ≤ P := by
    unfold η convexCoercivityRate
    rw [inv_inv]
    exact hR
  have hR₁ : 1 ≤ convexCoercivityRadius U L x₀ := by
    unfold convexCoercivityRadius convexNormalizedPartition
    apply le_add_of_nonneg_right
    positivity
  have hη : 0 < η := inv_pos.mpr (zero_lt_one.trans_le hR₁)
  have hη₁ : η ≤ 1 := inv_le_one_of_one_le₀ hR₁
  have hLP := hLK.trans hKP
  obtain ⟨hB, hB₁, hM, hM₁, hg, hg₁, hgi⟩ :=
    convex_dimension_drift d L η P hη hη₁ hP hdP he hr
  obtain ⟨hβ, hβ₁, hq, hq₁, hqi⟩ :=
    convex_dimension_secant d x₀ L η P _ _ hη hη₁ hP hdP hr hLP
      hv hB hB₁ hg hg₁ hgi
  obtain ⟨hCup, hT⟩ :=
    convex_dimension_constants d L hη hη₁ hr hP hdP hLP hβ hβ₁ hq hq₁ hqi hM hM₁
  have hmain :=
    convex_gibbs_ula_first_order_explicit_gradient_moment U L hL hconv hU hLip hZ x₀ hMin
  rw [finrank_euclideanSpace_fin] at hmain
  obtain ⟨ha, _, hc, hC, hcb, hb⟩ := hmain
  refine ⟨_, _, _, _, ha, by change η / 128 ≤ 1; linarith only [hη₁], hc, hC, hcb,
    hCup, hT, ?_⟩
  rw [← convex_gibbs_ula_max_step_eq U L x₀]
  exact hb

/-- A deterministic start, one fixed step and absolute Euclidean W₂ accuracy at
every subsequent iterate. K depends only on the displayed smoothness and scale
bounds, and the admissible step ceiling is independent of the dimension. -/
theorem convex_gibbs_ula_dimension_iteration (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (J : ℝ) (hJ : 1 ≤ J) :
    let K := convexUlaDimensionBase L J
    ∀ (d : ℕ) [NeZero d] (U : E d → ℝ) (x x₀ : E d),
      ConvexOn ℝ univ U → Differentiable ℝ U → LipschitzWith L (gradient U) →
      gibbsPartition U ≠ ⊤ → IsMinOn U univ x₀ → convexNormalizedPartition U x₀ ≤ J ^ d →
      ‖x - x₀‖ ≤ J ^ d →
      let h₀ := min (1 / 2) (1 / (2 * (L : ℝ)))
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        let h := convexUlaAccuracyStep h₀ C ε
        0 < h ∧ h ≤ h₀ ∧ ∀ n ≥ convexUlaDimensionCount K d ε,
          wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≠ ⊤ ∧
          wasserstein2Real ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤ ε := by
  intro K
  obtain ⟨hK, hJK, hLK, hbd⟩ := convex_gibbs_ula_dimension_bounds L hL J hJ
  change 10000 ≤ K at hK
  change J ≤ K at hJK
  change (L : ℝ) ≤ K at hLK
  intro d hd U x x₀ hconv hU hLip hZ hMin hJd hx
  let P := (K * ((d : ℝ) + 1)) ^ d
  let h₀ := min (1 / 2) (1 / (2 * (L : ℝ)))
  have hh₀ : 0 < h₀ := lt_min (by norm_num) (by positivity)
  have hKD : K ≤ K * ((d : ℝ) + 1) := le_mul_of_one_le_right (by linarith) (by simp)
  have hKP : K ≤ P := hKD.trans (le_self_pow₀ (by linarith) (NeZero.ne d))
  have hP := hK.trans hKP
  have hstep : 1 / h₀ ≤ P ^ 2 := by
    apply (div_le_iff₀ hh₀).2
    unfold h₀
    rw [mul_min_of_nonneg _ _ (sq_nonneg P), le_min_iff, mul_one_div]
    constructor
    · nlinarith
    · rw [mul_one_div]
      apply (le_div_iff₀ (by positivity)).2
      nlinarith only [hP, hLK, hKP]
  have hdist : ‖x - x₀‖ ≤ P := hx.trans
    (pow_le_pow_left₀ (by linarith) (hJK.trans hKD) d)
  obtain ⟨a, c, C, cb, _, ha, hc, hC, _, hC₁, hT₁, hb⟩ :=
    hbd d U x₀ hconv hU hLip hZ hMin hJd
  refine ⟨C, hC, ?_⟩
  intro ε hε hε₁
  refine ⟨lt_min hh₀ (by positivity), min_le_left _ _, ?_⟩
  intro n hn
  exact (hb.iteration hh₀ hc hC hε).1 x n
    ((dimension_count_le hP hstep hC hC₁ (inv_pos.mpr hc).le hT₁ ha
      (norm_nonneg _) hdist hε hε₁).trans hn)

/-- Scale reported by the dimension bound for an arbitrary point start. -/
def convexUlaPointScale {d : ℕ} (U : E d → ℝ) (x x₀ : E d) : ℝ :=
  (max 1 (max (convexNormalizedPartition U x₀) ‖x - x₀‖)) ^ (d : ℝ)⁻¹

/-- Dimension estimate under the original convex, smooth, finite-partition
hypotheses. The starting point x is arbitrary and fixed before selecting a center. -/
theorem convex_gibbs_ula_cold_start (d : ℕ) [NeZero d] (U : E d → ℝ) (x : E d)
    (L : ℝ≥0) (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U)
    (hU : Differentiable ℝ U) (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) :
    ∃ x₀ : E d, IsMinOn U univ x₀ ∧
      let K := convexUlaDimensionBase L (convexUlaPointScale U x x₀)
      let h₀ := min (1 / 2) (1 / (2 * (L : ℝ)))
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        let h := convexUlaAccuracyStep h₀ C ε
        0 < h ∧ h ≤ h₀ ∧ ∀ n ≥ convexUlaDimensionCount K d ε,
          wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≠ ⊤ ∧
          wasserstein2Real ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤ ε := by
  obtain ⟨x₀, hmin⟩ := convex_gibbs_exists_minimizer U hU.continuous hconv hZ
  have hm : IsMinOn U univ x₀ := fun y _ ↦ hmin y
  let J := convexUlaPointScale U x x₀
  have hJ : 1 ≤ J := Real.one_le_rpow (le_max_left _ _) (by positivity)
  have hpow : J ^ d = max 1 (max (convexNormalizedPartition U x₀) ‖x - x₀‖) :=
    Real.rpow_inv_natCast_pow (by positivity) (NeZero.ne d)
  refine ⟨x₀, hm, convex_gibbs_ula_dimension_iteration L hL J hJ d U x x₀
    hconv hU hLip hZ hm ?_ ?_⟩
  · rw [hpow]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · rw [hpow]
    exact (le_max_right _ _).trans (le_max_right _ _)

end ULA.Convex
