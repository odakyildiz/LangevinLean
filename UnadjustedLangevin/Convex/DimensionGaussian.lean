import UnadjustedLangevin.Convex.DimensionIteration
import UnadjustedLangevin.Convex.ColdGaussianExample
import UnadjustedLangevin.Convex.SingleExpIteration

set_option linter.style.header false

/-! # Comparing the cold-start bounds at identical target scales -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

/-- The same step must work at every iterate from N onward. -/
def coldUlaAccurateBy {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) (N : ℕ) : Prop :=
  ∃ h : ℝ, 0 < h ∧ ∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac 0))
    (gibbsMeasure U) ≤ ENNReal.ofReal ε

private theorem gaussian_dimension_base :
    convexUlaDimensionBase 1 (2 * Real.sqrt (2 * Real.pi)) = 10000 := by
  have h₁ : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have h₂ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have h₃ : Real.sqrt (2 * Real.pi) ≤ 3 :=
    (Real.sqrt_le_left (by norm_num)).2 (by linarith [Real.pi_le_four])
  have hi : (Real.sqrt 2 / 2)⁻¹ ≤ 2 := by
    rw [inv_div]
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  unfold convexUlaDimensionBase
  simp only [NNReal.coe_one, div_one, max_eq_left (show (1 : ℝ) ≤ 10000 by norm_num)]
  apply max_eq_left
  have hm : max 1 (Real.sqrt 2 / 2)⁻¹ ≤ 2 := max_le (by norm_num) hi
  calc
    _ ≤ (1 + 2 * 2 * 3) * (2 * 3 * 2 : ℝ) := by
      have he := Real.exp_one_lt_three.le
      gcongr
    _ ≤ _ := by norm_num

/-- In every dimension d = k+2, the least cold-start count over all fixed
positive steps lies between the exponential lower bound and the general
compact-set upper bound at L = 1 and J = 2√(2π). -/
theorem coldGaussian_dimension_comparison (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ N : ℕ, IsLeast {n | coldUlaAccurateBy (coldGaussianPotential k) ε n} N ∧
      (4 : ℝ) ^ (k + 2) / (32 * ε) ≤ (N : ℝ) ∧
      N ≤ convexUlaDimensionCount 10000 (k + 2) ε := by
  classical
  let J := 2 * Real.sqrt (2 * Real.pi)
  have hJ : 1 ≤ J := by
    have hs : 1 ≤ Real.sqrt (2 * Real.pi) :=
      Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
    unfold J
    linarith
  obtain ⟨c, hm, hx, hZ⟩ := coldGaussianPotential_scale k
  obtain ⟨hU, hLip, hconv, hz⟩ := coldGaussianPotential_data k
  obtain ⟨C, _, hstep⟩ := convex_gibbs_ula_dimension_iteration 1 (by norm_num) J hJ
    (k + 2) (coldGaussianPotential k) 0 c hconv hU hLip hz hm hZ.le
      (hx.le.trans (one_le_pow₀ hJ))
  obtain ⟨hh, _, hacc⟩ := hstep ε hε hε₁
  have hsuff : coldUlaAccurateBy (coldGaussianPotential k) ε
      (convexUlaDimensionCount 10000 (k + 2) ε) := by
    rw [← gaussian_dimension_base]
    refine ⟨_, hh, ?_⟩
    intro n hn
    obtain ⟨hf, hle⟩ := hacc n hn
    exact (ENNReal.ofReal_toReal hf).symm.le.trans (ENNReal.ofReal_le_ofReal hle)
  have hex : ∃ n, coldUlaAccurateBy (coldGaussianPotential k) ε n := ⟨_, hsuff⟩
  have hleast : IsLeast {n | coldUlaAccurateBy (coldGaussianPotential k) ε n} (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun _ hn ↦ Nat.find_min' hex hn⟩
  obtain ⟨h, hh', hacc'⟩ := Nat.find_spec hex
  exact ⟨_, hleast, coldGaussian_exponential_count k hh' hε hε₁ _ hacc', Nat.find_min' hex hsuff⟩

theorem gaussian_single_exp_base :
    convexUlaSingleExpBase 1 (2 * Real.sqrt (2 * Real.pi)) = 10000 := by
  have h₁ : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have h₂ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have h₃ : Real.sqrt (2 * Real.pi) ≤ 3 :=
    (Real.sqrt_le_left (by norm_num)).2 (by linarith [Real.pi_le_four])
  have hm : max 1 (2 / Real.sqrt 2) ≤ 2 :=
    max_le (by norm_num) ((div_le_iff₀ (by positivity)).2 (by linarith))
  unfold convexUlaSingleExpBase
  have hJ : 2 * Real.sqrt (2 * Real.pi) ≤ 10000 := by linarith
  simp only [NNReal.coe_one, div_one, max_eq_left hJ]
  apply max_eq_left
  refine max_le (by norm_num) ?_
  calc
    _ ≤ 2 * (1 + 2 * 2) * 3 * (2 * 3) * (2 : ℝ) := by
      have he := Real.exp_one_lt_three.le
      gcongr
    _ ≤ _ := by norm_num

/-- On this Gaussian family with L = 1 and J = 2√(2π), the least number of
iterations for a single positive step from the prescribed origin is bounded
above and below by single exponentials in d = k+2, with first-order accuracy
dependence up to logarithms. -/
theorem coldGaussian_single_exp_comparison (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ N : ℕ, IsLeast {n | coldUlaAccurateBy (coldGaussianPotential k) ε n} N ∧
      (4 : ℝ) ^ (k + 2) / (32 * ε) ≤ (N : ℝ) ∧
      N ≤ singleExpCount ((10000 : ℝ) ^ (k + 2)) ε := by
  classical
  let J := 2 * Real.sqrt (2 * Real.pi)
  have hJ : 1 ≤ J := by
    have hs : 1 ≤ Real.sqrt (2 * Real.pi) :=
      Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
    unfold J
    linarith
  obtain ⟨c, hm, hx, hZ⟩ := coldGaussianPotential_scale k
  obtain ⟨hU, hLip, hconv, hz⟩ := coldGaussianPotential_data k
  obtain ⟨hh, _, ν, _, _, hacc⟩ := convex_gibbs_ula_single_exp 1 (by norm_num) J hJ
    (k + 2) (coldGaussianPotential k) c 0 hconv hU hLip hz hm hZ.le
      (hx.le.trans (one_le_pow₀ hJ)) hε hε₁
  have hsuff : coldUlaAccurateBy (coldGaussianPotential k) ε
      (singleExpCount ((10000 : ℝ) ^ (k + 2)) ε) := by
    rw [← gaussian_single_exp_base]
    exact ⟨_, hh, fun n hn ↦ (hacc n hn).2⟩
  have hex : ∃ n, coldUlaAccurateBy (coldGaussianPotential k) ε n := ⟨_, hsuff⟩
  have hleast : IsLeast {n | coldUlaAccurateBy (coldGaussianPotential k) ε n} (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun _ hn ↦ Nat.find_min' hex hn⟩
  obtain ⟨h, hh', hacc'⟩ := Nat.find_spec hex
  exact ⟨_, hleast, coldGaussian_exponential_count k hh' hε hε₁ _ hacc', Nat.find_min' hex hsuff⟩

end ULA.Convex
