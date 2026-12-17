import UnadjustedLangevin.Convex.ColdGaussianSharpUpper
import UnadjustedLangevin.Convex.PairComplexity

set_option linter.style.header false

/-! # Worst-case persistent accuracy for ordinary ULA from the origin

A uniform iteration budget must work on every target in the same scale class.
The positive fixed step is allowed to depend on the target and tolerance.
The lower bound is witnessed by the displaced Gaussian family. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace ULA.Convex
local notation:max "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Per-dimension bound on normalized partition and cold-start displacement. -/
def coldMinimaxScale : ℝ := 2 * Real.sqrt (2 * Real.pi)

/-- The origin is the initial point. A minimizer serves only to measure scale. -/
def coldMinimaxAdmissible {d : ℕ} (U : E d → ℝ) : Prop :=
  ConvexOn ℝ univ U ∧ Differentiable ℝ U ∧ LipschitzWith 1 (gradient U) ∧
    gibbsPartition U ≠ ⊤ ∧ ∃ c, IsMinOn U univ c ∧
      convexNormalizedPartition U c ≤ coldMinimaxScale ^ d ∧
      ‖(0 : E d) - c‖ ≤ coldMinimaxScale ^ d

/-- For every target, some fixed positive step achieves absolute W₂ error at
most ε at the indicated count and every later iterate. -/
def coldMinimaxBudgets (d : ℕ) (ε : ℝ) : Set ℕ :=
  {N | ∀ U : E d → ℝ, coldMinimaxAdmissible U → coldUlaAccurateBy U ε N}

private theorem coldMinimaxScale_one : 1 ≤ coldMinimaxScale := by
  have hs : 1 ≤ Real.sqrt (2 * Real.pi) :=
    Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  unfold coldMinimaxScale
  linarith only [hs]

private theorem coldMinimax_count_upper (d : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    (pairCount ((10000 : ℝ) ^ d) ε : ℝ) ≤
      2 * (10000 : ℝ) ^ (111 * d) * (1 + Real.log (1 / ε)) / ε := by
  have hW : 1 ≤ 1 + Real.log (1 / ε) := by
    exact le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hε).mpr hε₁))
  have hP : 1 ≤ ((10000 : ℝ) ^ d) ^ 111 / ε :=
    (one_le_div hε).mpr (hε₁.trans (one_le_pow₀ (one_le_pow₀ (by norm_num))))
  have hq := one_le_mul_of_one_le_of_one_le hP hW
  unfold pairCount
  apply (Nat.ceil_lt_add_one (zero_le_one.trans hq)).le.trans
  rw [Nat.mul_comm 111 d, pow_mul]
  simp only [div_eq_mul_inv] at hq ⊢
  linarith only [hq]

/-- The smallest worst-case cold-start budget, with both sides expressed
solely in d = k + 2 and ε. The class has unit gradient Lipschitz bound and
scale J = 2√(2π). -/
theorem cold_minimax_count (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ N : ℕ, IsLeast (coldMinimaxBudgets (k + 2) ε) N ∧
      (4 : ℝ) ^ (k + 2) * Real.sqrt ((k : ℝ) + 2) * Real.log ((2 : ℝ) ^ (k + 2) / ε) /
        (160 * ε) ≤ (N : ℝ) ∧
      (N : ℝ) ≤ 2 * (10000 : ℝ) ^ (111 * (k + 2)) * (1 + Real.log (1 / ε)) / ε := by
  classical
  have hsuff : pairCount ((10000 : ℝ) ^ (k + 2)) ε ∈ coldMinimaxBudgets (k + 2) ε := by
    rintro U ⟨hconv, hU, hLip, hZ, c, hm, hpart, hx⟩
    obtain ⟨hh, _, hacc⟩ := convex_gibbs_ula_pair_count 1 (by norm_num) coldMinimaxScale
      coldMinimaxScale_one (k + 2) U c 0 hconv hU hLip hZ hm hpart hx hε hε₁
    rw [← gaussian_single_exp_base]
    exact ⟨_, hh, hacc⟩
  have hex : ∃ N, N ∈ coldMinimaxBudgets (k + 2) ε := ⟨_, hsuff⟩
  have hleast : IsLeast (coldMinimaxBudgets (k + 2) ε) (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun _ hn ↦ Nat.find_min' hex hn⟩
  obtain ⟨c, hm, hx, hpart⟩ := coldGaussianPotential_scale k
  obtain ⟨hU, hLip, hconv, hZ⟩ := coldGaussianPotential_data k
  have hadm : coldMinimaxAdmissible (coldGaussianPotential k) :=
    ⟨hconv, hU, hLip, hZ, c, hm, hpart.le, hx.le.trans (one_le_pow₀ coldMinimaxScale_one)⟩
  obtain ⟨h, hh, hacc⟩ := hleast.1 (coldGaussianPotential k) hadm
  refine ⟨_, hleast, coldGaussian_sharp_count k hh hε hε₁ _ hacc, ?_⟩
  exact (Nat.cast_le.mpr (hleast.2 hsuff)).trans (coldMinimax_count_upper _ hε hε₁)

private theorem cold_minimax_rescale (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ N : ℕ, IsLeast (coldMinimaxBudgets (k + 2) ε) N ∧
      (4 : ℝ) ^ (k + 2) ≤ 160 * (N : ℝ) * ε / (1 + Real.log (1 / ε)) ∧
      160 * (N : ℝ) * ε / (1 + Real.log (1 / ε)) ≤ (10000 : ℝ) ^ (112 * (k + 2)) := by
  obtain ⟨N, hleast, hlo, hup⟩ := cold_minimax_count k hε hε₁
  have hW : 0 < 1 + Real.log (1 / ε) := add_pos_of_pos_of_nonneg zero_lt_one
    (Real.log_nonneg ((one_le_div hε).mpr hε₁))
  refine ⟨N, hleast, (le_div_iff₀ hW).mpr ?_, (div_le_iff₀ hW).mpr ?_⟩
  · have hpow : Real.exp 1 ≤ (2 : ℝ) ^ (k + 2) := by
      refine le_trans (by linarith only [Real.exp_one_lt_three] : Real.exp 1 ≤ 2 ^ 2) ?_
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hl := Real.log_le_log (Real.exp_pos 1) hpow
    rw [Real.log_exp] at hl
    have hlog : 1 + Real.log (1 / ε) ≤ Real.log ((2 : ℝ) ^ (k + 2) / ε) := by
      rw [Real.log_div (by norm_num) hε.ne', Real.log_one, Real.log_div (by positivity) hε.ne']
      linarith only [hl]
    have hs : 1 ≤ Real.sqrt ((k : ℝ) + 2) := Real.one_le_sqrt.mpr (by
      linarith only [Nat.cast_nonneg (α := ℝ) k])
    have hm := mul_le_mul (le_mul_of_one_le_right (by positivity : 0 ≤ (4 : ℝ) ^ (k + 2)) hs)
      hlog hW.le (by positivity)
    exact hm.trans (((div_le_iff₀ (by positivity)).mp hlo).trans_eq (by ring))
  · have hP : 320 ≤ (10000 : ℝ) ^ (k + 2) := by
      apply le_trans (by norm_num : (320 : ℝ) ≤ 10000)
      exact le_self_pow₀ (by norm_num) (by omega)
    have hu := (le_div_iff₀ hε).mp hup
    rw [show 112 * (k + 2) = (k + 2) + 111 * (k + 2) by omega, pow_add]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hP (by positivity : 0 ≤ (10000 : ℝ) ^ (111 * (k + 2)))) hW.le)
    linarith only [hu]

private theorem cold_log_range {d : ℕ} {x : ℝ} (hl : Real.exp d ≤ x)
    (hu : x ≤ (10000 : ℝ) ^ (112 * d)) :
    (d : ℝ) ≤ Real.log x ∧ Real.log x ≤ (112 * Real.log 10000) * (d : ℝ) := by
  have hlo := Real.log_le_log (Real.exp_pos _) hl
  have hup := Real.log_le_log ((Real.exp_pos _).trans_le hl) hu
  rw [Real.log_exp] at hlo
  rw [Real.log_pow] at hup
  push_cast at hup
  exact ⟨hlo, hup.trans_eq (by ring)⟩

/-- A two-sided linear bound on the logarithm of the normalized least budget
holds uniformly for every dimension d = k + 2 and every 0 < ε ≤ 1. -/
theorem cold_minimax_log (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ N : ℕ, IsLeast (coldMinimaxBudgets (k + 2) ε) N ∧
      (k : ℝ) + 2 ≤ Real.log (160 * (N : ℝ) * ε / (1 + Real.log (1 / ε))) ∧
      Real.log (160 * (N : ℝ) * ε / (1 + Real.log (1 / ε))) ≤
        (112 * Real.log 10000) * ((k : ℝ) + 2) := by
  obtain ⟨N, hleast, hlo, hup⟩ := cold_minimax_rescale k hε hε₁
  have he : Real.exp ((k + 2 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (k + 2) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith only [Real.exp_one_lt_three]) _
  refine ⟨N, hleast, ?_⟩
  simpa only [Nat.cast_add, Nat.cast_ofNat] using cold_log_range (he.trans hlo) hup

/-- From dimension 18 on, the same linear bounds hold for the logarithm
of Nε/(1 + log(1/ε)) itself. All constants are independent of d and ε. -/
theorem cold_minimax_log_unscaled (d : ℕ) (hd : 18 ≤ d) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ N : ℕ, IsLeast (coldMinimaxBudgets d ε) N ∧
      (d : ℝ) ≤ Real.log ((N : ℝ) * ε / (1 + Real.log (1 / ε))) ∧
      Real.log ((N : ℝ) * ε / (1 + Real.log (1 / ε))) ≤
        (112 * Real.log 10000) * (d : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  obtain ⟨N, hleast, hlo, hup⟩ := cold_minimax_rescale k hε hε₁
  have hpow : 160 ≤ ((4 : ℝ) / 3) ^ (k + 2) :=
    (by norm_num : (160 : ℝ) ≤ (4 / 3) ^ 18).trans (pow_le_pow_right₀ (by norm_num) hd)
  rw [div_pow, le_div_iff₀ (by positivity)] at hpow
  have he : Real.exp ((k + 2 : ℕ) : ℝ) ≤ (3 : ℝ) ^ (k + 2) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
  rw [mul_assoc, mul_div_assoc] at hlo hup
  have hlow : Real.exp ((k + 2 : ℕ) : ℝ) ≤ (N : ℝ) * ε / (1 + Real.log (1 / ε)) :=
    he.trans (le_of_mul_le_mul_left (hpow.trans hlo) (by norm_num))
  refine ⟨N, hleast, cold_log_range hlow ?_⟩
  exact (le_mul_of_one_le_left ((Real.exp_pos _).le.trans hlow)
    (by norm_num : (1 : ℝ) ≤ 160)).trans hup

end ULA.Convex
