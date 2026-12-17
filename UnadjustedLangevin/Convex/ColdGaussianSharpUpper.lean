import UnadjustedLangevin.Convex.ColdGaussianCoupling
import UnadjustedLangevin.Convex.ColdGaussianSharpLower
import UnadjustedLangevin.Convex.DimensionGaussian

set_option linter.style.header false

/-! # Matching cold-start bounds for the anisotropic Gaussian example

Take one fixed step ε / (2√d) and start at the prescribed origin. Combining
the explicit invariant-law coupling and the slow-time lower bound gives the
least persistent-accuracy count up to universal constants. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ULA.Convex

private theorem coldGaussian_four (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    4 ≤ (2 : ℝ) ^ (k + 2) / ε := by
  refine (le_div_iff₀ hε).mpr ?_
  apply le_trans (by linarith : 4 * ε ≤ 2 ^ 2)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem coldGaussian_prefactor (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    4 * ((k : ℝ) + 2) / coldGaussianAlpha k ≤
      ((2 : ℝ) ^ (k + 2) / ε) ^ 5 * (ε / 2) := by
  let σ := (2 : ℝ) ^ (k + 2)
  let z := σ / ε
  have hσ : 0 < σ := by unfold σ; positivity
  have hσ₂ : σ ^ 2 = (4 : ℝ) ^ (k + 2) := by unfold σ; rw [sq, ← mul_pow]; norm_num
  have hz : 4 ≤ z := coldGaussian_four k hε hε₁
  have hσz : σ ≤ z := (le_div_iff₀ hε).mpr (mul_le_of_le_one_right hσ.le hε₁)
  have hd : (k : ℝ) + 2 ≤ σ := by
    unfold σ
    exact_mod_cast (Nat.lt_two_pow_self (n := k + 2)).le
  have h8 : 8 ≤ z ^ 2 := by nlinarith only [hz]
  rw [coldGaussianAlpha, one_div, div_inv_eq_mul, ← hσ₂, ← div_le_iff₀ (by positivity : 0 < ε / 2)]
  calc
    _ = 8 * ((k : ℝ) + 2) * σ * z := by unfold z; field_simp; ring
    _ ≤ z ^ 2 * z * z * z := by
      have hz₀ : 0 ≤ z := by linarith
      gcongr
      exact hd.trans hσz
    _ = _ := by change _ = z ^ 5; ring

private theorem coldGaussian_relax (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (n : ℕ) (hn : 10 * (4 : ℝ) ^ (k + 2) * Real.sqrt ((k : ℝ) + 2) *
      Real.log ((2 : ℝ) ^ (k + 2) / ε) / ε ≤ (n : ℝ)) :
    let h := ε / (2 * Real.sqrt ((k : ℝ) + 2))
    Real.exp (-(n : ℝ) * (h * coldGaussianAlpha k)) * (4 * ((k : ℝ) + 2) /
      coldGaussianAlpha k) ≤ ε / 2 := by
  intro h
  let z := (2 : ℝ) ^ (k + 2) / ε
  have hz : 0 < z := by unfold z; positivity
  have ha := coldGaussianAlpha_pos k
  have hh : 0 < h := by unfold h; positivity
  have hlog : (5 : ℕ) * Real.log z ≤ (n : ℝ) * (h * coldGaussianAlpha k) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hn (mul_pos hh ha).le)
    unfold h z coldGaussianAlpha
    norm_num
    exact le_of_eq (by field_simp; ring)
  rw [neg_mul, Real.exp_neg]
  refine (inv_mul_le_iff₀ (Real.exp_pos _)).mpr ?_
  apply (coldGaussian_prefactor k hε hε₁).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hpow := Real.exp_le_exp.mpr hlog
  rw [Real.exp_nat_mul, Real.exp_log hz] at hpow
  exact hpow

/-- A single fixed step suffices for every iterate after the stated threshold
on the displaced Gaussian example in dimension d = k + 2. -/
theorem coldGaussian_sharp_upper (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let h := ε / (2 * Real.sqrt ((k : ℝ) + 2))
    0 < h ∧ ∀ n : ℕ, 10 * (4 : ℝ) ^ (k + 2) * Real.sqrt ((k : ℝ) + 2) *
      Real.log ((2 : ℝ) ^ (k + 2) / ε) / ε ≤ (n : ℝ) →
      wasserstein2 ((ulaLawStep (coldGaussianPotential k) h)^[n] (Measure.dirac 0))
        (gibbsMeasure (coldGaussianPotential k)) ≤ ENNReal.ofReal ε := by
  intro h
  let U := coldGaussianPotential k
  let π := gibbsMeasure U
  let ν := π.map (coldStretch k h)
  have hh : 0 < h := by unfold h; positivity
  have hs : 1 ≤ Real.sqrt ((k : ℝ) + 2) := Real.one_le_sqrt.mpr (by
    linarith only [Nat.cast_nonneg (α := ℝ) k])
  have h₁ : h ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨hh, fun n hn ↦ ?_⟩
  obtain ⟨hU, hLip, _, hZ⟩ := coldGaussianPotential_data k
  let : IsProbabilityMeasure π :=
    isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (coldStretch_measurable k h).aemeasurable).mpr (inferInstanceAs (IsProbabilityMeasure π))
  let : IsProbabilityMeasure ((ulaLawStep U h)^[n] (Measure.dirac 0)) :=
    ulaLawStep_iterate_isProbability U 1 hLip h (Measure.dirac 0) n
  change wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac 0)) π ≤ _
  apply (WassersteinMixing.wasserstein2_triangle _ ν π).trans
  have htr := (coldStretch_transient k hh h₁ n).trans
    (ENNReal.ofReal_le_ofReal (coldGaussian_relax k hε hε₁ n hn))
  have hb := coldStretch_bias k hh h₁
  rw [show h * Real.sqrt ((k : ℝ) + 2) = ε / 2 by unfold h; field_simp] at hb
  apply (add_le_add htr hb).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- Optimizing over all positive fixed steps, the least persistent-accuracy count
from the origin has matching bounds, including the √d factor and logarithm. -/
theorem coldGaussian_sharp_comparison (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ N : ℕ, IsLeast {n | coldUlaAccurateBy (coldGaussianPotential k) ε n} N ∧
      (4 : ℝ) ^ (k + 2) * Real.sqrt ((k : ℝ) + 2) * Real.log ((2 : ℝ) ^ (k + 2) / ε) /
        (160 * ε) ≤ (N : ℝ) ∧
      (N : ℝ) ≤ 11 * (4 : ℝ) ^ (k + 2) * Real.sqrt ((k : ℝ) + 2) *
        Real.log ((2 : ℝ) ^ (k + 2) / ε) / ε := by
  classical
  obtain ⟨hh, hacc⟩ := coldGaussian_sharp_upper k hε hε₁
  let t := 10 * (4 : ℝ) ^ (k + 2) * Real.sqrt ((k : ℝ) + 2) *
    Real.log ((2 : ℝ) ^ (k + 2) / ε) / ε
  have hsuff : coldUlaAccurateBy (coldGaussianPotential k) ε ⌈t⌉₊ :=
    ⟨_, hh, fun n hn ↦ hacc n ((Nat.le_ceil t).trans (Nat.cast_le.mpr hn))⟩
  have hex : ∃ n, coldUlaAccurateBy (coldGaussianPotential k) ε n := ⟨_, hsuff⟩
  have hleast : IsLeast {n | coldUlaAccurateBy (coldGaussianPotential k) ε n} (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun _ hn ↦ Nat.find_min' hex hn⟩
  obtain ⟨h, hh', hacc'⟩ := Nat.find_spec hex
  refine ⟨_, hleast, coldGaussian_sharp_count k hh' hε hε₁ _ hacc', ?_⟩
  have he : Real.exp 1 ≤ (2 : ℝ) ^ (k + 2) / ε := by
    linarith only [coldGaussian_four k hε hε₁, Real.exp_one_lt_three]
  have hl := Real.log_le_log (Real.exp_pos 1) he
  rw [Real.log_exp] at hl
  have hs : 1 ≤ Real.sqrt ((k : ℝ) + 2) := Real.one_le_sqrt.mpr (by
    linarith only [Nat.cast_nonneg (α := ℝ) k])
  have hq : 1 ≤ (4 : ℝ) ^ (k + 2) * Real.sqrt ((k : ℝ) + 2) *
      Real.log ((2 : ℝ) ^ (k + 2) / ε) / ε :=
    (one_le_div hε).mpr (hε₁.trans (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hs) hl))
  have ht : 0 ≤ t := by unfold t; rw [div_eq_mul_inv] at hq ⊢; linarith only [hq]
  apply (Nat.cast_le.mpr (Nat.find_min' hex hsuff)).trans
  apply (Nat.ceil_lt_add_one ht).le.trans
  unfold t
  simp only [div_eq_mul_inv] at hq ⊢
  linarith only [hq]

end ULA.Convex
