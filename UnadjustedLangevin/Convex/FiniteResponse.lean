import UnadjustedLangevin.Convex.GibbsRelaxation
import UnadjustedLangevin.Convex.AsymptoticCountScalar

set_option linter.style.header false

/-! # Approximating the two scales by finite-time distances

All comparisons use the given fixed-step kernel. The orbit of the Gibbs
law is an analytical quantity, not an initialization of the sampler.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ULA.Convex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Normalized displacement of the target by a finite block of physical duration T. -/
def blockResponse (U : E → ℝ) (T h : ℝ) : ℝ :=
  wasserstein2Real ((ulaLawStep U h)^[⌈T / h⌉₊] (gibbsMeasure U)) (gibbsMeasure U) / h

/-- Separation between two finite-time laws using the same step. -/
def coldSeparation (U : E → ℝ) (x : E) (h : ℝ) (n : ℕ) : ℝ :=
  wasserstein2Real ((ulaLawStep U h)^[n] (Measure.dirac x))
    ((ulaLawStep U h)^[n] (gibbsMeasure U))

/-- Bias divided by the step for a family of probability laws. -/
def scaledBias (U : E → ℝ) (ν : ℝ → ProbabilityMeasure E) (h : ℝ) : ℝ :=
  wasserstein2Real (ν h) (gibbsMeasure U) / h

private lemma change_endpoint (μ π ρ : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] [IsProbabilityMeasure ρ]
    (hf : wasserstein2 μ π ≠ ⊤) {δ : ℝ} (hd : 0 ≤ δ)
    (hc : wasserstein2 ρ π ≤ ENNReal.ofReal δ) :
    |wasserstein2Real μ ρ - wasserstein2Real μ π| ≤ δ := by
  have hr := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc
  have hr' : wasserstein2 π ρ ≠ ⊤ := by rw [WassersteinMixing.wasserstein2_symm]; exact hr
  have h₁ := WassersteinMixing.wasserstein2Real_triangle μ π ρ hf hr'
  have h₂ := WassersteinMixing.wasserstein2Real_triangle μ ρ π
    (WassersteinMixing.wasserstein2_triangle_finite _ _ _ hf hr') hr
  rw [WassersteinMixing.wasserstein2Real_symm π ρ] at h₁
  have hh : wasserstein2Real ρ π ≤ δ := ENNReal.toReal_le_of_le_ofReal hd hc
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable [NeZero d]

/-- A1 supplies a stationary family with a strictly positive and bounded
scaled bias. Its values outside a neighborhood of zero do not enter any limit. -/
theorem A1.ula_bias_family {U : E → ℝ} (hu : A1 U) :
    ∃ ν : ℝ → ProbabilityMeasure E, ∃ b B : ℝ, 0 < b ∧ 0 < B ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ulaLawStep U h (ν h) = ν h ∧
        wasserstein2 (ν h) (gibbsMeasure U) ≠ ⊤ ∧ b ≤ scaledBias U ν h ∧
        scaledBias U ν h ≤ B := by
  classical
  obtain ⟨b, B, _, _, _, _, H, hb, hB, _, _, _, _, hH, hw⟩ := (hu.ula_bounds 0).1
  let ν (h : ℝ) : ProbabilityMeasure E :=
    if h' : 0 < h ∧ h ≤ H then (hw h h'.1 h'.2).choose else ⟨Measure.dirac 0, inferInstance⟩
  refine ⟨ν, b, B, hb, hB, ?_⟩
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hid.eventually_le_const hH] with h hh he
  have hh' : 0 < h := hh
  have hgood : 0 < h ∧ h ≤ H := ⟨hh', he⟩
  have heq : ν h = (hw h hgood.1 hgood.2).choose := dite_eq_left hgood
  obtain ⟨hInv, _, hlow, hup, _⟩ := (hw h hgood.1 hgood.2).choose_spec
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  unfold scaledBias
  rw [heq]
  refine ⟨hInv, hf, (le_div_iff₀ hh').mpr ?_, (div_le_iff₀ hh').mpr ?_⟩
  · have ht := ENNReal.toReal_mono hf hlow
    rw [ENNReal.toReal_ofReal (by positivity)] at ht
    exact ht
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) hup

/-- After a bounded physical time the discrepancy from using a finite
Gibbs orbit as the invariant endpoint is smaller than any prescribed
multiple of h. The time is independent of the step. -/
theorem A1.ula_finite_response {U : E → ℝ} (hu : A1 U) (x : E)
    (ν : ℝ → ProbabilityMeasure E)
    (hinv : ∀ᶠ h in 𝓝[>] (0 : ℝ), ulaLawStep U h (ν h) = ν h)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (∀ t : ℝ, T ≤ t → |blockResponse U t h - scaledBias U ν h| ≤ δ) ∧
      (∀ n : ℕ, T ≤ (n : ℝ) * h →
        |coldSeparation U x h n -
         wasserstein2Real ((ulaLawStep U h)^[n] (Measure.dirac x)) (ν h)| ≤ δ * h) := by
  obtain ⟨H, hH, hrel⟩ := hu.ula_relative_bias
  obtain ⟨ρ, b, B, _, hB, he⟩ := hu.ula_bias_family
  obtain ⟨_, _, H', _, _, hH', hmix⟩ := hu.ula_invariant_mixing x
  obtain ⟨k, hg⟩ := hrel (δ / B) (by positivity)
  obtain ⟨_, hd, ⟨L, _, hl⟩, hz⟩ := hu
  have := isProbabilityMeasure_gibbs_of_finite_partition U hd.continuous hz
  refine ⟨2 * k, by positivity, ?_⟩
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hid.eventually_le_const hH,
    hid.eventually_le_const hH', hid.eventually_le_const zero_lt_one,
    hinv, he] with h hh he₁ he₂ he₃ hν hρ
  have hh' : 0 < h := hh
  obtain ⟨πh, _, huniq, hgap⟩ := hg h hh' he₁
  have heq := huniq (ν h) hν
  have heq' := (huniq (ρ h) hρ.1).trans heq.symm
  rw [← heq] at hgap
  have hf := hρ.2.1
  have hb := hρ.2.2.2
  unfold scaledBias at hb
  rw [heq'] at hf hb
  have hgap' (n : ℕ) (hn : 2 * (k:ℝ) ≤ (n:ℝ) * h) :
      wasserstein2 ((ulaLawStep U h)^[n] (gibbsMeasure U)) (ν h) ≤ ENNReal.ofReal (δ*h) := by
    have htime := (convex_ula_block_length_bounds hh' he₃).2.2
    have hm : convexUlaBlockLength h * k ≤ n := by
      have hn' : ((convexUlaBlockLength h * k : ℕ) : ℝ) ≤ n := by
        rw [Nat.cast_mul]
        apply (mul_le_mul_iff_left₀ hh').mp
        linarith only [hn, mul_le_mul_of_nonneg_right htime (Nat.cast_nonneg k)]
      exact_mod_cast hn'
    refine (hgap n hm).trans ?_
    rw [← ENNReal.ofReal_toReal hf, ← ENNReal.ofReal_mul (by positivity : 0 ≤ δ / B)]
    apply ENNReal.ofReal_le_ofReal
    have hbr := (div_le_iff₀ hh').mp hb
    exact (mul_le_mul_of_nonneg_left hbr (by positivity : 0 ≤ δ / B)).trans_eq
      (by field_simp)
  constructor
  · intro t ht
    let n := ⌈t / h⌉₊
    have hn : t ≤ (n:ℝ) * h := (div_le_iff₀ hh').mp (Nat.le_ceil _)
    have := ulaLawStep_iterate_isProbability U L hl h (gibbsMeasure U) n
    have hf' : wasserstein2 (gibbsMeasure U) (ν h) ≠ ⊤ := by
      rw [WassersteinMixing.wasserstein2_symm]; exact hf
    have he := change_endpoint (gibbsMeasure U) (ν h) _ hf' (by positivity)
      (hgap' n (ht.trans hn))
    rw [WassersteinMixing.wasserstein2Real_symm (gibbsMeasure U),
      WassersteinMixing.wasserstein2Real_symm (gibbsMeasure U)] at he
    unfold blockResponse scaledBias
    rw [← sub_div, abs_div, abs_of_pos hh', div_le_iff₀ hh']
    exact he
  · intro n hn
    have := ulaLawStep_iterate_isProbability U L hl h (gibbsMeasure U) n
    have := ulaLawStep_iterate_isProbability U L hl h (Measure.dirac x) n
    exact change_endpoint _ _ _ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hmix h hh' he₂ (ν h) hν n)) (by positivity) (hgap' n hn)

end ULA.Convex
