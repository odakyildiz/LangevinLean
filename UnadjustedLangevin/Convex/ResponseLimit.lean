import UnadjustedLangevin.Convex.FiniteResponse

set_option linter.style.header false

/-! # Determining a first-order bias coefficient from fixed physical times -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ULA.Convex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Large-time limit, allowing the step threshold to depend on each fixed T.
No invariant measure is used in this condition. -/
def ResponseLimit (U : E → ℝ) (b : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ T in atTop, ∀ᶠ h in 𝓝[>] (0 : ℝ),
    |blockResponse U T h - b| < δ

variable [NeZero d]

/-- An exact criterion for the stationary coefficient in terms of finite
blocks. The forward implication even gives a uniform step threshold. -/
theorem A1.ula_bias_limit_iff {U : E → ℝ} (hu : A1 U)
    (ν : ℝ → ProbabilityMeasure E)
    (hinv : ∀ᶠ h in 𝓝[>] (0 : ℝ), ulaLawStep U h (ν h) = ν h) (b : ℝ) :
    Tendsto (scaledBias U ν) (𝓝[>] 0) (𝓝 b) ↔ ResponseLimit U b := by
  constructor
  · intro ht δ hδ
    obtain ⟨T, _, hr⟩ := hu.ula_finite_response 0 ν hinv (δ / 2) (by positivity)
    filter_upwards [eventually_ge_atTop T] with t he
    filter_upwards [hr, Metric.tendsto_nhds.mp ht (δ / 2) (by positivity)] with h hh hb
    rw [Real.dist_eq] at hb
    exact (abs_sub_le _ (scaledBias U ν h) _).trans_lt (by linarith only [hh.1 t he, hb])
  · intro ht
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    obtain ⟨T, _, hr⟩ := hu.ula_finite_response 0 ν hinv (δ / 2) (by positivity)
    obtain ⟨t, he, hb⟩ := ((eventually_ge_atTop T).and (ht (δ / 2) (by positivity))).exists
    filter_upwards [hr, hb] with h hh hlim
    rw [Real.dist_eq, abs_sub_comm]
    have hl := abs_sub_le b (blockResponse U t h) (scaledBias U ν h)
    rw [abs_sub_comm b (blockResponse U t h)] at hl
    linarith only [hl, hh.1 t he, hlim]

/-- A sufficient condition for existence. Only arbitrarily large *fixed*
times need to have small-step limits, with no prescribed convergence rate
and no a priori consistency condition between those limits. -/
theorem A1.ula_bias_of_block_limits {U : E → ℝ} (hu : A1 U)
    (hfin : ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ ∃ a : ℝ,
      Tendsto (blockResponse U t) (𝓝[>] 0) (𝓝 a)) :
    ∃ b : ℝ, 0 < b ∧ ResponseLimit U b ∧
      ∀ ν : ℝ → ProbabilityMeasure E,
        (∀ᶠ h in 𝓝[>] (0 : ℝ), ulaLawStep U h (ν h) = ν h) →
        Tendsto (scaledBias U ν) (𝓝[>] 0) (𝓝 b) := by
  obtain ⟨ν, m, M, hm, _, he⟩ := hu.ula_bias_family
  have hi := he.mono fun _ h ↦ h.1
  have hC : Cauchy (map (scaledBias U ν) (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro δ hδ
    obtain ⟨T, _, hr⟩ := hu.ula_finite_response 0 ν hi (δ / 4) (by positivity)
    obtain ⟨t, ht, a, ha⟩ := hfin T
    refine ⟨Metric.ball a (δ / 2), ?_, ?_⟩
    · rw [mem_map]
      change ∀ᶠ h in 𝓝[>] (0 : ℝ), dist (scaledBias U ν h) a < δ / 2
      filter_upwards [hr, Metric.tendsto_nhds.mp ha (δ / 4) (by positivity)] with h h₁ h₂
      have h₃ := h₁.1 t ht
      rw [← Real.dist_eq, dist_comm] at h₃
      exact (dist_triangle _ (blockResponse U t h) _).trans_lt (by linarith only [h₂, h₃])
    · intro x hx y hy
      rw [Metric.mem_ball] at hx hy
      exact (dist_triangle_right x y a).trans_lt (by linarith only [hx, hy])
  obtain ⟨b, hb⟩ := cauchy_map_iff_exists_tendsto.mp hC
  have hr := (hu.ula_bias_limit_iff ν hi b).mp hb
  exact ⟨b, hm.trans_le (ge_of_tendsto hb (he.mono fun _ h ↦ h.2.2.1)), hr,
    fun ρ hρ ↦ (hu.ula_bias_limit_iff ρ hρ b).mpr hr⟩

private theorem transient_change {A B : ℝ → ℕ → ℝ} {r : ℝ}
    (ht : ColdTransient A r)
    (hc : ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, 0 ≤ T ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ n : ℕ, T ≤ (n : ℝ) * h → |A h n - B h n| ≤ δ * h) :
    ColdTransient B r := by
  intro ζ hz hz'
  obtain ⟨K, T, hk, ht', hw⟩ := ht (ζ / 2) (by positivity) (by linarith)
  obtain ⟨S, hs, hq⟩ := hc (ζ / 2) (by positivity)
  refine ⟨K, max T S, hk, le_max_of_le_left ht', ?_⟩
  filter_upwards [self_mem_nhdsWithin, hw, hq] with h hh h₁ h₂
  intro n hn
  have hp : 0 ≤ (n : ℝ) * h := hs.trans ((max_le_iff.mp hn).2)
  obtain ⟨hu, hv⟩ := h₁ n (max_le_iff.mp hn).1
  obtain ⟨hl, hr⟩ := abs_le.mp (h₂ n (max_le_iff.mp hn).2)
  have hc := mul_nonneg hz.le hp
  constructor
  · have hcmp := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (show -((r + ζ) * (n : ℝ) * h) ≤ -((r + ζ / 2) * (n : ℝ) * h) by
        linarith only [hc])) (inv_nonneg.mpr hk.le)
    linarith only [hu, hr, hcmp]
  · have hcmp := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (show -((r - ζ / 2) * (n : ℝ) * h) ≤ -((r - ζ) * (n : ℝ) * h) by
        linarith only [hc])) hk.le
    linarith only [hv, hl, hcmp]

/-- The transient test has exactly the same rates if one replaces the
unknown invariant law by the finite Gibbs image at the same time. -/
theorem A1.ula_transient_iff {U : E → ℝ} (hu : A1 U) (x : E)
    (ν : ℝ → ProbabilityMeasure E)
    (hinv : ∀ᶠ h in 𝓝[>] (0 : ℝ), ulaLawStep U h (ν h) = ν h) (r : ℝ) :
    ColdTransient (coldSeparation U x) r ↔
    ColdTransient (fun h n ↦ wasserstein2Real
      ((ulaLawStep U h)^[n] (Measure.dirac x)) (ν h)) r := by
  constructor
  · intro ht
    apply transient_change ht
    intro δ hd
    obtain ⟨T, he, hr⟩ := hu.ula_finite_response x ν hinv δ hd
    exact ⟨T, he, hr.mono fun _ h ↦ h.2⟩
  · intro ht
    apply transient_change ht
    intro δ hd
    obtain ⟨T, he, hr⟩ := hu.ula_finite_response x ν hinv δ hd
    refine ⟨T, he, ?_⟩
    filter_upwards [hr] with h hh
    intro n hn
    rw [abs_sub_comm]
    exact hh.2 n hn

end ULA.Convex
