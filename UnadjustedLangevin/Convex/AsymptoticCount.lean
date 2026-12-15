import UnadjustedLangevin.Convex.AsymptoticCountScalar
import UnadjustedLangevin.Convex.AsymptoticCountCrossingScalar
import UnadjustedLangevin.Convex.AsymptoticCountStep
import UnadjustedLangevin.Convex.GibbsRelaxation

set_option linter.style.header false

/-! # From stationary first variation and transient decay to the optimal count

The two asymptotic estimates are the only extra inputs. All steps competing
for the minimum remain unrestricted, including large and unstable steps. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ULA.Convex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private lemma real_distance_le (μ ν : Measure E) {ε : ℝ}
    (h : wasserstein2 μ ν ≤ ENNReal.ofReal ε) (he : 0 ≤ ε) :
    wasserstein2Real μ ν ≤ ε := by
  have hi := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal he] at hi

omit [NeZero d] in
private lemma mixing_necessary (μ : ℕ → Measure E) (ν π : Measure E)
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    {C s h ε : ℝ} {N : ℕ} (hs : 0 < s) (hh : 0 < h) (he : 0 < ε)
    (hmix : ∀ n : ℕ, wasserstein2 (μ n) ν ≤ ENNReal.ofReal (C * Real.exp (-(s * n * h))))
    (hacc : ∀ n ≥ N, wasserstein2 (μ n) π ≤ ENNReal.ofReal ε) :
    wasserstein2Real ν π ≤ ε ∧ ∀ n ≥ N, wasserstein2Real (μ n) ν ≤ 2 * ε := by
  let q := Real.exp (-(s * h))
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hs hh))
  have ht : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C * q ^ n) + ENNReal.ofReal ε)
      atTop (𝓝 (ENNReal.ofReal ε)) := by
    have hdec := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hq
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero, zero_add] using
      ((ENNReal.continuous_ofReal.tendsto _).comp (hdec.const_mul C)).add_const
        (ENNReal.ofReal ε)
  have hb : wasserstein2 ν π ≤ ENNReal.ofReal ε := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (WassersteinMixing.wasserstein2_triangle ν (μ n) π).trans
      (add_le_add ?_ (hacc n hn))
    rw [WassersteinMixing.wasserstein2_symm]
    refine (hmix n).trans_eq ?_
    rw [show -(s * (n : ℝ) * h) = n * -(s * h) by ring, Real.exp_nat_mul]
  refine ⟨real_distance_le _ _ hb he.le, fun n hn ↦ ?_⟩
  apply real_distance_le _ _ _ (by positivity)
  rw [two_mul, ENNReal.ofReal_add he.le he.le]
  rw [WassersteinMixing.wasserstein2_symm ν π] at hb
  exact (WassersteinMixing.wasserstein2_triangle (μ n) π ν).trans (add_le_add (hacc n hn) hb)

omit [NeZero d] in
private lemma mixing_sufficient (μ ν π : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    {ε : ℝ} (hm : wasserstein2 μ ν ≠ ⊤) (hb : wasserstein2 ν π ≠ ⊤)
    (h : wasserstein2Real μ ν + wasserstein2Real ν π ≤ ε) :
    wasserstein2 μ π ≤ ENNReal.ofReal ε := by
  refine (WassersteinMixing.wasserstein2_triangle μ ν π).trans ?_
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h)
  unfold wasserstein2Real
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hm, ENNReal.ofReal_toReal hb]

private lemma count_inputs {U : E → ℝ} (hu : A1 U) (x : E)
    (ν : ℝ → ProbabilityMeasure E)
    (hinv : ∀ᶠ h in 𝓝[>] (0 : ℝ), ulaLawStep U h (ν h) = ν h) :
    (∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ h : ℝ,
      c * ε ≤ h ∧ h ≤ D * ε ∧ wasserstein2Real (ν h) (gibbsMeasure U) ≤ ε ∧
      ∀ n ≥ coldUlaOptimalCount U x ε,
        wasserstein2Real ((ulaLawStep U h)^[n] (Measure.dirac x)) (ν h) ≤ 2 * ε) ∧
    (∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ ε : ℝ, 0 < ε → ∀ n : ℕ,
      wasserstein2Real ((ulaLawStep U h)^[n] (Measure.dirac x)) (ν h) +
        wasserstein2Real (ν h) (gibbsMeasure U) ≤ ε → coldUlaOptimalCount U x ε ≤ n) := by
  obtain ⟨A, s, H, _, hs, hH, hM⟩ := hu.ula_invariant_mixing x
  obtain ⟨⟨_, B, _, _, _, _, H', _, _, _, _, _, _, hH', hbound⟩, hleast, _⟩ := hu.ula_bounds x
  obtain ⟨c, D, e, hc, hD, he₀, hstep⟩ := hu.ula_step_window x 1 zero_lt_one
  obtain ⟨hconv, hU, ⟨L, _, hLip⟩, hZ⟩ := hu
  have := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hprob (h : ℝ) (n : ℕ) :
      IsProbabilityMeasure ((ulaLawStep U h)^[n] (Measure.dirac x)) :=
    ulaLawStep_iterate_isProbability U L hLip h _ _
  constructor
  · obtain ⟨H₀, hH₀, hν⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (eventually_iff.mp hinv)
    have hh₀ : 0 < H₀ := hH₀
    refine ⟨c, D, hc, hD, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hid.eventually_le_const he₀,
      hid.eventually_le_const (div_pos hH hD), hid.eventually_le_const (div_pos hh₀ hD)]
      with ε he he' hεH hε₀
    have hp : 0 < ε := he
    obtain ⟨h, hh, hacc⟩ := (hleast ε hp).1
    obtain ⟨hfloor, hcap⟩ := hstep ε hp he' h hh _ hacc (by rw [one_mul])
    have h₁ := hcap.trans ((le_div_iff₀' hD).mp hεH)
    have h₂ := hcap.trans ((le_div_iff₀' hD).mp hε₀)
    have hmix' := hM h hh h₁ (ν h) (hν (Set.mem_Ioc.mpr ⟨hh, h₂⟩))
    refine ⟨h, hfloor, hcap, ?_⟩
    exact mixing_necessary (fun n ↦ (ulaLawStep U h)^[n] (Measure.dirac x))
      (ν h) (gibbsMeasure U) hs hh hp hmix' hacc
  · have hsmall := (hid.const_mul (L : ℝ)).eventually_le_const (by simp : (L : ℝ) * 0 < 2)
    filter_upwards [self_mem_nhdsWithin, hid.eventually_le_const hH,
      hid.eventually_le_const hH', hinv, hsmall] with h hh h₁ h₂ hν hL
    intro ε he n hn
    have hp : 0 < h := hh
    have hmix' := hM h hp h₁ (ν h) hν
    have hfin : wasserstein2 (ν h) (gibbsMeasure U) ≠ ⊤ := by
      obtain ⟨π, _, huniq, _, hu', _⟩ := hbound h hp h₂
      rw [huniq (ν h) hν]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu'
    refine (hleast ε he).2 ⟨h, hp, fun m hm ↦ ?_⟩
    have hne := convex_ulaLawStep_iterate_wasserstein2_le U L hconv hU hLip hp.le hL
      ((ulaLawStep U h)^[n] (Measure.dirac x)) (ν h) (m - n)
    rw [Function.iterate_fixed hν, ← Function.iterate_add_apply, Nat.sub_add_cancel hm] at hne
    refine mixing_sufficient _ (ν h) _ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hmix' m)) hfin ?_
    exact (add_le_add (ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hmix' n)) hne) le_rfl).trans hn

/-- Sharp asymptotic count criterion for an A1 target and any fixed point.
The stationary requirement concerns the derivative of the invariant bias.
The transient requirement only compares distances up to o(h) on sufficiently
long physical intervals, with arbitrarily small relative slack in the rate. -/
theorem A1.ula_count_limit {U : E → ℝ} (hu : A1 U) (x : E) (ν : ℝ → ProbabilityMeasure E)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hinv : ∀ᶠ h in 𝓝[>] (0 : ℝ), ulaLawStep U h (ν h) = ν h)
    (hbias : Tendsto (fun h ↦ wasserstein2Real (ν h) (gibbsMeasure U) / h) (𝓝[>] 0) (𝓝 b))
    (hmix : ColdTransient (fun h n ↦
      wasserstein2Real ((ulaLawStep U h)^[n] (Measure.dirac x)) (ν h)) r) :
    HasColdCoefficient U x (b / r) := by
  obtain ⟨⟨c, D, hc, hD, hneed⟩, hsuff⟩ := count_inputs hu x ν hinv
  apply cold_limit_of_transient hb hr hbias hmix
  · refine ⟨D, hD, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hneed] with ε he hh
    obtain ⟨h, hfloor, hcap⟩ := hh
    exact ⟨h, (mul_pos hc he).trans_le hfloor, hcap⟩
  · filter_upwards [hsuff] with h hs
    exact fun ε he m hm ↦ hs ε he m (hm m le_rfl)

/-- A first variation of stationary bias and just two transient observations
per relative tolerance determine the optimal all-subsequent-iterate count. -/
theorem A1.ula_count_crossing {U : E → ℝ} (hu : A1 U) (x : E) (ν : ℝ → ProbabilityMeasure E)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hinv : ∀ᶠ h in 𝓝[>] (0 : ℝ), ulaLawStep U h (ν h) = ν h)
    (hbias : Tendsto (fun h ↦ wasserstein2Real (ν h) (gibbsMeasure U) / h) (𝓝[>] 0) (𝓝 b))
    (hmix : ColdCrossing (fun h n ↦
      wasserstein2Real ((ulaLawStep U h)^[n] (Measure.dirac x)) (ν h)) r) :
    HasColdCoefficient U x (b / r) := by
  obtain ⟨hneed, hsuff⟩ := count_inputs hu x ν hinv
  exact cold_limit_of_crossing hb hr hbias hmix hneed hsuff

end ULA.Convex
