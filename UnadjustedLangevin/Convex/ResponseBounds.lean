import UnadjustedLangevin.Convex.GibbsRelaxation

set_option linter.style.header false

/-! # A finite cold trajectory brackets every subsequent error -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ULA.Convex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Largest error on the finite interval from N to max(N,M). -/
def coldWindowError (U : E → ℝ) (x : E) (h : ℝ) (N M : ℕ) : ℝ≥0∞ :=
  ⨆ n ∈ Finset.Icc N (max N M),
    wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U)

private lemma tail_window (μ : ℕ → Measure E) [∀ n, IsProbabilityMeasure (μ n)]
    (π ν : Measure E) [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    {N M : ℕ} {e : ℝ≥0∞} (he : ∀ n ≥ M, wasserstein2 (μ n) ν ≤ e) :
    (⨆ n ≥ N, wasserstein2 (μ n) π) ≤
      (⨆ n ∈ Finset.Icc N (max N M), wasserstein2 (μ n) π) + (e + e) := by
  have hi (n : ℕ) (hn : N ≤ n) (hm : n ≤ max N M) :
      wasserstein2 (μ n) π ≤ ⨆ j ∈ Finset.Icc N (max N M), wasserstein2 (μ j) π :=
    le_iSup₂_of_le n (Finset.mem_Icc.mpr ⟨hn, hm⟩) le_rfl
  refine iSup₂_le fun n hn ↦ ?_
  by_cases h : n ≤ max N M
  · exact (hi n hn h).trans le_self_add
  rw [add_comm]
  refine (WassersteinMixing.wasserstein2_triangle _ (μ (max N M)) _).trans
    (add_le_add ?_ (hi _ (le_max_left _ _) le_rfl))
  refine (WassersteinMixing.wasserstein2_triangle _ ν _).trans (add_le_add (he n (by omega)) ?_)
  rw [WassersteinMixing.wasserstein2_symm]
  exact he _ (le_max_right _ _)

/-- Both bounds use the actual point-started laws. The cost of truncating
the infinite horizon at M is at most twice the mixing error at M. -/
theorem A1.ula_window_bounds [NeZero d] {U : E → ℝ} (hu : A1 U) (x : E) :
    ∃ A r H : ℝ, 0 < A ∧ 0 < r ∧ 0 < H ∧ ∀ h : ℝ, 0 < h → h ≤ H → ∀ N M : ℕ,
      coldWindowError U x h N M ≤ coldUlaTailError U x h N ∧
      coldUlaTailError U x h N ≤ coldWindowError U x h N M +
        ENNReal.ofReal (2 * A * Real.exp (-(r * (M : ℝ) * h))) := by
  obtain ⟨A, r, H, ha, hr, hH, hg⟩ := hu.ula_invariant_mixing x
  obtain ⟨_, _, _, _, _, _, H', _, _, _, _, _, _, he, hb⟩ := (hu.ula_bounds x).1
  obtain ⟨_, hd, ⟨L, _, hl⟩, hz⟩ := hu
  have := isProbabilityMeasure_gibbs_of_finite_partition U hd.continuous hz
  refine ⟨A, r, min H H', ha, hr, lt_min hH he, ?_⟩
  intro h hh h₀ N M
  obtain ⟨ν, hi, _⟩ := hb h hh (le_min_iff.mp h₀).2
  have ht := hg h hh (le_min_iff.mp h₀).1 ν hi
  have hprob (n : ℕ) : IsProbabilityMeasure ((ulaLawStep U h)^[n] (Measure.dirac x)) :=
    ulaLawStep_iterate_isProbability U L hl h _ _
  constructor
  · exact iSup₂_le fun n hn ↦ le_iSup₂_of_le n (Finset.mem_Icc.mp hn).1 le_rfl
  · rw [mul_assoc, two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    apply tail_window (fun n ↦ (ulaLawStep U h)^[n] (Measure.dirac x)) _ ν
    intro n hn
    refine (ht n).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr

/-- A single logarithmic time horizon suffices for every requested starting
index N. The factor 1 + δ is relative even when persistent error is tiny. -/
theorem A1.ula_relative_window [NeZero d] {U : E → ℝ} (hu : A1 U) (x : E) :
    ∃ C r H : ℝ, 0 < C ∧ 0 < r ∧ 0 < H ∧
    ∀ δ h : ℝ, 0 < δ → δ ≤ 1 → 0 < h → h ≤ H → ∀ N M : ℕ,
      Real.log (C / (δ * h)) ≤ r * (M : ℝ) * h →
      coldWindowError U x h N M ≤ coldUlaTailError U x h N ∧
      coldUlaTailError U x h N ≤ ENNReal.ofReal (1 + δ) * coldWindowError U x h N M := by
  obtain ⟨A, r, H, ha, hr, hH, hw⟩ := hu.ula_window_bounds x
  obtain ⟨_, _, a, _, _, _, H', _, _, he, _, _, _, hH', hb⟩ := (hu.ula_bounds x).1
  refine ⟨4 * A / a, r, min H H', by positivity, hr, lt_min hH hH', ?_⟩
  intro δ h hd hd' hh h₀ N M hm
  let t := r * (M : ℝ) * h
  obtain ⟨hl, hu'⟩ := hw h hh (le_min_iff.mp h₀).1 N M
  obtain ⟨_, _, _, _, _, hf⟩ := hb h hh (le_min_iff.mp h₀).2
  have htime : 2 * A * Real.exp (-t) ≤ δ / 2 * (a * h) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have heq := (Real.log_le_iff_le_exp (by positivity : 0 < 4 * A / a / (δ * h))).mp hm
    rw [div_le_iff₀ (by positivity), div_le_iff₀ he] at heq
    linarith only [heq]
  have hlow : ENNReal.ofReal (a * h) ≤ coldUlaTailError U x h N :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.exp_pos _).le) he.le)).trans (hf N).1
  refine ⟨hl, ?_⟩
  have hhalf : ENNReal.ofReal (a * h / 2) ≤ coldWindowError U x h N M := by
    have haux : δ / 2 * (a * h) ≤ a * h / 2 := by
      linarith only [mul_le_mul_of_nonneg_right hd' (show 0 ≤ a * h by positivity)]
    apply ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := a * h / 2))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    exact (hlow.trans hu').trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (htime.trans haux)))
  rw [ENNReal.ofReal_add zero_le_one hd.le, ENNReal.ofReal_one, add_mul, one_mul]
  refine hu'.trans (add_le_add le_rfl ?_)
  rw [show δ / 2 * (a * h) = δ * (a * h / 2) by ring] at htime
  refine (ENNReal.ofReal_le_ofReal htime).trans ?_
  rw [ENNReal.ofReal_mul hd.le]
  gcongr

end ULA.Convex
