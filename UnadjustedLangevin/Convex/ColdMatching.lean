import UnadjustedLangevin.Convex.ColdNecessary
import UnadjustedLangevin.Convex.RootMixing

set_option linter.style.header false

/-! # Optimal persistent iteration complexity at a fixed cold start

For each fixed A1 target and prescribed initial point, taking the minimum over
all positive constant steps gives a count of order log(1/ε) / ε as ε decreases
to zero. The step witnessing the minimum may depend on ε.
-/

noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace ULA.Convex

local notation:max "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Counts attainable by choosing a single positive step and using it for every update. -/
def coldUlaCounts {d : ℕ} (U : E d → ℝ) (x : E d) (ε : ℝ) : Set ℕ :=
  {N : ℕ | ∃ h : ℝ, 0 < h ∧ ∀ n ≥ N,
    wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤ ENNReal.ofReal ε}

/-- The best persistent iteration count at a prescribed starting point.
Under A1 the defining set is nonempty at every positive tolerance. -/
def coldUlaOptimalCount {d : ℕ} (U : E d → ℝ) (x : E d) (ε : ℝ) : ℕ :=
  sInf (coldUlaCounts U x ε)

private theorem cold_count_upper (d : ℕ) [NeZero d] (U : E d → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (x : E d) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ N ∈ coldUlaCounts U x ε, (N : ℝ) ≤ C * (1 + Real.log (1 / ε)) / ε := by
  obtain ⟨c, hmin⟩ := convex_gibbs_exists_minimizer U hU.continuous hconv hZ
  have hm : IsMinOn U univ c := fun z _ ↦ hmin z
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  let p := sublevelData U L c (d : ℝ)
  let A := rootMixStart p.a c x
  let r := rootMixRate p.a p.H
  have hctrl : RootControl U x A p.bias r p.H :=
    convex_ula_sublevel_control U L hL hconv hU hLip hZ c hm d hdpos x
  obtain ⟨hA, hB, hr, hH, _⟩ := id hctrl
  refine ⟨rootCountFactor A p.bias r p.H, ?_, ?_⟩
  · unfold rootCountFactor
    positivity
  intro ε hε hε₁
  let h := min p.H (ε / (2 * p.bias))
  have hh : 0 < h := lt_min hH (by positivity)
  have hs : p.bias * h < ε := by
    have hb : h ≤ ε / (2 * p.bias) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity)).mp hb, hε]
  exact ⟨rootCount A p.bias r ε h, ⟨h, hh, hctrl.iteration hh (min_le_left _ _) hs⟩,
    root_count_bound hA hB hr hH hε hε₁⟩

/-- The infimum over successful counts is attained at every positive tolerance. -/
theorem coldUlaOptimalCount_isLeast (d : ℕ) [NeZero d] (U : E d → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (x : E d)
    {ε : ℝ} (hε : 0 < ε) :
    IsLeast (coldUlaCounts U x ε) (coldUlaOptimalCount U x ε) := by
  obtain ⟨_, _, hu⟩ := cold_count_upper d U L hL hconv hU hLip hZ x
  obtain ⟨N, ⟨h, hh, hacc⟩, _⟩ := hu (min ε 1) (lt_min hε zero_lt_one) (min_le_right _ _)
  refine ⟨Nat.sInf_mem ?_, fun _ hm ↦ Nat.sInf_le hm⟩
  exact ⟨N, h, hh, fun n hn ↦ (hacc n hn).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩

/-- A computable upper bound for each choice of level and step. The radius
is taken at the specified level and the chain starts at the given point. -/
theorem coldUlaOptimalCount_le_rootCount (d : ℕ) [NeZero d] (U : E d → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c x : E d) (hm : IsMinOn U univ c) (b : ℝ) (hb : 0 < b) (ε : ℝ) (hε : 0 < ε) :
    let p := sublevelData U L c b
    ∀ h : ℝ, 0 < h → h ≤ p.H → p.bias * h < ε →
      coldUlaOptimalCount U x ε ≤
        rootCount (rootMixStart p.a c x) p.bias (rootMixRate p.a p.H) ε h := by
  intro p h hh hle he
  have hctrl := convex_ula_sublevel_control U L hL hconv hU hLip hZ c hm b hb x
  exact (coldUlaOptimalCount_isLeast d U L hL hconv hU hLip hZ x hε).2
    ⟨h, hh, hctrl.iteration hh hle he⟩

/-- Matching persistent upper and lower bounds for every fixed A1 target and
prescribed point. The minimum optimizes over all positive constant steps.
Neither bound requires an initial law absolutely continuous with respect to the target. -/
theorem convex_gibbs_ula_cold_matching (d : ℕ) [NeZero d] (U : E d → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (x : E d) :
    ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ N : ℕ,
        IsLeast {M : ℕ | ∃ h : ℝ, 0 < h ∧ ∀ n ≥ M,
          wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
            ENNReal.ofReal ε} N ∧
        c * (1 + Real.log (1 / ε)) / ε ≤ (N : ℝ) ∧
        (N : ℝ) ≤ C * (1 + Real.log (1 / ε)) / ε := by
  obtain ⟨c, ε₀, hc, h₀, h₁, hl⟩ := convex_gibbs_ula_cold_necessary U L hL hconv hU hLip hZ x
  obtain ⟨C, hC, hu⟩ := cold_count_upper d U L hL hconv hU hLip hZ x
  refine ⟨c, C, ε₀, hc, hC, h₀, h₁, ?_⟩
  intro ε hε hε₀
  have hmin := coldUlaOptimalCount_isLeast d U L hL hconv hU hLip hZ x hε
  obtain ⟨h, hh, hacc⟩ := hmin.1
  obtain ⟨M, hM, hm⟩ := hu ε hε (hε₀.trans h₁)
  exact ⟨coldUlaOptimalCount U x ε, hmin, hl ε hε hε₀ h hh _ hacc,
    (Nat.cast_le.mpr (hmin.2 hM)).trans hm⟩

/-- The optimal fixed-step count is Θ(log(1/ε)/ε) as ε decreases to zero,
with the target and the deterministic starting point fixed throughout. -/
theorem convex_gibbs_ula_cold_isTheta (d : ℕ) [NeZero d] (U : E d → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (x : E d) :
    (fun ε ↦ (coldUlaOptimalCount U x ε : ℝ)) =Θ[𝓝[>] 0] (fun ε ↦ Real.log (1 / ε) / ε) := by
  obtain ⟨c, C, ε₀, hc, hC, h₀, _, hb⟩ :=
    convex_gibbs_ula_cold_matching d U L hL hconv hU hLip hZ x
  have ht : Tendsto (fun ε ↦ Real.log (1 / ε)) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [one_div, Function.comp_def] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hnear : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ ε₀ :=
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) tendsto_id).eventually_le_const h₀
  have hboth : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖(coldUlaOptimalCount U x ε : ℝ)‖ ≤ (2 * C) * ‖Real.log (1 / ε) / ε‖ ∧
      ‖Real.log (1 / ε) / ε‖ ≤ c⁻¹ * ‖(coldUlaOptimalCount U x ε : ℝ)‖ := by
    filter_upwards [hp, hnear, ht.eventually_ge_atTop 1] with ε hε hε₀ hlog
    have hpos : 0 ≤ Real.log (1 / ε) := zero_le_one.trans hlog
    obtain ⟨N, hmin, hl, hu⟩ := hb ε hε hε₀
    have heq := (coldUlaOptimalCount_isLeast d U L hL hconv hU hLip hZ x hε).unique hmin
    rw [heq, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (div_nonneg hpos hε.le)]
    constructor
    · apply hu.trans
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hε.le
      nlinarith only [mul_le_mul_of_nonneg_left hlog hC.le]
    · apply (le_inv_mul_iff₀ hc).2
      apply le_trans _ hl
      rw [← mul_div_assoc]
      gcongr
      exact le_add_of_nonneg_left zero_le_one
  exact ⟨IsBigO.of_bound (2 * C) (hboth.mono fun _ ↦ And.left),
    IsBigO.of_bound c⁻¹ (hboth.mono fun _ ↦ And.right)⟩

end ULA.Convex
