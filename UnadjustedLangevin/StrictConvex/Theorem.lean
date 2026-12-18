import UnadjustedLangevin.StrictConvex.Gap
import UnadjustedLangevin.StrictConvex.Lower
import UnadjustedLangevin.StrictConvex.Obstruction
import UnadjustedLangevin.StrictConvex.Point
import UnadjustedLangevin.StrictConvex.Translation
import UnadjustedLangevin.StrictConvex.Witness

set_option linter.style.header false

/-! # Project 12. Strict convexity and the dimension dependence of ULA

Strict convexity alone gives the fixed-target accuracy order but permits an
unbounded count even in a fixed dimension. A strict midpoint gap at one
distance gives matching bounds from an arbitrary fixed point. A translated
Gaussian forces the logarithmic dependence on distance. At the mode, the
dimension dependence is sharp even without strong convexity.
-/

noncomputable section
open MeasureTheory Set ULA.Convex Asymptotics
open scoped ENNReal NNReal Topology

namespace ULA.StrictConvex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Qualitative strict convexity. All comparison constants may depend on U and x. -/
theorem fixed_target (U : E → ℝ) (hs : StrictConvexOn ℝ univ U)
    (hU : Differentiable ℝ U) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hl : LipschitzWith L (gradient U)) (hz : gibbsPartition U ≠ ⊤) (x : E) :
    (∀ ε : ℝ, 0 < ε → IsLeast (coldUlaCounts U x ε) (coldUlaOptimalCount U x ε)) ∧
    (fun ε ↦ (coldUlaOptimalCount U x ε : ℝ)) =Θ[𝓝[>] 0] (fun ε ↦ Real.log (1 / ε) / ε) := by
  have ha : A1 U := ⟨hs.convexOn, hU, ⟨L, hL, hl⟩, hz⟩
  exact ⟨(ha.cold_matching x).1, (ha.cold_matching x).2.1⟩

/-- A uniform gap at one distance controls ULA from any deterministic point.
The coefficient is independent of the start, the mode and the dimension. -/
theorem one_scale_from_point (U : E → ℝ) (hs : StrictConvexOn ℝ univ U)
    (hU : Differentiable ℝ U) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hl : LipschitzWith L (gradient U)) (hz : gibbsPartition U ≠ ⊤)
    (μ R : ℝ) (hμ : 0 < μ) (hR : 0 < R) (hg : MidpointGap U μ R)
    (c : E) (hc : IsMinOn U univ c) (x₀ : E)
    (ε : ℝ) (he : 0 < ε) (he' : ε ≤ Real.sqrt d) :
    (coldUlaOptimalCount U x₀ ε : ℝ) ≤ countFactor L (μ / 2) R 1 * (Real.sqrt d / ε) *
      (1 + Real.log ((Real.sqrt d + ‖x₀ - c‖) / ε)) := by
  have p : Regular U c L (μ / 2) R := ⟨hs, hU, hl, hz, hc, hL, half_pos hμ, hR.le,
    hg.longSecants hs.convexOn hU hμ hR⟩
  exact p.count_from_point x₀ he he'

/-- Potentials with a prescribed mode, unit gradient Lipschitz bound and
midpoint gap at least two on every chord of length eight. -/
def gapClass (c : E) : Set (E → ℝ) :=
  {U | StrictConvexOn ℝ univ U ∧ Differentiable ℝ U ∧ LipschitzWith 1 (gradient U) ∧
    gibbsPartition U ≠ ⊤ ∧ IsMinOn U univ c ∧ MidpointGap U (1 / 8) 8}

/-- Sharp dependence on dimension, accuracy and initial displacement.
The supremum is over potentials with the specified minimizer c. -/
theorem matching_from_point (c x₀ : E) (ε : ℝ) (he : 0 < ε) (he' : ε ≤ Real.sqrt d / 32) :
    let C := 2 * countFactor 1 (1 / 16) 8 1
    let counts := (fun U ↦ (coldUlaOptimalCount U x₀ ε : ℝ)) '' gapClass c
    0 < C ∧ Real.sqrt d / (32 * ε) * Real.log ((Real.sqrt d + ‖x₀ - c‖) / ε) ≤
      sSup counts ∧ sSup counts ≤ C * (Real.sqrt d / ε) *
        Real.log ((Real.sqrt d + ‖x₀ - c‖) / ε) := by
  intro C counts
  obtain ⟨p, hg⟩ := translated_regular c
  have hmem : (coldUlaOptimalCount (displacedFlatPotential 1 c) x₀ ε : ℝ) ∈ counts :=
    ⟨_, ⟨p.strict, p.diff, p.smooth, p.finite, p.minimum, hg⟩, rfl⟩
  have h₁ : (1 / 8 : ℝ) / 2 = 1 / 16 := by norm_num
  have hf : Regular (displacedFlatPotential 1 c) c 1 (1 / 16) 8 := by
    rw [← h₁]
    exact ⟨p.strict, p.diff, p.smooth, p.finite, p.minimum, p.pos, by norm_num, by norm_num,
      hg.longSecants p.strict.convexOn p.diff (by norm_num) (by norm_num)⟩
  have hC := (hf.factors 1).1
  have hlog : 1 ≤ Real.log ((Real.sqrt d + ‖x₀ - c‖) / ε) := by
    have hratio : 32 ≤ (Real.sqrt d + ‖x₀ - c‖) / ε :=
      (le_div_iff₀ he).mpr (by linarith only [he', norm_nonneg (x₀ - c)])
    exact (Real.le_log_iff_exp_le (by positivity)).mpr
      (by linarith only [hratio, Real.exp_one_lt_three])
  have hub : ∀ n ∈ counts, n ≤ C * (Real.sqrt d / ε) *
      Real.log ((Real.sqrt d + ‖x₀ - c‖) / ε) := by
    rintro _ ⟨U, ⟨hs, hd, hl, hz, hc, hgap⟩, rfl⟩
    have hu := one_scale_from_point U hs hd 1 (by norm_num) hl hz (1 / 8) 8
      (by norm_num) (by norm_num) hgap c hc x₀ ε he (by linarith only [he, he'])
    rw [h₁] at hu
    refine hu.trans ?_
    unfold C
    linarith only [mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ countFactor 1 (1 / 16) 8 1 * (Real.sqrt d / ε) by positivity)]
  exact ⟨mul_pos (by norm_num) hC,
    (translated_lower c x₀ he he').trans (le_csSup ⟨_, hub⟩ hmem), csSup_le ⟨_, hmem⟩ hub⟩

/-- Specialization with a prescribed upper bound on the initial distance.
The coefficient involves only L, μ, R and the normalized starting radius K. -/
theorem one_scale (U : E → ℝ) (hs : StrictConvexOn ℝ univ U)
    (hU : Differentiable ℝ U) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hl : LipschitzWith L (gradient U)) (hz : gibbsPartition U ≠ ⊤)
    (μ R : ℝ) (hμ : 0 < μ) (hR : 0 < R) (hg : MidpointGap U μ R)
    (c : E) (hc : IsMinOn U univ c) (K : ℝ) (hK : 0 ≤ K)
    (x : E) (hx : ‖x - c‖ ≤ K * Real.sqrt d)
    (ε : ℝ) (he : 0 < ε) (he' : ε ≤ Real.sqrt d) :
    (coldUlaOptimalCount U x ε : ℝ) ≤
      countFactor L (μ / 2) R K * (Real.sqrt d / ε) * (1 + Real.log (Real.sqrt d / ε)) := by
  have p : Regular U c L (μ / 2) R := ⟨hs, hU, hl, hz, hc, hL, half_pos hμ, hR.le,
    hg.longSecants hs.convexOn hU hμ hR⟩
  exact p.count_upper hK x hx he he'

/-- Sharpness on the smaller class with starts within √d, for d = k+2 and 0 < ε ≤ √d/32.
The coefficient C is numerical. The lower example works simultaneously for every
such ε and starts exactly at its mode. -/
theorem matching (k : ℕ) :
    let b := Real.sqrt ((k : ℝ) + 2)
    let C := 2 * countFactor 1 (1 / 2) 4 1
    let V := Witness.potential k
    0 < C ∧ Regular V 0 1 (1 / 2) 4 ∧ MidpointGap V (1 / 8) 8 ∧
    (¬ ∃ m : ℝ, 0 < m ∧ StrongConvexOn univ m V) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ b / 32 →
      b / ε * Real.log (b / ε) / 128 ≤ (coldUlaOptimalCount V 0 ε : ℝ) ∧
      ∀ (U : EuclideanSpace ℝ (Fin (k + 2)) → ℝ) (c x), Regular U c 1 (1 / 2) 4 →
        ‖x - c‖ ≤ b → (coldUlaOptimalCount U x ε : ℝ) ≤ C * (b / ε * Real.log (b / ε)) := by
  intro b C V
  obtain ⟨hs, hd, hl, hz, hc, hf, hn, hlo⟩ := Witness.data k
  have hp : Regular V 0 1 (1 / 2) 4 := ⟨hs, hd, hl, hz, hc, by norm_num, by norm_num,
    by norm_num, hf⟩
  have hC := (hp.factors 1).1
  have hgap : MidpointGap V (1 / 8) 8 := by
    convert hf.midpointGap hs.convexOn hd using 1 <;> norm_num
  refine ⟨mul_pos (by norm_num) hC, hp, hgap, hn, fun ε he he' ↦ ⟨hlo ε he he', ?_⟩⟩
  intro U c x h hx
  have hb : Real.sqrt ((k+2 : ℕ) : ℝ) = b := by unfold b; push_cast; rfl
  have hu := h.count_upper (K := 1) zero_le_one x (by rw [one_mul, hb]; exact hx)
    he (by rw [hb]; linarith only [he, he'])
  rw [hb] at hu
  have hlog : 1 ≤ Real.log (b / ε) := by
    have ht : 32 ≤ b / ε := (le_div_iff₀ he).mpr (by linarith only [he'])
    exact (Real.le_log_iff_exp_le (by linarith only [ht])).mpr
      (by linarith only [ht, Real.exp_one_lt_three])
  have hb₀ : 0 < b := by unfold b; positivity
  refine hu.trans ?_
  change _ ≤ 2 * countFactor 1 (1 / 2) 4 1 * (b / ε * Real.log (b / ε))
  linarith only [mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ countFactor 1 (1 / 2) 4 1 * (b / ε) by positivity)]

end ULA.StrictConvex
