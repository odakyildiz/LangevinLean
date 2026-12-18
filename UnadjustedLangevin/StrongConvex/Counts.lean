import UnadjustedLangevin.StrongConvex.Mixing
import UnadjustedLangevin.StrongConvex.Necessary
import UnadjustedLangevin.StrictConvex.Translation
import UnadjustedLangevin.StrictConvex.Rounding

set_option linter.style.header false

/-! # Project 11. Strong convexity and the cost of persistent ULA accuracy

There are three comparisons. The dimension-explicit bounds apply to each
admissible potential. Fixing a target and a point gives a two-sided order
as the tolerance decreases. Maximizing over potentials at a given mode
gives the sharp joint dependence on dimension, accuracy and displacement.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Asymptotics ULA.Convex
open scoped ENNReal NNReal Topology

namespace ULA.StrongConvex

/-- Coefficient for the rounded gradient count, independent of dimension. -/
def countFactor (m : ℝ) (L : ℝ≥0) :=
  rootCountFactor (startFactor m) (biasUpper m L) m (maxStep L)

variable {d : ℕ} [NeZero d] {U : EuclideanSpace ℝ (Fin d) → ℝ}
  {c : EuclideanSpace ℝ (Fin d)} {m h ε : ℝ} {L : ℝ≥0}
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem A1.factors (p : A1 U m L) :
    0 < countFactor m L ∧ 0 < stepFactor m L ∧ 0 < window m L := by
  have hm := p.curvature
  have hL := p.pos
  obtain ⟨hH, hB, _⟩ := p.constants
  have hD : 0 < stepFactor m L := by unfold stepFactor; positivity
  exact ⟨by unfold countFactor rootCountFactor; positivity, hD, by unfold window; positivity⟩

/-- Two-sided stationary bias, uniqueness and the transient from every point. -/
theorem A1.point_bounds (p : A1 U m L) (hc : IsMinOn U univ c)
    (hh : 0 < h) (hle : h ≤ maxStep L) :
    ∃ ν : ProbabilityMeasure E, ulaLawStep U h ν = ν ∧
      (∀ ρ : ProbabilityMeasure E, ulaLawStep U h ρ = ρ → ρ = ν) ∧
      ENNReal.ofReal (m * Real.sqrt m / (2 * (m + (L : ℝ))) * Real.sqrt d * h) ≤
        wasserstein2 ν (gibbsMeasure U) ∧
      wasserstein2 ν (gibbsMeasure U) ≤ ENNReal.ofReal (biasUpper m L * Real.sqrt d * h) ∧
      ∀ (x₀ : E) (n : ℕ),
        wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x₀)) ν ≤
          ENNReal.ofReal ((‖x₀ - c‖ + Real.sqrt (2 / m) * Real.sqrt d) *
            Real.exp (-(m * n * h))) := by
  have hs := (le_div_iff₀ p.pos).mp (hle.trans (min_le_right _ _))
  obtain ⟨ν, hi, hu⟩ := p.invariant hc hh hs
  exact ⟨ν, hi, hu,
    stationary_bias_lower U m p.curvature p.strong p.diff L p.smooth c hc h hh ν hi,
    p.bias_upper hc hh hle ν hi, p.transient hc hh hs ν hi⟩

/-- The tail admits an explicit upper bound and a target-dependent exponential
lower bound. The two exponential rates need not agree. -/
theorem A1.envelope (p : A1 U m L) (hc : IsMinOn U univ c) (x₀ : E) :
    ∃ a R : ℝ, 0 < a ∧ 0 < R ∧ ∀ h : ℝ, 0 < h → h ≤ maxStep L → ∀ N : ℕ,
      ENNReal.ofReal (a * (h + Real.exp (-(R * N * h)))) ≤ coldUlaTailError U x₀ h N ∧
      coldUlaTailError U x₀ h N ≤ ENNReal.ofReal
        ((‖x₀ - c‖ + Real.sqrt (2 / m) * Real.sqrt d) * Real.exp (-(m * N * h)) +
          biasUpper m L * Real.sqrt d * h) := by
  obtain ⟨a, R, ha, hr, hlo⟩ := cold_tail_lower U L p.pos p.convex_data.1 p.diff
    p.smooth p.target.2.1 x₀
  refine ⟨a, R, ha, hr, fun h hh hle N ↦ ⟨hlo h hh (hle.trans (min_le_left _ _)) N, ?_⟩⟩
  have := isProbabilityMeasure_gibbsMeasure U m p.curvature p.diff p.strong
  obtain ⟨ν, _, _, _, hb, ht⟩ := p.point_bounds hc hh hle
  have hB := p.constants.2.1
  apply iSup₂_le
  intro n hn
  have := ulaLawStep_iterate_isProbability U L p.smooth h (Measure.dirac x₀) n
  refine (WassersteinMixing.wasserstein2_triangle _ (ν : Measure E) _).trans
    ((add_le_add (ht x₀ n) hb).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hm := p.curvature
  apply ENNReal.ofReal_le_ofReal
  gcongr

/-- A single step size works for every starting point. The logarithm in the
rounded count uses the actual initial displacement. -/
theorem A1.sufficient_from_point (p : A1 U m L) (hc : IsMinOn U univ c) (x₀ : E)
    (he : 0 < ε) (he' : ε ≤ Real.sqrt d) :
    let A := startFactor m
    let B := biasUpper m L
    let h := min (maxStep L) (ε / (2 * (B * Real.sqrt d)))
    let N := rootCount (A * (Real.sqrt d + ‖x₀ - c‖)) (B * Real.sqrt d) m ε h
    0 < h ∧ coldUlaTailError U x₀ h N ≤ ENNReal.ofReal ε ∧
      coldUlaOptimalCount U x₀ ε ≤ N ∧
      (N : ℝ) ≤ countFactor m L * (Real.sqrt d / ε) *
        (1 + Real.log ((Real.sqrt d + ‖x₀ - c‖) / ε)) := by
  intro A B h N
  obtain ⟨hH, hB, hA⟩ := p.constants
  have hd := he.trans_le he'
  have hh : 0 < h := lt_min hH (by unfold B; positivity)
  have hs : B * Real.sqrt d * h < ε := by
    have ht : h ≤ ε / (2 * (B * Real.sqrt d)) := min_le_right _ _
    linarith only [(le_div_iff₀ (by unfold B; positivity)).mp ht, he]
  have hstart : ‖x₀ - c‖ + Real.sqrt (2 / m) * Real.sqrt d ≤ A * (Real.sqrt d + ‖x₀ - c‖) := by
    unfold A startFactor
    linarith only [hd, mul_nonneg (Real.sqrt_nonneg (2 / m)) (norm_nonneg (x₀ - c))]
  obtain ⟨_, _, _, _, hall⟩ := p.envelope hc x₀
  have htail : coldUlaTailError U x₀ h N ≤ ENNReal.ofReal ε := by
    refine (hall h hh (min_le_left _ _) N).2.trans (ENNReal.ofReal_le_ofReal ?_)
    have h₀ := mul_pos hA (add_pos_of_pos_of_nonneg hd (norm_nonneg (x₀ - c)))
    exact (add_le_add (mul_le_mul_of_nonneg_right hstart (Real.exp_nonneg _)) le_rfl).trans
      ((rootCount_le_iff h₀ p.curvature hh hs N).mp le_rfl)
  have hmem : N ∈ coldUlaCounts U x₀ ε :=
    ⟨h, hh, fun n hn ↦ (le_iSup₂_of_le n hn le_rfl).trans htail⟩
  exact ⟨hh, htail, Nat.sInf_le hmem, StrictConvex.point_count_bound hA hB p.curvature hH
    he he' (norm_nonneg (x₀ - c))⟩

/-- Uniform lower and upper bounds for each target, with unrestricted displacement. -/
theorem A1.count_bounds (p : A1 U m L) (hc : IsMinOn U univ c) (x₀ : E)
    (he : 0 < ε) (he' : ε ≤ window m L * Real.sqrt d) :
    Real.sqrt d / ε / (8 * (L : ℝ) * stepFactor m L) ≤
      (coldUlaOptimalCount U x₀ ε : ℝ) ∧
    (coldUlaOptimalCount U x₀ ε : ℝ) ≤ countFactor m L * (Real.sqrt d / ε) *
      (1 + Real.log ((Real.sqrt d + ‖x₀ - c‖) / ε)) := by
  have hw : window m L ≤ 1 := min_le_left _ _
  have hε := he'.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hw)
  obtain ⟨_, _, hn, hu⟩ := p.sufficient_from_point hc x₀ he hε
  exact ⟨p.count_lower x₀ he he', (Nat.cast_le.mpr hn).trans hu⟩

/-- With dimension, potential and start all fixed, the logarithm is necessary. -/
theorem A1.fixed_target (p : A1 U m L) (x₀ : E) :
    (∀ ε : ℝ, 0 < ε → IsLeast (coldUlaCounts U x₀ ε) (coldUlaOptimalCount U x₀ ε)) ∧
    (fun ε ↦ (coldUlaOptimalCount U x₀ ε : ℝ)) =Θ[𝓝[>] 0] (fun ε ↦ Real.log (1 / ε) / ε) :=
  ⟨(p.convex_data.cold_matching x₀).1, (p.convex_data.cold_matching x₀).2.1⟩

/-- A common strong convexity modulus, gradient bound and prescribed mode. -/
def strongClass (c : E) : Set (E → ℝ) := {U | A1 U (1 / 4) 1 ∧ IsMinOn U univ c}

omit [NeZero d] in
/-- The translated standard Gaussian certifies nonemptiness at every mode. -/
theorem gaussian_mem (c : E) : displacedFlatPotential 1 c ∈ strongClass c := by
  have hs : StrongConvexOn univ 1 (displacedFlatPotential 1 c) := by
    refine strongConvexOn_iff_convex.mpr ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ hab
    simp only [displacedFlatPotential, norm_sub_sq_real, smul_eq_mul, inner_add_left,
      real_inner_smul_left]
    rw [eq_sub_of_add_eq hab]
    exact le_of_eq (by ring)
  obtain ⟨_, hd, hl, _, hc, _⟩ := displaced_flat_data (α := 1) ⟨zero_lt_one, le_rfl⟩ c
  exact ⟨⟨by norm_num, by norm_num, hs.mono (by norm_num), hd, hl⟩, hc⟩

/-- The normalized worst case has matching powers and logarithm for any fixed
mode, starting point, positive dimension and accuracy in the stated window. -/
theorem matching_from_point (c x₀ : E) (ε : ℝ) (he : 0 < ε) (he' : ε ≤ Real.sqrt d / 32) :
    let C := 2 * countFactor (1 / 4) 1
    let counts := (fun U ↦ (coldUlaOptimalCount U x₀ ε : ℝ)) '' strongClass c
    0 < C ∧ Real.sqrt d / (32 * ε) * Real.log ((Real.sqrt d + ‖x₀ - c‖) / ε) ≤
      sSup counts ∧ sSup counts ≤ C * (Real.sqrt d / ε) *
        Real.log ((Real.sqrt d + ‖x₀ - c‖) / ε) := by
  intro C counts
  have hmem : (coldUlaOptimalCount (displacedFlatPotential 1 c) x₀ ε : ℝ) ∈ counts :=
    ⟨_, gaussian_mem c, rfl⟩
  have hC := (gaussian_mem c).1.factors.1
  have hlog : 1 ≤ Real.log ((Real.sqrt d + ‖x₀ - c‖) / ε) := by
    have hratio : 32 ≤ (Real.sqrt d + ‖x₀ - c‖) / ε :=
      (le_div_iff₀ he).mpr (by linarith only [he', norm_nonneg (x₀ - c)])
    exact (Real.le_log_iff_exp_le (by positivity)).mpr
      (by linarith only [hratio, Real.exp_one_lt_three])
  have hub : ∀ n ∈ counts, n ≤ C * (Real.sqrt d / ε) *
      Real.log ((Real.sqrt d + ‖x₀ - c‖) / ε) := by
    rintro _ ⟨U, ⟨p, hc⟩, rfl⟩
    obtain ⟨_, _, hn, hu⟩ := p.sufficient_from_point hc x₀ he (by linarith only [he, he'])
    refine ((Nat.cast_le.mpr hn).trans hu).trans ?_
    unfold C
    linarith only [mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ countFactor (1 / 4) 1 * (Real.sqrt d / ε) by positivity)]
  exact ⟨mul_pos (by norm_num) hC,
    (StrictConvex.translated_lower c x₀ he he').trans (le_csSup ⟨_, hub⟩ hmem),
    csSup_le ⟨_, hmem⟩ hub⟩

/-- One exact sample can be followed by a biased iterate. The second law
is a Gaussian dilation by √(5/4), hence its covariance is (5/4)I. -/
theorem single_hit (d : ℕ) [NeZero d] :
    let U := displacedFlatPotential 1 (0 : EuclideanSpace ℝ (Fin d))
    let Q := ulaLawStep U (1 / 2)
    Q (Measure.dirac 0) = gibbsMeasure U ∧
      Q (Q (Measure.dirac 0)) = (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun z ↦ Real.sqrt (5 / 4) • z) ∧
      0 < wasserstein2 (Q (Q (Measure.dirac 0))) (gibbsMeasure U) := by
  intro U Q
  have h1 := displaced_flat_law (0 : EuclideanSpace ℝ (Fin d)) 0 zero_lt_one
    (show 0 < (1 : ℝ) / 2 by norm_num) (by norm_num)
  have hπ : gibbsMeasure U = (stdGaussian (EuclideanSpace ℝ (Fin d))).map
      (fun z ↦ (0 : EuclideanSpace ℝ (Fin d)) + (1 : ℝ) • z) := by
    simpa only [Real.sqrt_one, inv_one] using
      displaced_flat_gibbs (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one
  have heq : Real.sqrt (1 - ((1 - 1 * (1 / 2)) ^ 1) ^ 2) *
      (Real.sqrt (1 - 1 * (1 / 2) / 2))⁻¹ = 1 := by
    rw [← div_eq_mul_inv, ← Real.sqrt_div (by norm_num)]
    norm_num
  have heq' : Real.sqrt (1 - ((1 - 1 * (1 / 2)) ^ 2) ^ 2) *
      (Real.sqrt (1 - 1 * (1 / 2) / 2))⁻¹ = Real.sqrt (5 / 4) := by
    rw [← div_eq_mul_inv, ← Real.sqrt_div (by norm_num)]
    norm_num
  have hfst : Q (Measure.dirac 0) = gibbsMeasure U := by
    rw [hπ]
    simpa only [Q, U, Function.iterate_succ_apply, Function.iterate_zero_apply,
      Real.sqrt_one, inv_one, mul_one, heq, sub_self, smul_zero, add_zero] using h1 1
  have hsnd : Q (Q (Measure.dirac 0)) = (stdGaussian (EuclideanSpace ℝ (Fin d))).map
      (fun z ↦ Real.sqrt (5 / 4) • z) := by
    simpa only [Q, U, Function.iterate_succ_apply, Function.iterate_zero_apply,
      Real.sqrt_one, inv_one, mul_one, heq', sub_self, smul_zero, add_zero, zero_add]
      using h1 2
  refine ⟨hfst, hsnd, ?_⟩
  rw [hsnd, hπ]
  have ht := spherical_gaussian_wasserstein2 (0 : EuclideanSpace ℝ (Fin d)) 0
    (Real.sqrt_nonneg (5 / 4)) zero_le_one
  simp only [zero_add, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at ht ⊢
  rw [ht, ENNReal.ofReal_pos]
  have hr : 1 < Real.sqrt (5 / 4) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : 0 ≤ (1:ℝ))
      (by norm_num : (1:ℝ) < 5 / 4)
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have := sub_pos.mpr hr
  positivity

end ULA.StrongConvex
