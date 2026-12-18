import UnadjustedLangevin.StrictConvex.Contraction
import UnadjustedLangevin.StrictConvex.Mixing
import UnadjustedLangevin.StrictConvex.Moment
import UnadjustedLangevin.Convex.RootCount

set_option linter.style.header false

/-! # First-order bias and point-start convergence with explicit dimension dependence -/

noncomputable section
open MeasureTheory Set ULA.Convex
open scoped NNReal ENNReal

namespace ULA.StrictConvex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Project 13 assumptions strengthened to strict convexity with a quantitative
lower bound only on long secants. No curvature bound near the diagonal is required. -/
structure Regular (U : E → ℝ) (c : E) (L : ℝ≥0) (m R : ℝ) : Prop where
  strict : StrictConvexOn ℝ univ U
  diff : Differentiable ℝ U
  smooth : LipschitzWith L (gradient U)
  finite : gibbsPartition U ≠ ⊤
  minimum : IsMinOn U univ c
  pos : 0 < (L : ℝ)
  curvature : 0 < m
  radius : 0 ≤ R
  far : LongSecants U m R

/-- Per-coordinate second moment bound. -/
def spread (m R : ℝ) := R ^ 2 + 2 / m

/-- Lower coefficient of the stationary error in units of h√d. -/
def biasLower (L : ℝ≥0) (m R : ℝ) :=
  1 / (4 * (L : ℝ) * spread m R * Real.sqrt (spread m R))

/-- Upper coefficient of the stationary error in units of h√d. -/
def biasUpper (L : ℝ≥0) (m R : ℝ) :=
  rootBias L (convexUlaGradientGridCap 1 L) (4 * loss L m R / 5) (retention L m R) (Real.exp 4)

/-- Prefactor for a point at distance at most K√d from the mode. -/
def startFactor (L : ℝ≥0) (m R K : ℝ) :=
  2 * Real.sqrt (K ^ 2 + spread m R) * Real.exp (-Real.log (Real.sqrt (retention L m R)))

/-- Exponential decay rate in elapsed time. -/
def rate (L : ℝ≥0) (m R : ℝ) := rootDecay (retention L m R) 1

/-- The reversible-grid estimate grows at most as the square root of dimension. -/
theorem grid_bound (d : ℕ) [NeZero d] (L : ℝ≥0) :
    convexUlaGradientGridCap d L ≤ convexUlaGradientGridCap 1 L * Real.sqrt d := by
  have hd : 1 ≤ (d : ℝ) := by exact_mod_cast NeZero.one_le
  have hr (a : ℝ) (ha : 0 ≤ a) :
      (a * (d : ℝ) ^ 2) ^ (1 / 4 : ℝ) = a ^ (1 / 4 : ℝ) * Real.sqrt d := by
    rw [Real.mul_rpow ha (by positivity), ← Real.rpow_natCast_mul (by positivity),
      Real.sqrt_eq_rpow]
    norm_num
  have h₁ : (L : ℝ) ^ 2 * d * ((d : ℝ) + 2) ≤ ((L : ℝ) ^ 2 * 3) * (d : ℝ) ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (L : ℝ) ^ 2 * d)]
  unfold convexUlaGradientGridCap
  rw [hr 3 (by norm_num)]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (Real.rpow_le_rpow (by positivity) h₁ (by norm_num : (0 : ℝ) ≤ 1/4)) le_rfl)
    L.coe_nonneg) ?_
  rw [hr _ (by positivity)]
  norm_num
  exact le_of_eq (by ring)

variable {U : EuclideanSpace ℝ (Fin d) → ℝ} {c : EuclideanSpace ℝ (Fin d)}
  {L : ℝ≥0} {m R K : ℝ}

theorem Regular.constants (p : Regular U c L m R) (K : ℝ) :
    0 < biasLower L m R ∧ 0 < biasUpper L m R ∧ 0 < startFactor L m R K ∧
    0 < rate L m R ∧ 0 < rootMaxStep L 1 := by
  have hL := p.pos
  have hm := p.curvature
  have hS : 0 < spread m R := by unfold spread; positivity
  obtain ⟨hq, hq'⟩ := retention_bounds L hm R
  have hr : Real.sqrt (retention L m R) < 1 := by simpa using Real.sqrt_lt_sqrt hq.le hq'
  have hgap := sub_pos.mpr hr
  have hl := Real.log_neg (Real.sqrt_pos.mpr hq) hr
  have hd : 0 < loss L m R :=
    (rootLoss_bounds (4 * L) (by unfold duration; positivity : 0 < duration m R)).1
  refine ⟨by unfold biasLower; positivity, ?_, by unfold startFactor; positivity,
    div_pos (neg_pos.mpr hl) (by norm_num), by unfold rootMaxStep rootExponent; positivity⟩
  unfold biasUpper rootBias convexUlaBlockError convexUlaGradientGridCap
  positivity

set_option maxHeartbeats 800000 in
-- The shared weighted estimate expands the full iterate and invariant moment conditions.
/-- The invariant law has bias between b h√d and B h√d. For a deterministic
start the additional error decays exponentially at a dimension-free rate. -/
theorem Regular.bounds [NeZero d] (p : Regular U c L m R) {h : ℝ}
    (hh : 0 < h) (hle : h ≤ rootMaxStep L 1) :
    ∃ ν : ProbabilityMeasure E, ulaLawStep U h ν = ν ∧
      (∀ ρ : ProbabilityMeasure E, ulaLawStep U h ρ = ρ → ρ = ν) ∧
      ENNReal.ofReal (biasLower L m R * Real.sqrt d * h) ≤ wasserstein2 ν (gibbsMeasure U) ∧
      wasserstein2 ν (gibbsMeasure U) ≤ ENNReal.ofReal (biasUpper L m R * Real.sqrt d * h) ∧
      ∀ K : ℝ, 0 ≤ K → ∀ x : E, ‖x - c‖ ≤ K * Real.sqrt d → ∀ n : ℕ,
        wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) ν ≤
          ENNReal.ofReal (startFactor L m R K * Real.sqrt d *
            Real.exp (-(rate L m R * n * h))) := by
  have hc := p.strict.convexOn
  have hm := p.curvature
  have hR := p.radius
  have hL := p.pos
  have hcrit : gradient U c = 0 := by
    rw [gradient, (p.minimum.isLocalMin Filter.univ_mem).fderiv_eq_zero, map_zero]
  let b := 2 * R + 4 / m
  have htail := p.far.tail hm hR hc p.diff c p.minimum
  have hsetup := ula_root_setup U L hL hc p.diff p.smooth p.finite c p.minimum
    1 b zero_lt_one (by unfold b; positivity) htail
  rw [finrank_euclideanSpace_fin] at hsetup
  obtain ⟨ha, hH, hhalf, hHL, hπ, hS⟩ := hsetup
  let a := rootA d L 1 b
  let β := 4 * loss L m R / 5
  let q := retention L m R
  have hd := rootLoss_bounds (4 * L) (show 0 < duration m R by unfold duration; positivity)
  have hβ : 0 ≤ β := by unfold β loss; have := hd.1; positivity
  obtain ⟨hq, hq'⟩ := retention_bounds L hm R
  have hG := stationaryBrownianDriftConstant_le_gradient_grid_cap U L hc p.diff p.smooth p.finite
  rw [Fintype.card_fin] at hG
  have hs (s : ℝ) (hs : s ≤ rootMaxStep L 1) : s * (L : ℝ) ≤ 1 / 4 := by
    have hcap : s ≤ 1 / (4 * (L : ℝ)) :=
      hs.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [(le_div_iff₀ (by positivity)).mp hcap]
  have hv (z : E) : 1 ≤ harrisLyapunov a (z - c) :=
    Real.one_le_exp (mul_nonneg ha.le (zero_le_one.trans (one_le_harrisRadius _)))
  have hup := ula_root_estimates U L hL hc p.diff p.smooth p.finite c
    (convexUlaGradientGridCap 1 L * Real.sqrt d) a β q (Real.exp 4) (rootMaxStep L 1)
    (hG.trans (grid_bound d L)) hcrit ha hβ hq.le hq' (Real.exp_nonneg _) hhalf hHL hπ
    (fun s h₁ h₂ ↦ (hS s h₁ h₂).2.1) (fun s h₁ h₂ ↦ (hS s h₁ h₂).2.2.1)
    (fun s h₁ h₂ ↦ (hS s h₁ h₂).2.2.2)
    (fun s h₁ h₂ ↦ p.far.iterate hm hR hc p.diff p.smooth h₁
      (h₂.trans (hhalf.trans (by norm_num))) (hs s h₂) _ hv) hq hH
  obtain ⟨ν, hinv, huniq, hfin, _, hu, _⟩ := hup.2.2.2.2 h hh hle
  have hν := (hS h hh hle).2.2.1 ν hinv
  simp_rw [harrisLyapunov_sq] at hν
  obtain ⟨hmem, _⟩ := centered_sq_moment_le_of_radial_lyapunov (ν : Measure E) c
    (2 * a) (Real.exp 4) (mul_pos (by norm_num) ha) (Real.exp_nonneg _) hν
  have hstep := hs h hle
  have hstep' : h * (L : ℝ) ≤ 1 := by linarith only [hstep]
  obtain ⟨hvar, _, hlo⟩ := moment_bias_lower U L hL hc p.diff p.smooth p.finite c hcrit
    m R hm hR p.far h hh hstep' ν hinv hmem
  refine ⟨ν, hinv, huniq, hlo, ?_, ?_⟩
  · refine (ENNReal.ofReal_toReal hfin).ge.trans (ENNReal.ofReal_le_ofReal (hu.trans_eq ?_))
    unfold biasUpper rootBias convexUlaBlockError
    dsimp only [β, q]
    ring
  · intro K hK x hx n
    have hh₁ := hle.trans (hhalf.trans (by norm_num : (1:ℝ)/2 ≤ 1))
    apply point_mixing U L hc p.diff p.smooth hh hh₁ hstep' ν hinv c
      (show 0 < spread m R by unfold spread; positivity) hvar hmem hq hq' _ hK x hx n
    intro j u v
    refine (p.far.iterate hm hR hc p.diff p.smooth hh hh₁ hstep
      (fun _ ↦ 1) (fun _ ↦ le_rfl) j u v).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by unfold loss; linarith only [hd.2]) (sq_nonneg _)) (pow_nonneg hq.le _)

/-- Error against the Gibbs law at every iterate, including time zero. -/
theorem Regular.control [NeZero d] (p : Regular U c L m R)
    (hK : 0 ≤ K) (x : E) (hx : ‖x - c‖ ≤ K * Real.sqrt d) :
    RootControl U x (startFactor L m R K * Real.sqrt d) (biasUpper L m R * Real.sqrt d)
      (rate L m R) (rootMaxStep L 1) := by
  obtain ⟨_, hB, hA, hr, hH⟩ := p.constants K
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have := isProbabilityMeasure_gibbs_of_finite_partition U p.diff.continuous p.finite
  refine ⟨by positivity, by positivity, hr, hH, fun h hh hle n ↦ ?_⟩
  obtain ⟨ν, _, _, _, hb, hmix⟩ := p.bounds hh hle
  have := ulaLawStep_iterate_isProbability U L p.smooth h (Measure.dirac x) n
  exact (WassersteinMixing.wasserstein2_triangle _ (ν : Measure E) _).trans
    ((add_le_add (hmix K hK x hx n) hb).trans_eq
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm)

end ULA.StrictConvex
