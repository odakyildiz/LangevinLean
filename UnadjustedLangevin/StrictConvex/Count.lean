import UnadjustedLangevin.StrictConvex.Bounds
import UnadjustedLangevin.Convex.ColdTheorem

set_option linter.style.header false

/-! # Dimension-explicit counts over all positive fixed steps -/

noncomputable section
open MeasureTheory Set ULA.Convex
open scoped ENNReal NNReal

namespace ULA.StrictConvex

/-- Sufficient count coefficient. The tolerance is measured in units of √d. -/
def countFactor (L : ℝ≥0) (m R K : ℝ) := rootCountFactor
  (startFactor L m R K) (biasUpper L m R) (rate L m R) (rootMaxStep L 1)

/-- Necessary step coefficient on the range ε ≤ √d. -/
def stepFactor (L : ℝ≥0) (m R : ℝ) :=
  4 * (L : ℝ) * (Real.sqrt (spread m R) + 1) ^ 3

/-- Relative tolerance ensuring stability and a positive elapsed-time floor. -/
def window (L : ℝ≥0) (m R : ℝ) :=
  min 1 (min (1 / ((L : ℝ) * stepFactor L m R)) (1 / (2 * Real.sqrt L)))

variable {d : ℕ} [NeZero d] {U : EuclideanSpace ℝ (Fin d) → ℝ}
  {c : EuclideanSpace ℝ (Fin d)} {L : ℝ≥0} {m R K ε : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem Regular.factors (p : Regular U c L m R) (K : ℝ) :
    0 < countFactor L m R K ∧ 0 < stepFactor L m R ∧ 0 < window L m R := by
  have hL := p.pos
  obtain ⟨_, hB, _, hr, hH⟩ := p.constants K
  have hs : 0 < stepFactor L m R := by unfold stepFactor; positivity
  exact ⟨by unfold countFactor rootCountFactor; positivity, hs, by unfold window; positivity⟩

/-- A single step suffices for the full tail. Normalizing ε before rounding the
count keeps the coefficient and the relative tolerance interval dimension-free. -/
theorem Regular.sufficient (p : Regular U c L m R) (hK : 0 ≤ K)
    (x : E) (hx : ‖x - c‖ ≤ K * Real.sqrt d) (he : 0 < ε) (he' : ε ≤ Real.sqrt d) :
    let u := ε / Real.sqrt d
    let A := startFactor L m R K
    let B := biasUpper L m R
    let h := min (rootMaxStep L 1) (u / (2 * B))
    let N := rootCount A B (rate L m R) u h
    0 < h ∧ coldUlaTailError U x h N ≤ ENNReal.ofReal ε ∧
      coldUlaOptimalCount U x ε ≤ N ∧
      (N : ℝ) ≤ countFactor L m R K * (Real.sqrt d / ε) * (1 + Real.log (Real.sqrt d / ε)) := by
  intro u A B h N
  obtain ⟨_, hB, hA, hr, hH⟩ := p.constants K
  have hd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have hu : 0 < u := div_pos he hd
  have hu' : u ≤ 1 := (div_le_one hd).mpr he'
  have hh : 0 < h := lt_min hH (div_pos hu (mul_pos (by norm_num) hB))
  have hs : B * h < u := by
    have ht : h ≤ u / (2 * B) := min_le_right _ _
    linarith only [(le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) hB)).mp ht, hu]
  have hctrl := p.control hK x hx
  have ha (n : ℕ) (hn : N ≤ n) :
      wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        ENNReal.ofReal ε := by
    have hb := (rootCount_le_iff hA hr hh hs n).mp hn
    refine (hctrl.2.2.2.2 h hh (min_le_left _ _) n).trans (ENNReal.ofReal_le_ofReal ?_)
    have hmul := (le_div_iff₀ hd).mp hb
    change A * Real.sqrt d * _ + B * Real.sqrt d * h ≤ ε
    dsimp only [A, B] at *
    linarith only [hmul]
  refine ⟨hh, iSup₂_le ha, Nat.sInf_le (show N ∈ coldUlaCounts U x ε from ⟨h, hh, ha⟩),
    (root_count_bound hA hB hr hH hu hu').trans_eq ?_⟩
  unfold u countFactor
  rw [one_div_div, div_div_eq_mul_div]
  ring

/-- Absolute Euclidean error ε, with all constants outside the dimension factor. -/
theorem Regular.count_upper (p : Regular U c L m R) (hK : 0 ≤ K)
    (x : E) (hx : ‖x - c‖ ≤ K * Real.sqrt d) (he : 0 < ε) (he' : ε ≤ Real.sqrt d) :
    (coldUlaOptimalCount U x ε : ℝ) ≤
      countFactor L m R K * (Real.sqrt d / ε) * (1 + Real.log (Real.sqrt d / ε)) := by
  obtain ⟨_, _, hN, hu⟩ := p.sufficient hK x hx he he'
  exact (Nat.cast_le.mpr hN).trans hu

/-- The radial second moment of the Gibbs law has an explicit bound. -/
theorem Regular.gibbs_moment (p : Regular U c L m R) :
    (∫ z, ‖z - c‖ ^ 2 ∂gibbsMeasure U) ≤ spread m R * d := by
  have hcrit : gradient U c = 0 := by
    rw [gradient, (p.minimum.isLocalMin Filter.univ_mem).fderiv_eq_zero, map_zero]
  have := isProbabilityMeasure_gibbs_of_finite_partition U p.diff.continuous p.finite
  have hπ : MemLp (fun z ↦ z - c) 2 (gibbsMeasure U) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (convex_gibbs_integrable_norm_pow U p.diff.continuous p.strict.convexOn p.finite c 2)
  have hvir := convex_gibbs_integral_radial_score U L p.strict.convexOn p.diff p.smooth
    p.finite c hcrit
  rw [finrank_euclideanSpace_fin] at hvir
  exact moment_of_virial U L p.pos p.strict.convexOn p.diff p.smooth c hcrit m R
    p.curvature p.far 0 le_rfl (by simp) _ hπ (by simpa using hvir)

/-- Every successful step is O(ε/√d), even when stability is not assumed. -/
theorem Regular.step_cap (p : Regular U c L m R) (x : E)
    (he : 0 < ε) (he' : ε ≤ Real.sqrt d) {h : ℝ} (hh : 0 < h) (N : ℕ)
    (ha : ∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
      ENNReal.ofReal ε) :
    h ≤ stepFactor L m R * ε / Real.sqrt d := by
  have hc : gradient U c = 0 := by
    rw [gradient, (p.minimum.isLocalMin Filter.univ_mem).fderiv_eq_zero, map_zero]
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hm := p.curvature
  have hS : 0 ≤ spread m R := by unfold spread; positivity
  have hb := convex_ula_persistent_step_le U L p.pos p.strict.convexOn p.diff p.smooth
    p.finite c hc (Measure.dirac x) hh he N ha
  rw [finrank_euclideanSpace_fin] at hb
  have hr := Real.sqrt_le_sqrt p.gibbs_moment
  rw [Real.sqrt_mul hS] at hr
  refine hb.trans ?_
  calc
    _ ≤ 4 * (L : ℝ) * (Real.sqrt (spread m R) * Real.sqrt d + Real.sqrt d) ^ 3 /
        (d : ℝ) ^ 2 * ε := by gcongr
    _ = _ := by
      unfold stepFactor
      rw [← add_one_mul, mul_pow, pow_succ (Real.sqrt (d : ℝ)) 2, Real.sq_sqrt hd.le]
      field_simp
      rw [Real.sq_sqrt hd.le]

/-- A lower bound for each target, from any deterministic point. The sharper
logarithmic lower bound for the worst case is proved separately. -/
theorem Regular.count_lower (p : Regular U c L m R) (x : E)
    (he : 0 < ε) (he' : ε ≤ window L m R * Real.sqrt d) :
    Real.sqrt d / ε / (8 * (L : ℝ) * stepFactor L m R) ≤ (coldUlaOptimalCount U x ε : ℝ) := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hL := p.pos
  have hD := (p.factors 0).2.1
  let N := coldUlaOptimalCount U x ε
  obtain ⟨h, hh, ha⟩ := (coldUlaOptimalCount_isLeast d U L hL p.strict.convexOn
    p.diff p.smooth p.finite x he).1
  have hw {z : ℝ} (hz : window L m R ≤ z) : ε ≤ z * Real.sqrt d :=
    he'.trans (mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg _))
  have hcap := p.step_cap x he (by simpa using hw (z := 1) (min_le_left _ _)) hh N ha
  have hstep : h * (L : ℝ) ≤ 1 := by
    have he₁ := hw (z := 1 / ((L : ℝ) * stepFactor L m R))
      ((min_le_right _ _).trans (min_le_left _ _))
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at he₁
    apply (mul_le_mul_of_nonneg_right hcap hL.le).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [he₁]
  have he₂ : ε ≤ Real.sqrt (d / (L : ℝ)) / 2 := by
    rw [Real.sqrt_div hd.le]
    exact (hw (z := 1 / (2 * Real.sqrt L))
      ((min_le_right _ _).trans (min_le_right _ _))).trans_eq (by ring)
  have ht := convex_ula_cold_spread U L hL p.strict.convexOn p.diff p.smooth p.finite
    x hh hstep he N (ha N le_rfl)
  rw [finrank_euclideanSpace_fin] at ht
  have hfloor : 1 / (8 * (L : ℝ)) ≤ (N : ℝ) * h := by
    calc
      _ = (Real.sqrt (d / (L : ℝ)) / 2) ^ 2 / (2 * d) := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
        field_simp
        ring
      _ ≤ (Real.sqrt (d / (L : ℝ)) - ε) ^ 2 / (2 * d) := by gcongr; linarith only [he₂]
      _ ≤ _ := ht (by linarith only [he, he₂])
  have ht' := hfloor.trans (mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg N))
  change _ ≤ (N : ℝ)
  field_simp at ht' ⊢
  linarith only [ht']

end ULA.StrictConvex
