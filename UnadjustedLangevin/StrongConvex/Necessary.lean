import UnadjustedLangevin.StrongConvex.Contraction
import UnadjustedLangevin.StrongConvex.Bias
import UnadjustedLangevin.Convex.ColdStepLimit
import UnadjustedLangevin.Convex.ColdSpread

set_option linter.style.header false

/-! # A necessary step size and an iteration bound for every target

No stability or convergence hypothesis is imposed on the candidate step.
All sufficiently late iterates have bounded second moments if the tail is
accurate. A step above the bias threshold would force linear moment growth.
-/

noncomputable section
open MeasureTheory Set ULA.Convex
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.StrongConvex

/-- Reciprocal of the per-target stationary bias coefficient. -/
def stepFactor (m : ℝ) (L : ℝ≥0) := 2 * (m + (L : ℝ)) / (m * Real.sqrt m)

/-- Relative accuracy ensuring both a stable step and a positive time floor. -/
def window (m : ℝ) (L : ℝ≥0) :=
  min 1 (min (1 / ((L : ℝ) * stepFactor m L)) (1 / (2 * Real.sqrt L)))

/-- A step above the necessary threshold forces a fixed positive increase
in the second moment, uniformly over all laws within the prescribed tolerance. -/
theorem moment_growth {A G d m h ε : ℝ} {L : ℝ≥0}
    (hd : 0 < d) (hm : 0 < m) (hh : 0 < h) (he : 0 < ε)
    (hG : 0 ≤ G) (henergy : m * A ≤ G)
    (hgap : A - d ≤ (Real.sqrt G + (L : ℝ) * Real.sqrt (d / m)) * ε)
    (hbig : stepFactor m L * ε / Real.sqrt d < h) :
    h * min (2 * d) ((h - stepFactor m L * ε / Real.sqrt d) * (m * d)) ≤
      -2 * h * A + h ^ 2 * G + 2 * h * d := by
  let H := stepFactor m L * ε / Real.sqrt d
  have hH : 0 < H := by unfold H stepFactor; positivity
  have hδ : 0 < h - H := sub_pos.mpr hbig
  have h₁ : min (2 * d) ((h - H) * (m * d)) ≤ 2 * d := min_le_left _ _
  have h₂ : min (2 * d) ((h - H) * (m * d)) ≤ (h - H) * (m * d) := min_le_right _ _
  apply (mul_le_mul_of_nonneg_left (show min (2 * d) ((h - H) * (m * d)) ≤
    -2 * A + h * G + 2 * d from ?_) hh.le).trans_eq (by ring)
  rcases le_total A d with hA | hA
  · rcases le_total 2 (h * m) with hlarge | hsmall
    · apply h₁.trans
      apply (mul_le_mul_iff_right₀ hm).mp
      linarith only [henergy, mul_le_mul_of_nonneg_right hlarge hG]
    · apply h₂.trans
      linarith only [mul_le_mul_of_nonneg_left henergy hh.le,
        mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hsmall),
        mul_pos hH (mul_pos hm hd)]
  · have hmd := (mul_le_mul_of_nonneg_left hA hm.le).trans henergy
    have hG₀ : 0 < G := (mul_pos hm hd).trans_le hmd
    have hcontrol : 2 * (A - d) ≤ H * G := by
      rcases hA.eq_or_lt with hEq | hlt
      · rw [hEq, sub_self, mul_zero]
        positivity
      let s := 2 * (A - d) / G
      have hs : 0 < s := div_pos (mul_pos (by norm_num) (sub_pos.mpr hlt)) hG₀
      have hsG : s * G = 2 * (A - d) := div_mul_cancel₀ _ hG₀.ne'
      have hb := bias_of_energy hm L.coe_nonneg hd hs (Real.sqrt_nonneg G) he.le
        (by rw [Real.sq_sqrt hG]; exact hmd)
        (by rw [Real.sq_sqrt hG]; linarith only [hsG, hgap])
      have hsH : s ≤ H := by
        unfold H stepFactor
        field_simp at hb ⊢
        linarith only [hb]
      exact hsG.ge.trans (mul_le_mul_of_nonneg_right hsH hG)
    apply h₂.trans
    linarith only [hcontrol, mul_le_mul_of_nonneg_left hmd hδ.le]

variable {d : ℕ} [NeZero d] {U : EuclideanSpace ℝ (Fin d) → ℝ}
  {m h ε : ℝ} {L : ℝ≥0}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The necessary step size holds for every starting law and every tolerance.
Only the tail is required to have finite transport error. -/
theorem A1.step_cap (p : A1 U m L) (μ : Measure E) [IsProbabilityMeasure μ]
    (hh : 0 < h) (he : 0 < ε) (N : ℕ)
    (ha : ∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] μ) (gibbsMeasure U) ≤
      ENNReal.ofReal ε) :
    h ≤ stepFactor m L * ε / Real.sqrt d := by
  by_contra! hbig
  obtain ⟨c, hc, _⟩ := p.target.2.2
  have hcrit : gradient U c = 0 := by
    rw [gradient, (hc.isLocalMin Filter.univ_mem).fderiv_eq_zero, map_zero]
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hm := p.curvature
  have hπ := memLp_sub_const_gibbsMeasure U m hm p.diff p.strong c
  let S := (Real.sqrt (∫ x, ‖x - c‖ ^ 2 ∂gibbsMeasure U) + ε) ^ 2
  let ν (i : ℕ) := (ulaLawStep U h)^[N + i] μ
  let M (i : ℕ) := ∫ x, ‖x - c‖ ^ 2 ∂ν i
  let δ := h * min (2 * (d : ℝ)) ((h - stepFactor m L * ε / Real.sqrt d) * (m * d))
  have hS : 0 < S := by unfold S; positivity
  have hδ : 0 < δ := by unfold δ; have := sub_pos.mpr hbig; positivity
  have htail (i : ℕ) : MemLp (fun x ↦ x - c) 2 (ν i) ∧ M i ≤ S :=
    moment_of_accuracy c hπ he (ha _ (Nat.le_add_right N i))
  have hg (i : ℕ) : M i + δ ≤ M (i + 1) := by
    have : IsProbabilityMeasure (ν i) :=
      ulaLawStep_iterate_isProbability U L p.smooth h μ (N + i)
    have hx := (htail i).1
    have henergy := gradient_energy_lower U m hm p.strong p.diff L p.smooth c hc (ν i) hx
    have hgap := radial_gap_le U m hm p.strong p.diff L p.smooth c hc (ν i) hx
      ε he.le (ha _ (Nat.le_add_right N i))
    have hstep := (convex_ula_radial_moment_step U L p.smooth c hcrit h hh (ν i) hx).2
    have hnext : ν (i + 1) = ulaLawStep U h (ν i) := by
      unfold ν
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
    rw [← hnext, finrank_euclideanSpace_fin] at hstep
    unfold M δ
    linarith only [hstep, moment_growth hd hm hh he
      (integral_nonneg fun x ↦ sq_nonneg _) henergy hgap hbig]
  have hle := bounded_increments (M := M) (δ := S * δ) hS (fun i ↦ (htail i).2)
    (fun i ↦ by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hg i) hS.le)
  exact (mul_pos hS hδ).not_ge hle

/-- Every deterministic start incurs a dimension-explicit cost. The step
needed for persistence limits how fast the noise can create the target spread. -/
theorem A1.count_lower (p : A1 U m L) (x₀ : E)
    (he : 0 < ε) (he' : ε ≤ window m L * Real.sqrt d) :
    Real.sqrt d / ε / (8 * (L : ℝ) * stepFactor m L) ≤
      (coldUlaOptimalCount U x₀ ε : ℝ) := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hL := p.pos
  have hm := p.curvature
  have hD : 0 < stepFactor m L := by unfold stepFactor; positivity
  let N := coldUlaOptimalCount U x₀ ε
  obtain ⟨h, hh, ha⟩ := ((p.convex_data.cold_matching x₀).1 ε he).1
  have hw {z : ℝ} (hz : window m L ≤ z) : ε ≤ z * Real.sqrt d :=
    he'.trans (mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg _))
  have hcap := p.step_cap (Measure.dirac x₀) hh he N ha
  have hstep : h * (L : ℝ) ≤ 1 := by
    have he₁ := hw (z := 1 / ((L : ℝ) * stepFactor m L))
      ((min_le_right _ _).trans (min_le_left _ _))
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at he₁
    apply (mul_le_mul_of_nonneg_right hcap hL.le).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [he₁]
  have he₂ : ε ≤ Real.sqrt (d / (L : ℝ)) / 2 := by
    rw [Real.sqrt_div hd.le]
    exact (hw (z := 1 / (2 * Real.sqrt L))
      ((min_le_right _ _).trans (min_le_right _ _))).trans_eq (by ring)
  have ht := convex_ula_cold_spread U L hL p.convex_data.1 p.diff p.smooth p.target.2.1
    x₀ hh hstep he N (ha N le_rfl)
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

end ULA.StrongConvex
