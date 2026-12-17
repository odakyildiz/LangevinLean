import UnadjustedLangevin.Convex.ColdIsotropicTail

set_option linter.style.header false

/-! # A numerical certificate for the optimal cold-start count on a unit Gaussian -/

noncomputable section

namespace ULA.Convex

local notation "E" => EuclideanSpace ℝ (Fin 1)

lemma gaussian_mean_lower {h : ℝ} (hh : 0 < h) (hcap : h ≤ 0.04) :
    0.02614 - 0.609 * h ≤ (1 - h) ^ 149 := by
  let t := (0.96352 : ℝ)
  have ht : 0 < t := by unfold t; norm_num
  have h₁ : 149 * t ^ 148 ≤ 0.609 := by unfold t; norm_num
  have h₂ : 0.02614 ≤ t ^ 149 + 149 * t ^ 148 * 0.03648 := by unfold t; norm_num
  have hb : -2 ≤ (0.03648 - h) / t := by
    apply (le_div_iff₀ ht).mpr
    unfold t
    linarith
  have hmul : t * (1 + (0.03648 - h) / t) = 1 - h := by
    rw [mul_add, mul_div_cancel₀ _ ht.ne']
    unfold t
    ring
  have hpow := mul_le_mul_of_nonneg_left (one_add_mul_le_pow hb 149)
    (pow_nonneg ht.le 149)
  rw [← mul_pow, hmul] at hpow
  calc
    _ ≤ t ^ 149 + 149 * t ^ 148 * (0.03648 - h) := by
      linarith only [h₂, mul_le_mul_of_nonneg_right h₁ hh.le]
    _ = t ^ 149 * (1 + (↑(149 : ℕ) : ℝ) * ((0.03648 - h) / t)) := by
      push_cast
      field_simp
    _ ≤ _ := hpow

private lemma gaussian_mean_upper : (1 - (0.03628 : ℝ)) ^ 150 ≤ 0.003915 := by
  norm_num

private lemma gaussian_scale_relation {q h : ℝ} (hq : q ^ 2 ≤ 1) (hh : h ≤ 0.04) :
    let e := Real.sqrt (1 - q ^ 2) * (Real.sqrt (1 - h / 2))⁻¹ - 1
    (e + 1) ^ 2 * (1 - h / 2) = 1 - q ^ 2 := by
  intro e
  have hd : 0 < 1 - h / 2 := by linarith
  unfold e
  rw [sub_add_cancel, mul_pow, inv_pow, Real.sq_sqrt (sub_nonneg.mpr hq),
    Real.sq_sqrt hd.le, mul_assoc, inv_mul_cancel₀ hd.ne', mul_one]

private lemma gaussian_infeasible {h q : ℝ} (hh : 0 < h) (hcap : h ≤ 0.04)
    (hq' : 0.02614 - 0.609 * h ≤ q) :
    let e := Real.sqrt (1 - q ^ 2) * (Real.sqrt (1 - h / 2))⁻¹ - 1
    (0.010002 : ℝ) ^ 2 < q ^ 2 + e ^ 2 := by
  intro e
  by_contra! herr
  have hq : q ^ 2 ≤ 1 := by linarith only [herr, sq_nonneg e]
  have heq : (e + 1) ^ 2 * (1 - h / 2) = 1 - q ^ 2 := gaussian_scale_relation hq hcap
  have he : 0.259 * h - 0.000215 ≤ e := by
    apply (mul_le_mul_iff_left₀ (by linarith only [hcap] : 0 < 2 - h)).mp
    refine le_trans (b := h / 2 - 0.000100041) ?_ ?_
    · linarith only [sq_nonneg (h - 0.035), hcap]
    · linarith only [heq, herr, mul_nonneg hh.le (sq_nonneg e)]
  have hsep : 0.010002 < 0.394 * q + 0.919 * e := by linarith only [hq', he, hcap]
  have hcs : (0.394 * q + 0.919 * e) ^ 2 ≤ q ^ 2 + e ^ 2 := by
    linarith only [sq_nonneg (0.919 * q - 0.394 * e), sq_nonneg e, sq_nonneg q]
  exact (not_lt_of_ge (hcs.trans herr))
    ((sq_lt_sq₀ (by norm_num) (by linarith only [hsep])).mpr hsep)

private lemma gaussian_feasible (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 0.003915) :
    let e := Real.sqrt (1 - q ^ 2) * (Real.sqrt (1 - 0.03628 / 2))⁻¹ - 1
    q ^ 2 + e ^ 2 ≤ (0.009998 : ℝ) ^ 2 := by
  intro e
  have hsq := pow_le_pow_left₀ hq hq' 2
  have heq : (e + 1) ^ 2 * (1 - 0.03628 / 2) = 1 - q ^ 2 :=
    gaussian_scale_relation (by linarith only [hsq]) (by norm_num)
  have hpos : 0 ≤ e + 1 := by unfold e; rw [sub_add_cancel]; positivity
  have hlo : 1 ≤ e + 1 := by
    apply (sq_le_sq₀ zero_le_one hpos).mp
    linarith only [heq, hsq]
  have hhi : e + 1 ≤ 1.009196 := by
    apply (sq_le_sq₀ hpos (by norm_num)).mp
    linarith only [heq, sq_nonneg q]
  have he : e ^ 2 ≤ (0.009196 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hlo]) (by linarith only [hhi]) 2
  linarith only [hsq, he]

/-- The witness fixes the step before quantifying over all subsequent iterates. -/
theorem unit_reference_150_margin (c x : E) (hx : ‖x - c‖ = 1) :
    ∀ n ≥ 150, wasserstein2
      ((ulaLawStep (displacedFlatPotential 1 c) 0.03628)^[n] (MeasureTheory.Measure.dirac x))
      (gibbsMeasure (displacedFlatPotential 1 c)) ≤ ENNReal.ofReal 0.009998 := by
  rw [← iSup₂_le_iff]
  change coldUlaTailError (displacedFlatPotential 1 c) x 0.03628 150 ≤ _
  rw [displaced_flat_tail_exact c x (by norm_num) (by norm_num) (by norm_num), max_le_iff,
    ENNReal.ofReal_le_ofReal_iff (by norm_num), ENNReal.ofReal_le_ofReal_iff (by norm_num),
    Real.sqrt_le_iff]
  simp only [Nat.cast_one, Real.sqrt_one, div_one, hx, one_pow, one_mul, mul_one]
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · convert gaussian_feasible _ (pow_nonneg (by norm_num) _) gaussian_mean_upper using 1
  · have hs : 0 < Real.sqrt (1 - 0.03628 / 2) := by positivity
    have hb : (1:ℝ) / 1.009998 ≤ Real.sqrt (1 - 0.03628 / 2) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hi : (Real.sqrt (1 - 0.03628 / 2))⁻¹ ≤ 1.009998 := by
      rw [← one_div, div_le_iff₀ hs]
      linarith only [(div_le_iff₀ (by norm_num : (0:ℝ) < 1.009998)).mp hb]
    linarith only [hi]

/-- The margin on the lower side also persists for a slightly larger tolerance. -/
theorem unit_reference_149_margin (c x : E) (hx : ‖x - c‖ = 1) :
    149 ∉ coldUlaCounts (displacedFlatPotential 1 c) x 0.010002 := by
  intro hn
  have hcount := displaced_flat_count_iff c x (show (0 : ℝ) < 1 by norm_num)
    (show (0 : ℝ) < 0.010002 by norm_num) 149
  simp only [Nat.cast_one, Real.sqrt_one, div_one, hx, one_pow, one_mul, mul_one] at hcount
  obtain ⟨h, hh, hbound, hgood⟩ := hcount.mp hn
  have hcap : h ≤ 0.04 := by linarith only [hbound]
  exact (gaussian_infeasible hh hcap (gaussian_mean_lower hh hcap)).not_ge hgood

/-- The witness fixes the step before quantifying over all subsequent iterates. -/
theorem unit_reference_150 (c x : E) (hx : ‖x - c‖ = 1) :
    ∀ n ≥ 150, wasserstein2
      ((ulaLawStep (displacedFlatPotential 1 c) 0.03628)^[n] (MeasureTheory.Measure.dirac x))
      (gibbsMeasure (displacedFlatPotential 1 c)) ≤ ENNReal.ofReal 0.01 := by
  intro n hn
  exact (unit_reference_150_margin c x hx n hn).trans (ENNReal.ofReal_le_ofReal (by norm_num))

/-- For unit precision and unit displacement in dimension one, exactly
150 gradients suffice to reach and maintain error 1/100 at a fixed step. -/
theorem root_gaussian_150 (c x : E) (hx : ‖x - c‖ = 1) :
    IsLeast (coldUlaCounts (displacedFlatPotential 1 c) x (1 / 100)) 150 := by
  constructor
  · refine ⟨0.03628, by norm_num, ?_⟩
    convert unit_reference_150 c x hx using 3
    norm_num
  · intro n hn
    by_contra! he
    obtain ⟨h, hh, hg⟩ := hn
    apply unit_reference_149_margin c x hx
    refine ⟨h, hh, fun m hm ↦ (hg m (by omega)).trans ?_⟩
    exact ENNReal.ofReal_le_ofReal (by norm_num)

end ULA.Convex
