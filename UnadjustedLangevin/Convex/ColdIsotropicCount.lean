import UnadjustedLangevin.Convex.ColdIsotropicLower
import UnadjustedLangevin.Convex.ColdIsotropicUpper
import UnadjustedLangevin.Convex.ColdIsotropicRate
import UnadjustedLangevin.Convex.ColdNormalization

set_option linter.style.header false

/-! # Matching joint complexity and the exact Gaussian leading constant

The target has precision α, dimension d and center at unit distance from the prescribed
origin. There is no bound on its scale. All constants in the finite estimates are numerical.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ULA.Convex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A single fixed step and an explicit sufficient integer count. -/
theorem coldIsotropic_sufficient {α ε δ : ℝ} (ha : 0 < α) (c : E) (hc : ‖c‖ = 1)
    (he : 0 < ε) (hd : 0 < δ) (hd₁ : δ ≤ 1)
    (hsmall : 8 * ε ≤ δ * (Real.sqrt (d : ℝ) / Real.sqrt α)) :
    let b := Real.sqrt (d : ℝ) / Real.sqrt α
    let t := 4 * ε / ((1 + δ) * b)
    let h := t / α
    0 < h ∧ ∀ n : ℕ, ⌈(coldIsotropicTime b ε + Real.log (8 / δ)) / t⌉₊ ≤ n →
      wasserstein2 ((ulaLawStep (displacedFlatPotential α c) h)^[n] (Measure.dirac 0))
        (gibbsMeasure (displacedFlatPotential α c)) ≤ ENNReal.ofReal ε := by
  intro b t h
  have hb : 0 < b := div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos _)))
    (Real.sqrt_pos.mpr ha)
  obtain ⟨ht, ht₁, hub⟩ := coldIsotropic_rate_upper hb he hd hd₁ hsmall
  have hh : 0 < h := div_pos ht ha
  have heq : α * h = t := mul_div_cancel₀ _ ha.ne'
  refine ⟨hh, fun n hn ↦ ?_⟩
  have hs : α * h ≤ 1 := heq.le.trans ht₁
  have hu := displaced_flat_upper_sharp c 0 ha hh hs n
  simp only [zero_sub, norm_neg, hc, one_mul, heq] at hu
  exact hu.trans (ENNReal.ofReal_le_ofReal
    (hub n ((div_le_iff₀ ht).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)))))

/-- Finite upper and lower bounds on the same least integer. The lower bound
allows every positive step, including steps outside the stability interval. -/
theorem coldIsotropic_joint {α ε δ : ℝ} (ha : 0 < α) (c : E) (hc : ‖c‖ = 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hd : 0 < δ) (hd₁ : δ ≤ 1)
    (hsmall : 8 * ε ≤ δ * (Real.sqrt (d : ℝ) / Real.sqrt α)) :
    let b := Real.sqrt (d : ℝ) / Real.sqrt α
    let T := coldIsotropicTime b ε
    let N := coldUlaOptimalCount (displacedFlatPotential α c) 0 ε
    (1 - δ) * (T - Real.log 2) * b ≤ 4 * ε * (N : ℝ) ∧
    4 * ε * (N : ℝ) ≤ (1 + δ) * (T + Real.log (8 / δ)) * b + 4 * ε := by
  intro b T N
  have hb : 0 < b := div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos _)))
    (Real.sqrt_pos.mpr ha)
  let U := displacedFlatPotential α c
  let L : ℝ≥0 := ⟨α, ha.le⟩
  obtain ⟨hconv, hU, hLip, hZ, _⟩ := displaced_flat_data_of_le (L := L) ha le_rfl c
  have hmin := coldUlaOptimalCount_isLeast d U L ha hconv hU hLip hZ 0 he
  constructor
  · obtain ⟨h, hh, hacc⟩ := hmin.1
    obtain ⟨hcap, hm, hv⟩ := coldIsotropic_lower ha c hc hh he N hacc
    exact coldIsotropic_rate_lower hb he hd₁ hsmall (mul_pos ha hh) hcap hm hv
  · let t := 4 * ε / ((1 + δ) * b)
    let y := (T + Real.log (8 / δ)) / t
    have ht : 0 < t := by unfold t; positivity
    have hT : 0 ≤ T := (Real.log_nonneg ((one_le_div he).mpr he₁)).trans (le_max_left _ _)
    have hlog : 0 ≤ Real.log (8 / δ) := Real.log_nonneg ((one_le_div hd).mpr (by linarith))
    have hy : 0 ≤ y := by unfold y; positivity
    obtain ⟨hh, hacc⟩ := coldIsotropic_sufficient ha c hc he hd hd₁ hsmall
    have hN : N ≤ ⌈y⌉₊ := hmin.2 (show ⌈y⌉₊ ∈ coldUlaCounts U 0 ε from ⟨_, hh, hacc⟩)
    have hu := (Nat.cast_le (α := ℝ) |>.mpr hN).trans (Nat.ceil_lt_add_one hy).le
    apply (mul_le_mul_of_nonneg_left hu (show 0 ≤ 4 * ε by positivity)).trans_eq
    unfold y t
    field_simp

private theorem coldIsotropic_relative_aux {b ε δ T v : ℝ}
    (hb : 0 < b) (he : 0 < ε) (hd : 0 < δ) (hd₁ : δ ≤ 1)
    (hsmall : 8 * ε ≤ δ * b) (hlarge : Real.log (8 / δ) + 1 ≤ δ * T)
    (hl : (1 - δ) * (T - Real.log 2) * b ≤ 4 * ε * v)
    (hu : 4 * ε * v ≤ (1 + δ) * (T + Real.log (8 / δ)) * b + 4 * ε) :
    |4 * ε * v / (b * T) - 1| ≤ 3 * δ := by
  have ht : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have ht' : Real.log 2 ≤ Real.log (8 / δ) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hd).mpr (by linarith))
  have ht₀ := ht.trans ht'
  have hT : 0 < T := pos_of_mul_pos_right (by linarith : 0 < δ * T) hd.le
  have hbt : 0 < b * T := mul_pos hb hT
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hbt, div_le_iff₀ hbt]
  constructor
  · refine le_trans ?_ hl
    rw [← mul_assoc, mul_right_comm _ b]
    apply mul_le_mul_of_nonneg_right _ hb.le
    linarith only [ht', hlarge, mul_nonneg hd.le ht, mul_nonneg hd.le hT.le]
  · have hround : 4 * ε ≤ b := by
      linarith only [hsmall, he, mul_le_mul_of_nonneg_right hd₁ hb.le]
    have hrem : (1 + δ) * Real.log (8 / δ) + 1 ≤ 2 * (δ * T) := by
      linarith only [hlarge, mul_le_mul_of_nonneg_right hd₁ ht₀]
    linarith only [hu, hround, mul_le_mul_of_nonneg_right hrem hb.le]

/-- Relative error uniform in d and α. It suffices that ε and ε/b are small,
with thresholds depending only on the desired relative precision. -/
theorem coldIsotropic_relative (η : ℝ) (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (m : ℕ) [NeZero m] (α : ℝ), 0 < α →
      ∀ c : EuclideanSpace ℝ (Fin m), ‖c‖ = 1 →
      let b := Real.sqrt (m : ℝ) / Real.sqrt α
      ε ≤ ε₀ * b →
      |4 * ε * (coldUlaOptimalCount (displacedFlatPotential α c) 0 ε : ℝ) /
        (b * coldIsotropicTime b ε) - 1| < η := by
  let δ := min 1 (η / 4)
  have hd : 0 < δ := by unfold δ; positivity
  have hd₁ : δ ≤ 1 := min_le_left _ _
  have hδ : 3 * δ < η := by linarith only [show δ ≤ η / 4 from min_le_right _ _, hη]
  let K := (Real.log (8 / δ) + 1) / δ
  let ε₀ := min (δ / 8) (Real.exp (-K))
  refine ⟨ε₀, by unfold ε₀; positivity, ?_⟩
  intro ε he he₀ m inst α ha c hc b heb
  have hb : 0 < b := div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos _)))
    (Real.sqrt_pos.mpr ha)
  have he' : ε₀ ≤ δ / 8 := min_le_left _ _
  have he₁ : ε ≤ 1 := by linarith only [he₀, he', hd₁]
  have hsmall : 8 * ε ≤ δ * b := by
    linarith only [heb, mul_le_mul_of_nonneg_right he' hb.le]
  have hl := Real.log_le_log he (he₀.trans (show ε₀ ≤ Real.exp (-K) from min_le_right _ _))
  rw [Real.log_exp] at hl
  have hK : K ≤ Real.log (1 / ε) := by rw [one_div, Real.log_inv]; linarith only [hl]
  have hlarge := (div_le_iff₀' hd).mp (hK.trans (le_max_left _ (Real.log (b / ε) / 2)))
  obtain ⟨hlow, hupp⟩ := coldIsotropic_joint ha c hc he he₁ hd hd₁ hsmall
  exact lt_of_le_of_lt (coldIsotropic_relative_aux hb he hd hd₁ hsmall hlarge hlow hupp) hδ

/-- The precise coefficient of log(1/ε)/ε for each fixed spherical target.
The prescribed origin is at distance one from the center. -/
theorem coldIsotropic_limit {α : ℝ} (ha : 0 < α) (c : E) (hc : ‖c‖ = 1) :
    Tendsto (fun ε : ℝ ↦ ε * (coldUlaOptimalCount (displacedFlatPotential α c) 0 ε : ℝ) /
      Real.log (1 / ε)) (𝓝[>] 0) (𝓝 ((Real.sqrt (d : ℝ) / Real.sqrt α) / 4)) := by
  let b := Real.sqrt (d : ℝ) / Real.sqrt α
  have hb : 0 < b := div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos _)))
    (Real.sqrt_pos.mpr ha)
  have hh : Tendsto (fun ε : ℝ ↦ 4 * ε *
      (coldUlaOptimalCount (displacedFlatPotential α c) 0 ε : ℝ) /
      (b * Real.log (1 / ε))) (𝓝[>] 0) (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨u, hu, hrel⟩ := coldIsotropic_relative η hη
    have hlim : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,
      hlim.eventually_le_const hu, hlim.eventually_le_const (mul_pos hu hb),
      hlim.eventually_le_const (inv_pos.mpr hb)] with ε he he₀ heb he'
    have hepos : 0 < ε := he
    have hl := Real.log_le_log hepos (show ε ≤ b⁻¹ from he')
    rw [Real.log_inv] at hl
    have hT : coldIsotropicTime b ε = Real.log (1 / ε) := by
      unfold coldIsotropicTime
      apply max_eq_left
      rw [Real.log_div hb.ne' hepos.ne', one_div, Real.log_inv]
      linarith only [hl]
    rw [Real.dist_eq]
    have hr := hrel ε hepos he₀ d α ha c hc heb
    change |4 * ε * _ / (b * coldIsotropicTime b ε) - 1| < η at hr
    rwa [hT] at hr
  have h := hh.const_mul (b / 4)
  rw [mul_one] at h
  apply h.congr'
  filter_upwards with ε
  rw [← mul_div_assoc, show b / 4 * (4 * ε * (coldUlaOptimalCount
    (displacedFlatPotential α c) 0 ε : ℝ)) = b * (ε * (coldUlaOptimalCount
      (displacedFlatPotential α c) 0 ε : ℝ)) by ring, mul_div_mul_left _ _ hb.ne']

end ULA.Convex
