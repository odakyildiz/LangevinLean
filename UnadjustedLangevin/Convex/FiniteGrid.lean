import UnadjustedLangevin.Convex.AsymptoticCountStep
import UnadjustedLangevin.Convex.ResponseBounds

set_option linter.style.header false

/-! # A finite family of cold-start tests at each accuracy

All times and the step grid are fixed independently of the target. The
tests concern the exact laws. Computing their Wasserstein distances is a
separate problem. Constants enter only in how small the accuracy must be.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ULA.Convex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Common last iterate for all the tests at accuracy ε. -/
def gridLast (ε : ℝ) : ℕ := ⌈Real.log (1 / ε) ^ 3 / ε⌉₊

/-- An integer grid in the range from ε/log(1/ε) to ε log(1/ε). -/
def gridSteps (ε : ℝ) : Finset ℕ :=
  Finset.Icc ⌈(ε / Real.log (1 / ε)) / ε ^ 4⌉₊ ⌊(ε * Real.log (1 / ε)) / ε ^ 4⌋₊

/-- The grid test checks only finitely many laws of the point-started chain. -/
def gridCounts (U : E → ℝ) (x : E) (ε : ℝ) : Set ℕ :=
  {N | N ≤ gridLast ε ∧ ∃ j ∈ gridSteps ε,
    coldWindowError U x (j * ε ^ 4) N (gridLast ε) ≤ ENNReal.ofReal (ε + ε ^ 2 / 2)}

/-- Least passing index. As for the true count, nonemptiness is proved separately. -/
def gridCount (U : E → ℝ) (x : E) (ε : ℝ) := sInf (gridCounts U x ε)

theorem gridCounts_finite (U : E → ℝ) (x : E) (ε : ℝ) : (gridCounts U x ε).Finite :=
  (Set.finite_Iic (gridLast ε)).subset fun _ hn ↦ hn.1

private lemma grid_log : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (𝓝[>] 0) atTop := by
  simp only [one_div]
  exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

private lemma grid_power (n : ℕ) :
    Tendsto (fun ε : ℝ ↦ Real.log (1 / ε) ^ n * ε) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Function.comp_def, one_mul, add_zero, one_div, div_inv_eq_mul] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero).comp tendsto_inv_nhdsGT_zero

private lemma grid_horizon {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hl : 1 ≤ Real.log (1 / ε)) :
    Real.log (1 / ε) ^ 3 ≤ (gridLast ε : ℝ) * ε ∧
    (gridLast ε : ℝ) * ε ≤ 2 * Real.log (1 / ε) ^ 3 := by
  have ht := one_le_pow₀ hl (n := 3)
  refine ⟨(div_le_iff₀ he).mp (Nat.le_ceil _), ?_⟩
  have hh := (Nat.ceil_lt_add_one
    (div_nonneg (zero_le_one.trans ht) he.le)).le
  unfold gridLast
  have hm := mul_le_mul_of_nonneg_right hh he.le
  rw [add_mul, div_mul_cancel₀ _ he.ne'] at hm
  linarith

private lemma grid_range {ε : ℝ} (he : 0 < ε) (hl : 1 ≤ Real.log (1 / ε)) (j : ℕ) :
    j ∈ gridSteps ε ↔
      ε / Real.log (1 / ε) ≤ (j : ℝ) * ε ^ 4 ∧ (j : ℝ) * ε ^ 4 ≤ ε * Real.log (1 / ε) := by
  have hp := zero_lt_one.trans_le hl
  rw [gridSteps, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by positivity),
    div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]

/-- Rounding a step proportional to ε upwards changes it by at most ε⁴. -/
theorem grid_round {c D : ℝ} (hc : 0 < c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ h : ℝ, c * ε ≤ h → h ≤ D * ε →
      ∃ j ∈ gridSteps ε, h ≤ (j : ℝ) * ε ^ 4 ∧ |h - (j : ℝ) * ε ^ 4| ≤ ε ^ 4 := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hid.eventually_le_const zero_lt_one,
    grid_log.eventually (eventually_ge_atTop 1), grid_log.eventually (eventually_ge_atTop (1/c)),
    grid_log.eventually (eventually_ge_atTop (D+1))] with ε hε he' hl hlc hld
  have he : 0 < ε := hε
  intro h hlo hhi
  have hh := (mul_pos hc he).trans_le hlo
  let j := ⌈h / ε ^ 4⌉₊
  have hj : h ≤ j * ε ^ 4 := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hu : (j : ℝ) * ε ^ 4 ≤ h + ε ^ 4 := by
    have ht := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ h / ε ^ 4)).le (by positivity : 0 ≤ ε ^ 4)
    rwa [add_mul, div_mul_cancel₀ _ (by positivity), one_mul] at ht
  refine ⟨j, (grid_range he hl _).mpr ⟨?_, ?_⟩, hj, ?_⟩
  · refine le_trans ?_ (hlo.trans hj)
    rw [div_le_iff₀ (zero_lt_one.trans_le hl)]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hlc) he.le]
  · have hpow : ε ^ 4 ≤ ε := pow_le_of_le_one he.le he' (by decide)
    linarith only [hu, hpow, hhi, mul_le_mul_of_nonneg_left hld he.le]
  · rw [abs_of_nonpos (sub_nonpos.mpr hj)]
    linarith

/-- The stability loss of rounding a near-optimal step is o(ε²), uniformly
over the entire grid horizon. -/
theorem grid_round_error {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ h g : ℝ, c * ε ≤ h → |h - g| ≤ ε ^ 4 →
      ∀ n ≤ gridLast ε, C * (n : ℝ) * (|h - g| / Real.sqrt h) ≤ ε ^ 2 / 2 := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hid.eventually_le_const zero_lt_one,
    grid_log.eventually (eventually_ge_atTop 1), (grid_power 6).eventually_le_const
      (show 0 < c / (16 * C ^ 2) by positivity)] with ε hε he' hl hsmall
  have he : 0 < ε := hε
  intro h g hlo hdiff n hn
  have hh := (mul_pos hc he).trans_le hlo
  have hm := (grid_horizon he he' hl).2
  have haux : 4 * C * Real.log (1 / ε) ^ 3 * ε ≤ Real.sqrt h := by
    apply Real.le_sqrt_of_sq_le
    have hr := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by positivity : 0 < 16 * C ^ 2)).mp hsmall) he.le
    linarith only [hr, hlo]
  rw [← mul_div_assoc, div_le_iff₀ (Real.sqrt_pos.mpr hh)]
  calc
    _ ≤ C * (gridLast ε : ℝ) * ε ^ 4 := by gcongr
    _ = C * ((gridLast ε : ℝ) * ε) * ε ^ 3 := by ring
    _ ≤ C * (2 * Real.log (1 / ε) ^ 3) * ε ^ 3 := by gcongr
    _ = ε ^ 2 / 2 * (4 * C * Real.log (1 / ε) ^ 3 * ε) := by ring
    _ ≤ _ := by gcongr

/-- Each step in the grid eventually lies below any fixed positive ceiling. -/
theorem grid_small {H : ℝ} (hH : 0 < H) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j ∈ gridSteps ε, 0 < (j : ℝ) * ε ^ 4 ∧ (j : ℝ) * ε ^ 4 ≤ H := by
  filter_upwards [self_mem_nhdsWithin, grid_log.eventually (eventually_ge_atTop 1),
    (grid_power 1).eventually_le_const hH] with ε hε hl hu
  have he : 0 < ε := hε
  have hp := zero_lt_one.trans_le hl
  intro j hj
  obtain ⟨h₁, h₂⟩ := (grid_range he hl j).mp hj
  rw [pow_one, mul_comm] at hu
  exact ⟨(div_pos he hp).trans_le h₁, h₂.trans hu⟩

/-- The common last iterate eventually exceeds every fixed multiple of
the accuracy scale, independently of the start and step. -/
theorem grid_long (B : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), B * (1 + Real.log (1 / ε)) / ε ≤ (gridLast ε : ℝ) := by
  filter_upwards [self_mem_nhdsWithin, grid_log.eventually (eventually_ge_atTop 1),
    grid_log.eventually (eventually_ge_atTop (2 * B))] with ε hε hl ht
  have he : 0 < ε := hε
  refine le_trans ?_ (Nat.le_ceil _)
  apply div_le_div_of_nonneg_right _ he.le
  have hh : Real.log (1 / ε) ^ 2 ≤ Real.log (1 / ε) ^ 3 :=
    pow_le_pow_right₀ hl (by decide)
  nlinarith only [hh, hl, mul_le_mul_of_nonneg_right ht
    (show 0 ≤ 1 + Real.log (1 / ε) by linarith only [hl]),
    mul_le_mul_of_nonneg_right hl (zero_le_one.trans hl)]

/-- The omitted infinite tail costs at most another half of ε². -/
theorem grid_remainder {A r : ℝ} (ha : 0 < A) (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j ∈ gridSteps ε,
      2 * A * Real.exp (-(r * (gridLast ε : ℝ) * (j * ε ^ 4))) ≤ ε ^ 2 / 2 := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hid.eventually_le_const zero_lt_one,
    grid_log.eventually (eventually_ge_atTop 1), grid_log.eventually (eventually_ge_atTop (3/r)),
    grid_log.eventually (eventually_ge_atTop (Real.log (4*A)))] with ε hε he' hl hr' ha'
  have he : 0 < ε := hε
  have hp := zero_lt_one.trans_le hl
  intro j hj
  have hl₀ : Real.log (1 / ε) ^ 2 ≤ (gridLast ε : ℝ) * (j * ε ^ 4) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((grid_range he hl j).mp hj).1
      (Nat.cast_nonneg _))
    rw [← mul_div_assoc, le_div_iff₀ hp, ← pow_succ]
    exact (grid_horizon he he' hl).1
  have hr₀ : Real.log (4*A) + 2 * Real.log (1 / ε) ≤
      r * (gridLast ε : ℝ) * (j * ε ^ 4) := by
    linarith only [mul_le_mul_of_nonneg_left hl₀ hr.le,
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp hr') hp.le, ha']
  have ht := Real.exp_le_exp.mpr (neg_le_neg hr₀)
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * A)).trans_eq ?_
  rw [Real.exp_neg, Real.exp_add, Real.exp_log (by positivity), two_mul (Real.log _),
    Real.exp_add, Real.exp_log (by positivity)]
  field_simp
  norm_num

/-- Every passing test gives a genuine guarantee at all later iterates.
No invariant law or target constant occurs in the tests. -/
theorem A1.ula_grid_sound [NeZero d] {U : E → ℝ} (hu : A1 U) (x : E) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ N : ℕ, ∀ j ∈ gridSteps ε,
      coldWindowError U x (j * ε ^ 4) N (gridLast ε) ≤ ENNReal.ofReal (ε + ε ^ 2 / 2) →
      coldUlaTailError U x (j * ε ^ 4) N ≤ ENNReal.ofReal (ε + ε ^ 2) := by
  obtain ⟨A, r, H, ha, hr, hH, hw⟩ := hu.ula_window_bounds x
  filter_upwards [self_mem_nhdsWithin, grid_small hH, grid_remainder ha hr] with ε hε hs he
  have hp : 0 < ε := hε
  intro N j hj hb
  obtain ⟨hh, h₀⟩ := hs j hj
  refine (hw _ hh h₀ N (gridLast ε)).2.trans ?_
  refine (add_le_add hb (ENNReal.ofReal_le_ofReal (he j hj))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end ULA.Convex
