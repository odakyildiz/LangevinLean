import UnadjustedLangevin.StrictConvex.Bounds
import UnadjustedLangevin.StrictConvex.Gap
import UnadjustedLangevin.StrictConvex.Lower

set_option linter.style.header false

/-! # Starting distance in the dimension bound

Translating a standard Gaussian preserves the midpoint gap. Both mean and
variance relaxation constrain the time needed from an arbitrary fixed point.
-/

noncomputable section

open MeasureTheory ULA.Convex
open scoped ENNReal

namespace ULA.StrictConvex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- All translates have the same quantitative strict convexity parameters. -/
theorem translated_regular (c : E) :
    Regular (displacedFlatPotential 1 c) c 1 (1 / 2) 4 ∧
    MidpointGap (displacedFlatPotential 1 c) (1 / 8) 8 := by
  obtain ⟨hc, hd, hl, hz, hmin, hg⟩ := displaced_flat_data (α := 1) ⟨zero_lt_one, le_rfl⟩ c
  have hf : LongSecants (displacedFlatPotential 1 c) (1 / 2) 4 := by
    intro x y _
    rw [hg, hg, one_smul, one_smul, sub_sub_sub_cancel_right, real_inner_self_eq_norm_sq]
    linarith only [sq_nonneg ‖x - y‖]
  refine ⟨⟨displaced_strict zero_lt_one c, hd, hl, hz, hmin, by norm_num, by norm_num,
    by norm_num, hf⟩, ?_⟩
  convert hf.midpointGap hc hd using 1 <;> norm_num

/-- Simultaneous control of the stationary variance, the variance deficit at
the first accurate iterate, and the remaining mean displacement. -/
theorem translated_constraints [NeZero d] (c x : E) {ε : ℝ} (he : 0 < ε)
    (hsmall : ε ≤ Real.sqrt d / 16) :
    let N := coldUlaOptimalCount (displacedFlatPotential 1 c) x ε
    ∃ h : ℝ, 0 < h ∧ Real.sqrt d * h ≤ 4 * ε ∧ -(2 * h) ≤ Real.log (1 - h) ∧
      let q := (1 - h) ^ N
      0 < q ∧ q ≤ 1 ∧ ‖x - c‖ * q ≤ ε ∧ Real.sqrt d * q ^ 2 ≤ 4 * ε := by
  let U := displacedFlatPotential 1 c
  let N := coldUlaOptimalCount U x ε
  let b := Real.sqrt (d : ℝ)
  let a := ‖x - c‖
  change ε ≤ b / 16 at hsmall
  have hb : 0 < b := by linarith
  have ha : 0 ≤ a := norm_nonneg _
  have p := (translated_regular c).1
  obtain ⟨h, hh, hacc⟩ := (coldUlaOptimalCount_isLeast d U 1 p.pos p.strict.convexOn
    p.diff p.smooth p.finite x he).1
  have htail : coldUlaTailError (displacedFlatPotential 1 c) x h N ≤ ENNReal.ofReal ε :=
    iSup₂_le hacc
  have hs : 1 * h < 2 := by
    by_contra! hge
    rw [displaced_flat_tail_unstable c x zero_lt_one hh hge N] at htail
    exact ENNReal.ofReal_lt_top.not_ge htail
  rw [displaced_flat_tail_exact c x zero_lt_one hh hs N, max_le_iff,
    ENNReal.ofReal_le_ofReal_iff he.le, ENNReal.ofReal_le_ofReal_iff he.le, Real.sqrt_le_iff,
    Real.sqrt_one, div_one, one_mul] at htail
  let q := (1 - h) ^ N
  let s := Real.sqrt (1 - h / 2)
  let r := Real.sqrt (1 - q ^ 2)
  have hs₀ : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs₂ : s ^ 2 = 1 - h / 2 := Real.sq_sqrt (by linarith)
  have hfirst : q ^ 2 * a ^ 2 + b ^ 2 * (r * s⁻¹ - 1) ^ 2 ≤ ε ^ 2 := htail.1.2
  have hlast : b * (s⁻¹ - 1) ≤ ε := htail.2
  have hcap : b * h ≤ 4 * ε := by
    have hrec : 2 ≤ s + s⁻¹ := by
      apply (mul_le_mul_iff_left₀ hs₀).mp
      rw [add_mul, inv_mul_cancel₀ hs₀.ne']
      nlinarith only [sq_nonneg (s - 1)]
    have hlin : h ≤ 4 * (s⁻¹ - 1) := by linarith only [hs₂, hrec, sq_nonneg (s - 1)]
    linarith only [mul_le_mul_of_nonneg_left hlin hb.le, hlast]
  have hhalf : h ≤ 1 / 2 := (mul_le_mul_iff_right₀ hb).mp (by linarith only [hsmall, hcap, he])
  have ht : 0 < 1 - h := by linarith
  have hq₀ : 0 < q := pow_pos ht _
  have hq₁ : q ≤ 1 := pow_le_one₀ ht.le (by linarith)
  have hm : a * q ≤ ε := by
    apply (sq_le_sq₀ (by positivity) he.le).mp
    rw [mul_pow, mul_comm]
    exact (le_add_of_nonneg_right (by positivity)).trans hfirst
  have hv : b * q ^ 2 ≤ 4 * ε := by
    have hr₂ : r ^ 2 = 1 - q ^ 2 :=
      Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hq₀.le hq₁))
    have hr₁ : r ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
    have hgap : -(b * (r * s⁻¹ - 1)) ≤ ε := by
      apply le_trans (neg_le_abs _)
      apply (sq_le_sq₀ (abs_nonneg _) he.le).mp
      rw [sq_abs, mul_pow]
      exact (le_add_of_nonneg_left (by positivity)).trans hfirst
    have hdiff : b * (1 - r) ≤ 2 * ε := by
      linarith only [hgap, mul_le_mul_of_nonneg_left hlast (show 0 ≤ r from Real.sqrt_nonneg _),
        mul_le_mul_of_nonneg_right hr₁ he.le]
    have hdef : q ^ 2 ≤ 2 * (1 - r) := by linarith only [hr₂, sq_nonneg (1 - r)]
    linarith only [hdiff, mul_le_mul_of_nonneg_left hdef hb.le]
  have hl : -(2 * h) ≤ Real.log (1 - h) := by
    have hi : (1 - h)⁻¹ ≤ 1 + 2 * h := by
      rw [← one_div, div_le_iff₀ ht]
      nlinarith only [mul_nonneg hh.le (sub_nonneg.mpr hhalf)]
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [Real.log_inv] at h
    linarith only [hi, h]
  exact ⟨h, hh, hcap, hl, hq₀, hq₁, hm, hv⟩

/-- Any prescribed point is allowed. The bound holds uniformly over all centers
and all positive fixed steps, including those chosen using the starting distance. -/
theorem translated_lower [NeZero d] (c x : E) {ε : ℝ} (he : 0 < ε)
    (hsmall : ε ≤ Real.sqrt d / 32) :
    Real.sqrt d / (32 * ε) * Real.log ((Real.sqrt d + ‖x - c‖) / ε) ≤
      (coldUlaOptimalCount (displacedFlatPotential 1 c) x ε : ℝ) := by
  let U := displacedFlatPotential 1 c
  let N := coldUlaOptimalCount U x ε
  let b := Real.sqrt (d : ℝ)
  let a := ‖x - c‖
  change ε ≤ b / 32 at hsmall
  have hb : 0 < b := by linarith
  have ha : 0 ≤ a := norm_nonneg _
  obtain ⟨h, hh, hcap, hl, hq₀, hq₁, hm, hv⟩ :=
    translated_constraints c x he (by change ε ≤ b / 16; linarith)
  let q := (1 - h) ^ N
  change 0 < q at hq₀
  change q ≤ 1 at hq₁
  change a * q ≤ ε at hm
  change b * q ^ 2 ≤ 4 * ε at hv
  change b * h ≤ 4 * ε at hcap
  let ratio := (b + a) / ε
  have hbig : 5 ^ 2 ≤ ratio := (le_div_iff₀ he).mpr (by linarith only [ha, hsmall, he])
  have h₀ : 0 < ratio := by linarith
  have hboth : ratio * q ^ 2 ≤ 5 := by
    unfold ratio
    rw [div_mul_eq_mul_div, div_le_iff₀ he]
    linarith only [hv, hm, mul_le_mul_of_nonneg_left hq₁ (mul_nonneg ha hq₀.le)]
  have hlog := Real.log_le_log (mul_pos h₀ (sq_pos_of_pos hq₀)) hboth
  have hlog₅ := Real.log_le_log (by norm_num : (0 : ℝ) < 5 ^ 2) hbig
  rw [Real.log_mul h₀.ne' (by positivity), Real.log_pow] at hlog
  unfold q at hlog
  rw [Real.log_pow] at hlog hlog₅
  push_cast at hlog hlog₅
  have htime : Real.log ratio ≤ 8 * h * N := by
    linarith only [hlog, hlog₅, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) N)]
  change b / (32 * ε) * Real.log ratio ≤ (N : ℝ)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left htime hb.le,
    mul_le_mul_of_nonneg_right hcap (Nat.cast_nonneg (α := ℝ) N)]

/-- The remaining Gaussian coordinates control the iteration count at a
larger radius b whenever b is at most twice the Gaussian radius. -/
theorem translated_block_lower [NeZero d] (c x : E) {ε b : ℝ} (he : 0 < ε)
    (hsmall : ε ≤ b / 32) (hsize : b ≤ 2 * Real.sqrt d) :
    b / (96 * ε) * Real.log ((b + ‖x - c‖) / ε) ≤
      (coldUlaOptimalCount (displacedFlatPotential 1 c) x ε : ℝ) := by
  let N := coldUlaOptimalCount (displacedFlatPotential 1 c) x ε
  have hb : 0 < b := by linarith
  let a := ‖x - c‖
  have ha : 0 ≤ a := norm_nonneg _
  obtain ⟨h, hh, hcap, hl, hq₀, hq₁, hm, hv⟩ := translated_constraints c x he (by linarith)
  let q := (1 - h) ^ N
  change 0 < q at hq₀
  change q ≤ 1 at hq₁
  change a * q ≤ ε at hm
  change Real.sqrt d * q ^ 2 ≤ 4 * ε at hv
  have hcap' : b * h ≤ 8 * ε := by
    linarith only [hcap, mul_le_mul_of_nonneg_right hsize hh.le]
  have hv' : b * q ^ 2 ≤ 8 * ε := by
    linarith only [hv, mul_le_mul_of_nonneg_right hsize (sq_nonneg q)]
  let ratio := (b + a) / ε
  have hbig : 32 ≤ ratio := (le_div_iff₀ he).mpr (by linarith only [ha, hsmall])
  have h₀ : 0 < ratio := by linarith
  have hboth : ratio * q ^ 2 ≤ 9 := by
    unfold ratio
    rw [div_mul_eq_mul_div, div_le_iff₀ he]
    linarith only [hv', hm, mul_le_mul_of_nonneg_left hq₁ (mul_nonneg ha hq₀.le)]
  have hlog := Real.log_le_log (mul_pos h₀ (sq_pos_of_pos hq₀)) hboth
  have hlog₉ := Real.log_le_log (by norm_num : (0 : ℝ) < 9 ^ 3)
    (show 9 ^ 3 ≤ ratio ^ 2 from (by norm_num : (9 : ℝ) ^ 3 ≤ 32 ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) hbig 2))
  rw [Real.log_mul h₀.ne' (by positivity), Real.log_pow] at hlog
  unfold q at hlog
  rw [Real.log_pow] at hlog
  rw [Real.log_pow, Real.log_pow] at hlog₉
  push_cast at hlog hlog₉
  have htime : Real.log ratio ≤ 12 * h * N := by
    linarith only [hlog, hlog₉, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) N)]
  change b / (96 * ε) * Real.log ratio ≤ (N : ℝ)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left htime hb.le,
    mul_le_mul_of_nonneg_right hcap' (Nat.cast_nonneg (α := ℝ) N)]

/-- With the initial point fixed, translating the mode defeats every finite
budget, even among Gaussian targets with identity covariance. -/
theorem unbounded_from_point [NeZero d] (x₀ : E) {ε : ℝ} (he : 0 < ε)
    (hsmall : ε ≤ Real.sqrt d / 32) (M : ℝ) :
    ∃ c : E, M < (coldUlaOptimalCount (displacedFlatPotential 1 c) x₀ ε : ℝ) := by
  let A := Real.sqrt d / (32 * ε)
  have hb : 0 < Real.sqrt d := by linarith
  have hA : 0 < A := div_pos hb (by positivity)
  let r := Real.exp (M / A) * ε
  let c := x₀ - EuclideanSpace.single 0 r
  have hc : ‖x₀ - c‖ = r := by
    unfold c
    rw [sub_sub_cancel, PiLp.norm_single, Real.norm_of_nonneg (by unfold r; positivity)]
  refine ⟨c, lt_of_lt_of_le ?_ (translated_lower c x₀ he hsmall)⟩
  rw [hc]
  change M < A * Real.log ((Real.sqrt d + r) / ε)
  rw [← div_lt_iff₀' hA, Real.lt_log_iff_exp_lt (by unfold r; positivity), lt_div_iff₀ he]
  exact lt_add_of_pos_left r hb

end ULA.StrictConvex
