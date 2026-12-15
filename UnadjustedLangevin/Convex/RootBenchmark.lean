import UnadjustedLangevin.Convex.RootNumerical
import UnadjustedLangevin.Convex.ColdUpper
import UnadjustedLangevin.Convex.ColdUnbounded

set_option linter.style.header false

/-! # Applying the general A1 bound at tolerance 0.01

The potential enters through A1, a linear lower bound with slope 4 and
intercept 8, and the starting displacement. No formula for the iterates
of the Gaussian chain is used.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

local notation "E" => EuclideanSpace ℝ (Fin 1)

/-- The A1 data with Lipschitz bound one. -/
theorem unit_flat_inputs (c : E) :
    let U := displacedFlatPotential 1 c
    ConvexOn ℝ univ U ∧ Differentiable ℝ U ∧ LipschitzWith 1 (gradient U) ∧
      gibbsPartition U ≠ ⊤ ∧ IsMinOn U univ c := by
  obtain ⟨hc, hd, hl, hz, hm, _⟩ := displaced_flat_data (α := 1) ⟨zero_lt_one, le_rfl⟩ c
  exact ⟨hc, hd, hl, hz, hm⟩

private lemma unit_flat_control (c x : E) :
    let p := rootData 1 1 4 8
    RootControl (displacedFlatPotential 1 c) x (rootMixStart p.a c x) p.bias
      (rootMixRate p.a p.H) p.H := by
  obtain ⟨hc, hd, hl, hz, hm⟩ := unit_flat_inputs c
  refine convex_ula_tail_control _ 1 (by norm_num) hc hd hl hz c hm 4 8
    (by norm_num) (by norm_num) ?_ x
  intro y
  unfold displacedFlatPotential
  rw [sub_self, norm_zero]
  linarith only [sq_nonneg (‖y - c‖ - 4)]

private lemma unit_flat_log :
    5.6051701852 ≤ 1 + Real.log (1 / 0.01) ∧ 1 + Real.log (1 / 0.01) ≤ 5.6051701868 := by
  rw [show (1 : ℝ) / 0.01 = 10 ^ 2 by norm_num, Real.log_pow, Real.log_ten_eq]
  push_cast
  constructor
  · linarith only [Real.log_two_gt_d9, Real.log_five_gt_d9]
  · linarith only [Real.log_two_lt_d9, Real.log_five_lt_d9]

private lemma unit_flat_scalar {A B r H e θ l k C : ℝ} (hA : 0 < A)
    (ha : A ≤ 38.6651) (hb : B ≤ 4496177) (hr : 1 / 1573.232 ≤ r) (hh : 1 / 4 ≤ H)
    (he : 0 < e) (ht : 0 < θ) (ht' : θ < 1) (h₁ : e / (1 / 4) ≤ 4496177 / θ)
    (hl : 0 < l) (hl' : l ≤ 1 + Real.log (1 / e)) (hk : 1 ≤ k / l)
    (hlog : Real.log (38.6651 / ((1 - θ) * e)) ≤ k)
    (hc : e / l + (4496177 / θ * (k / l)) / (1 / 1573.232) ≤ C) :
    coldUpper A B r H e θ ≤ C := by
  let D := max (e / H) (B / θ)
  let K := max 1 (Real.log (A / ((1 - θ) * e)) / (1 + Real.log (1 / e)))
  have hD : D ≤ 4496177 / θ := max_le
    ((div_le_div_of_nonneg_left he.le (by norm_num) hh).trans h₁)
    (div_le_div_of_nonneg_right hb ht.le)
  have hk₀ : 0 ≤ k := (mul_nonneg zero_le_one hl.le).trans ((le_div_iff₀ hl).mp hk)
  have hK : K ≤ k / l := by
    have hθ := mul_pos (sub_pos.mpr ht') he
    exact max_le hk (div_le_div₀ hk₀
      ((Real.log_le_log (div_pos hA hθ)
        (div_le_div_of_nonneg_right ha hθ.le)).trans hlog) hl hl')
  have hprod := mul_le_mul hD hK (zero_le_one.trans (le_max_left _ _)) (by positivity)
  change e / (1 + Real.log (1 / e)) + D * K / r ≤ _
  exact (add_le_add (div_le_div_of_nonneg_left he.le hl hl')
    (div_le_div₀ (by positivity) hprod (by norm_num) hr)).trans hc

private lemma unit_full_log :
    Real.log (38.6651 / ((1 - 0.877116) * 0.25)) ≤ 7.13774621 := by
  have hr : Real.log 1250 = Real.log 2 + 4 * Real.log 5 := by
    rw [show (1250 : ℝ) = 2 * 5 ^ 4 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  let y : ℝ := 38.6651 / ((1 - 0.877116) * 0.25)
  have hy : 0 < y := by unfold y; norm_num
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 - y / 1250) (by unfold y; norm_num) 5
  rw [sub_sub_cancel, Real.log_div hy.ne' (by norm_num), hr] at h
  have hu := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ, y] at hu ⊢
  linarith only [hu, Real.log_two_lt_d9, Real.log_five_lt_d9]

/-- The drift coefficient on the entire interval up to the A1 threshold 1/4. -/
theorem unit_flat_full_coefficient (c x : E) (hx : ‖x - c‖ = 1) :
    let p := rootData 1 1 4 8
    coldUpper (rootMixStart p.a c x) p.bias (rootMixRate p.a p.H) p.H 0.25 0.877116 ≤
      24122161745 := by
  obtain ⟨ha, hb, hr, hh⟩ := root_numerical c x hx
  obtain ⟨hA, _⟩ := unit_flat_control c x
  have hl : 2.38629436 ≤ 1 + Real.log (1 / 0.25) := by
    rw [show (1 : ℝ) / 0.25 = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith only [Real.log_two_gt_d9]
  exact unit_flat_scalar hA ha hb hr hh (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hl (by norm_num) unit_full_log (by norm_num)

/-- The constant for the interval from zero to 0.01, with the bias share
chosen at the upper endpoint. -/
theorem unit_flat_coefficient (c x : E) (hx : ‖x - c‖ = 1) :
    let p := rootData 1 1 4 8
    coldUpper (rootMixStart p.a c x) p.bias (rootMixRate p.a p.H) p.H 0.01 0.914687 ≤
      14792169334 := by
  obtain ⟨ha, hb, hr, hh⟩ := root_numerical c x hx
  obtain ⟨hA, _⟩ := unit_flat_control c x
  exact unit_flat_scalar hA ha hb hr hh (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) unit_flat_log.1 (by norm_num) root_numerical_log.1 (by norm_num)

private lemma unit_flat_apply {c x : E} {e θ C : ℝ}
    (he : 0 < e) (he' : e ≤ 1) (ht : 0 < θ) (ht' : θ < 1)
    (hC : let p := rootData 1 1 4 8
          coldUpper (rootMixStart p.a c x) p.bias (rootMixRate p.a p.H) p.H e θ ≤ C) :
    ∀ ε : ℝ, 0 < ε → ε ≤ e →
      (coldUlaOptimalCount (displacedFlatPotential 1 c) x ε : ℝ) ≤
        C * (1 + Real.log (1 / ε)) / ε := by
  intro ε hε he₀
  obtain ⟨N, hN, hn⟩ := ((unit_flat_control c x).uniform he he' ht ht').2 ε hε he₀
  have hlo : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr (he₀.trans he'))
  have hmin : coldUlaOptimalCount (displacedFlatPotential 1 c) x ε ≤ N := Nat.sInf_le hN
  refine (Nat.cast_le.mpr hmin).trans (hn.trans ?_)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) hε.le

/-- The upper coefficient computed at the A1 threshold. -/
theorem unit_flat_full_upper (c x : E) (hx : ‖x - c‖ = 1) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 0.25 →
      (coldUlaOptimalCount (displacedFlatPotential 1 c) x ε : ℝ) ≤
        24122161745 * (1 + Real.log (1 / ε)) / ε :=
  unit_flat_apply (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (unit_flat_full_coefficient c x hx)

/-- This estimate is uniform over all tolerances in the stated interval. -/
theorem unit_flat_upper (c x : E) (hx : ‖x - c‖ = 1) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 0.01 →
      (coldUlaOptimalCount (displacedFlatPotential 1 c) x ε : ℝ) ≤
        14792169334 * (1 + Real.log (1 / ε)) / ε :=
  unit_flat_apply (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (unit_flat_coefficient c x hx)

/-- Evaluate both directed upper estimates by rounding down a real bound on the count. -/
private lemma unit_count_round {N M : ℕ} {C : ℝ}
    (h : (N : ℝ) ≤ C * (1 + Real.log (1 / 0.01)) / 0.01) (hc : 0 ≤ C)
    (hM : C * 5.6051701868 / 0.01 < (M : ℝ) + 1) : N ≤ M := by
  have ht : (N : ℝ) < (M : ℝ) + 1 :=
    lt_of_le_of_lt (h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      unit_flat_log.2 hc) (by norm_num : (0:ℝ) ≤ 0.01))) hM
  have hn : N < M + 1 := by exact_mod_cast ht
  omega

/-- Full-window drift estimate evaluated at ε = 0.01. -/
theorem unit_flat_full_count (c x : E) (hx : ‖x - c‖ = 1) :
    coldUlaOptimalCount (displacedFlatPotential 1 c) x 0.01 ≤ 13520882185424 :=
  unit_count_round (unit_flat_full_upper c x hx 0.01 (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)

/-- Numerical evaluation of the general A1 theorem from a unit displacement. -/
theorem unit_flat_count (c x : E) (hx : ‖x - c‖ = 1) :
    coldUlaOptimalCount (displacedFlatPotential 1 c) x 0.01 ≤ 8291262654903 :=
  unit_count_round (unit_flat_upper c x hx 0.01 (by norm_num) le_rfl)
    (by norm_num) (by norm_num)

end ULA.Convex
