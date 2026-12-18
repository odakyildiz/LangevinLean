import UnadjustedLangevin.StrictConvex.Smoothing

set_option linter.style.header false

/-! # A uniform midpoint gap at one distance controls all long secants

Apply the supporting plane at each endpoint to the midpoint. On a line,
each full interval of the specified length then increases the directional
derivative by a fixed amount. Convexity controls the remaining interval.
-/

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace ULA.StrictConvex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A quantitative strict Jensen inequality only at distance R. -/
def MidpointGap (U : E → ℝ) (μ R : ℝ) : Prop :=
  ∀ x y, ‖x - y‖ = R → μ * R ^ 2 / 4 ≤ (U x + U y) / 2 - U (midpoint ℝ x y)

variable {U : EuclideanSpace ℝ (Fin d) → ℝ} {μ R : ℝ}

/-- Two supporting planes recover the gradient increment at distance R. -/
theorem MidpointGap.secant (hgap : MidpointGap U μ R) (hconv : ConvexOn ℝ univ U)
    (hU : Differentiable ℝ U) (x y : E) (hxy : ‖x - y‖ = R) :
    μ * R ^ 2 ≤ ⟪gradient U x - gradient U y, x - y⟫ := by
  have hx := convex_first_order hconv hU x (midpoint ℝ x y)
  have hy := convex_first_order hconv hU y (midpoint ℝ x y)
  rw [← inner_gradient_left, midpoint_sub_left, invOf_eq_inv, real_inner_smul_right,
    ← neg_sub x y, inner_neg_right] at hx
  rw [← inner_gradient_left, midpoint_sub_right, invOf_eq_inv, real_inner_smul_right] at hy
  rw [inner_sub_left]
  linarith only [hx, hy, hgap x y hxy]

/-- A lower bound at one scale gives a lower bound at every larger scale.
The full intervals of length R cover at least half the segment. -/
theorem MidpointGap.longSecants (hgap : MidpointGap U μ R) (hconv : ConvexOn ℝ univ U)
    (hU : Differentiable ℝ U) (hμ : 0 < μ) (hR : 0 < R) : LongSecants U (μ / 2) R := by
  intro x y hxy
  let D := ‖x - y‖
  have hD : 0 < D := hR.trans_le hxy
  let u := D⁻¹ • (x - y)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hD.ne'
  have hdir : D • u = x - y := smul_inv_smul₀ hD.ne' _
  let z (t : ℝ) := y + t • u
  let g (t : ℝ) := ⟪gradient U (z t), u⟫
  have hz (s t : ℝ) : z t - z s = (t - s) • u := by rw [sub_smul]; unfold z; abel
  have hg (s t : ℝ) :
      ⟪gradient U (z t) - gradient U (z s), z t - z s⟫ = (t - s) * (g t - g s) := by
    rw [hz, real_inner_smul_right, inner_sub_left]
  have hmono : Monotone g := by
    intro s t hst
    rcases hst.eq_or_lt with heq | hlt
    · rw [heq]
    have hs := convex_first_order hconv hU (z s) (z t)
    have ht := convex_first_order hconv hU (z t) (z s)
    rw [← inner_gradient_left] at hs
    rw [← inner_gradient_left, ← neg_sub (z t) (z s), inner_neg_right] at ht
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hlt)
    rw [← hg, inner_sub_left]
    linarith only [hs, ht]
  have hinc (t : ℝ) : μ * R ≤ g (t + R) - g t := by
    have hlen : ‖z (t + R) - z t‖ = R := by
      rw [hz, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le, hu, mul_one]
    have hs := hgap.secant hconv hU _ _ hlen
    rw [hg, add_sub_cancel_left] at hs
    apply (mul_le_mul_iff_right₀ hR).mp
    linarith only [hs]
  have hsum (n : ℕ) : μ * (n * R) ≤ g (n * R) - g 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [ih, hinc (n * R)]
  let N := ⌊D / R⌋₊
  have hle : N * R ≤ D := (le_div_iff₀ hR).mp (Nat.floor_le (by positivity))
  have hhalf : D / 2 ≤ N * R := by
    have hN : 1 ≤ (N : ℝ) := by
      have hn : 1 ≤ N := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hR).mpr hxy)
      exact_mod_cast hn
    have hnext : D < ((N : ℝ) + 1) * R := (div_lt_iff₀ hR).mp (Nat.lt_floor_add_one _)
    linarith only [hnext, mul_le_mul_of_nonneg_right hN hR.le]
  have hdiff : μ * (D / 2) ≤ g D - g 0 :=
    (mul_le_mul_of_nonneg_left hhalf hμ.le).trans ((hsum N).trans
      (sub_le_sub (hmono hle) le_rfl))
  have hx : z D = x := by unfold z; rw [hdir, add_sub_cancel]
  have hy : z 0 = y := by simp [z]
  have hfinal := hg 0 D
  rw [hx, hy, sub_zero] at hfinal
  rw [hfinal]
  change μ / 2 * D ^ 2 ≤ D * (g D - g 0)
  linarith only [mul_le_mul_of_nonneg_left hdiff hD.le]

/-- Conversely, apply the long secant inequality to the middle half of
the segment and the supporting planes to the two outer quarters. -/
theorem LongSecants.midpointGap (hs : LongSecants U μ R) (hconv : ConvexOn ℝ univ U)
    (hU : Differentiable ℝ U) : MidpointGap U (μ / 4) (2 * R) := by
  intro x y hxy
  let v := (1 / 4 : ℝ) • (x - y)
  let a := x - v
  let b := y + v
  have hab : a - b = (1 / 2 : ℝ) • (x - y) := by unfold a b v; module
  have hlen : ‖a - b‖ = R := by
    rw [hab, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hxy]
    ring
  have hmid : midpoint ℝ x y = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    unfold a b
    module
  have hc := hconv.2 (mem_univ a) (mem_univ b) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [← hmid, smul_eq_mul, smul_eq_mul] at hc
  have hx := convex_first_order hconv hU a x
  have hy := convex_first_order hconv hU b y
  rw [← inner_gradient_left, show x - a = v by unfold a; abel] at hx
  rw [← inner_gradient_left, show y - b = -v by unfold b; abel, inner_neg_right] at hy
  have h := hs a b hlen.ge
  rw [hlen, show a - b = (2 : ℝ) • v by unfold a b v; module,
    real_inner_smul_right, inner_sub_left] at h
  linarith only [h, hx, hy, hc]

/-- A strong convexity modulus controls the midpoint gap at every distance. -/
theorem strongConvex_midpointGap {α : ℝ} (hs : StrongConvexOn univ α U) (R : ℝ) :
    MidpointGap U (α / 2) R := by
  intro x y hxy
  have h := hs.2 (mem_univ x) (mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hm : midpoint ℝ x y = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  rw [← hm, smul_eq_mul, smul_eq_mul, hxy] at h
  linarith only [h]

/-- Requiring the same quadratic gap coefficient at all positive distances
recovers strong convexity. Along each chord the continuous midpoint-convex
remainder attains its maximum deviation from the chord at an endpoint. -/
theorem strongConvex_iff_all_midpointGaps (hU : Continuous U) :
    StrongConvexOn univ (2 * μ) U ↔ ∀ R : ℝ, 0 < R → MidpointGap U μ R := by
  constructor
  · intro hs R _
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      strongConvex_midpointGap hs R
  intro hg
  rw [strongConvexOn_iff_convex, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  let F := fun z : E ↦ U z - μ * ‖z‖ ^ 2
  have hmid (x y : E) : F (midpoint ℝ x y) ≤ (F x + F y) / 2 := by
    by_cases he : x = y
    · rw [he, midpoint_self]
      linarith
    have h := hg ‖x - y‖ (norm_pos_iff.mpr (sub_ne_zero.mpr he)) x y rfl
    unfold F
    rw [midpoint_eq_smul_add, invOf_eq_inv, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow, norm_add_sq_real]
    rw [midpoint_eq_smul_add, invOf_eq_inv, norm_sub_sq_real] at h
    linarith only [h]
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let z (s : ℝ) := s • x + (1 - s) • y
  let D (s : ℝ) := F (z s) - (s * F x + (1 - s) * F y)
  have hd (u v : ℝ) : D ((u + v) / 2) ≤ (D u + D v) / 2 := by
    have hz : z ((u + v) / 2) = midpoint ℝ (z u) (z v) := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]
      unfold z
      module
    unfold D
    rw [hz]
    linarith only [hmid (z u) (z v)]
  have hc : Continuous D := by unfold D z F; fun_prop
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hc.continuousOn
  have hbound : D s ≤ 0 := by
    rcases le_total (2 * s) 1 with h | h
    · have h₀ : D 0 = 0 := by simp [D, z]
      have h₂ : D (2 * s) ≤ D s := hmax (show 2 * s ∈ Icc (0 : ℝ) 1 from
        ⟨by linarith only [hs.1], h⟩)
      have hm := hd 0 (2 * s)
      rw [show (0 + 2 * s) / 2 = s by ring] at hm
      linarith only [hm, h₀, h₂]
    · have h₁ : D 1 = 0 := by simp [D, z]
      have h₂ : D (2 * s - 1) ≤ D s := hmax (show 2 * s - 1 ∈ Icc (0 : ℝ) 1 from
        ⟨by linarith only [h], by linarith only [hs.2]⟩)
      have hm := hd (2 * s - 1) 1
      rw [show (2 * s - 1 + 1) / 2 = s by ring] at hm
      linarith only [hm, h₁, h₂]
  have ha' : D a ≤ D s := hmax (show a ∈ Icc (0 : ℝ) 1 from ⟨ha, by linarith⟩)
  rw [show b = 1 - a by linarith, smul_eq_mul, smul_eq_mul]
  exact sub_nonpos.mp (ha'.trans hbound)

end ULA.StrictConvex
