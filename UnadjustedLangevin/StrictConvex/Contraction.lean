import UnadjustedLangevin.StrictConvex.Smoothing
import UnadjustedLangevin.Convex.RootData

set_option linter.style.header false

/-! # Dimension-independent contraction of the synchronous ULA chain -/

noncomputable section
open MeasureTheory Set ULA.Convex
open scoped NNReal ENNReal RealInnerProductSpace

namespace ULA.StrictConvex

/-- Duration allowing for the two parts of the block and one rounding error. -/
def duration (m R : ℝ) := 1 + 64 * R ^ 2 + 15 / m

/-- Fraction lost by a synchronous pair over one long block. -/
def loss (L : ℝ≥0) (m R : ℝ) := rootLoss (4 * L) (duration m R)

/-- Squared-distance factor per short block, including integer rounding. -/
def retention (L : ℝ≥0) (m R : ℝ) := rootRetention (duration m R) (loss L m R)

variable {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0} {m R h : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem retention_bounds (L : ℝ≥0) (hm : 0 < m) (R : ℝ) :
    0 < retention L m R ∧ retention L m R < 1 := by
  have ht : 0 < duration m R := by unfold duration; positivity
  obtain ⟨hd, hd'⟩ := rootLoss_bounds (4 * L) ht
  exact rootRetention_bounds ht hd hd'

/-- Long secants imply a linear minorant with unit slope. This is used only
to obtain existence and integrability of the ULA invariant law. -/
theorem LongSecants.tail (hs : LongSecants U m R) (hm : 0 < m) (hR : 0 ≤ R)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (c : E) (hc : IsMinOn U univ c) (x : E) :
    1 * ‖x - c‖ - (2 * R + 4 / m) ≤ U x - U c := by
  have hmin : U c ≤ U x := hc (mem_univ x)
  by_cases h : ‖x - c‖ ≤ 2 * R + 4 / m
  · linarith
  let z := c + (1 / 2 : ℝ) • (x - c)
  have he : z - c = (1 / 2 : ℝ) • (x - c) := by unfold z; abel
  have hz : x - z = z - c := by unfold z; module
  have hnorm : ‖z - c‖ = ‖x - c‖ / 2 := by
    rw [he, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2)]
    ring
  have hcrit : gradient U c = 0 := by
    rw [gradient, (hc.isLocalMin Filter.univ_mem).fderiv_eq_zero, map_zero]
  have hfar := hs z c (by linarith only [h, hnorm, show 0 < 4 / m by positivity])
  rw [hcrit, sub_zero, hnorm] at hfar
  have h₁ := ULA.convex_first_order hconv hU z x
  rw [← inner_gradient_left, hz] at h₁
  have h₂ : U c ≤ U z := hc (mem_univ z)
  have h₃ : 0 ≤ m * (‖x - c‖ - 2 / m) ^ 2 := by positivity
  have h₄ : ‖x - c‖ ≤ m * (‖x - c‖ / 2) ^ 2 + 1 / m := by
    field_simp at h₃ ⊢
    nlinarith only [h₃]
  rw [show 4 / m = 4 * (1 / m) by ring]
  linarith only [h₁, h₂, h₄, hfar, hR, show 0 < 1 / m by positivity]

/-- The elapsed time, the loss and the admissible step are independent of d. -/
theorem LongSecants.block (hs : LongSecants U m R) (hm : 0 < m) (hR : 0 ≤ R)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hstep : h * (L : ℝ) ≤ 1) (N : ℕ)
    (ht : duration m R ≤ (N : ℝ) * h) (ht' : (N : ℝ) * h ≤ duration m R + 2)
    (x y : E) :
    (∫ w, ‖synchronousPosition U h x w N - synchronousPosition U h y w N‖ ^ 2
      ∂synchronousGaussian) ≤ (1 - loss L m R) * ‖x - y‖ ^ 2 := by
  let k := ⌊64 * R ^ 2 / h⌋₊ + 1
  have hk : 0 < k := Nat.succ_pos _
  have hk₁ : 64 * R ^ 2 ≤ (k : ℝ) * h := (div_le_iff₀ hh).mp
    (by unfold k; push_cast; exact (Nat.lt_floor_add_one _).le)
  have hk₂ : (k : ℝ) * h ≤ 64 * R ^ 2 + 1 := by
    unfold k
    push_cast
    rw [add_mul, one_mul]
    exact add_le_add ((le_div_iff₀ hh).mp (Nat.floor_le (by positivity))) hh₁
  have htime : 0 < duration m R := by unfold duration; positivity
  obtain ⟨hd, _⟩ := rootLoss_bounds (4 * L) htime
  apply ula_pair_compact_loss U L hconv hU hLip hh hstep N x y _ hd
  · unfold rootLoss
    push_cast
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ht' L.coe_nonneg,
      mul_nonneg (by linarith : 0 ≤ duration m R + 2) L.coe_nonneg]
  have hkN : k ≤ N := by
    suffices (k : ℝ) ≤ (N : ℝ) by exact_mod_cast this
    apply (mul_le_mul_iff_left₀ hh).mp
    unfold duration at ht
    linarith only [hk₂, ht, show 0 < 15 / m by positivity]
  have hn : 15 / m ≤ ((N - k : ℕ) : ℝ) * h := by
    rw [Nat.cast_sub hkN]
    unfold duration at ht
    linarith only [ht, hk₂]
  simpa only [Nat.sub_add_cancel hkN] using
    hs.projection hm hR hconv hU hLip hh hstep (N - k) k hn hk hk₁ x y

/-- The constant weight 1 makes the local region in the Project 13 iteration
lemma the entire space. Enlarging this weight later preserves the bound. -/
theorem LongSecants.iterate (hs : LongSecants U m R) (hm : 0 < m) (hR : 0 ≤ R)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hstep : h * (L : ℝ) ≤ 1 / 4) (V : E → ℝ) (hv : ∀ z, 1 ≤ V z)
    (j : ℕ) (x y : E) :
    let β := 4 * loss L m R / 5
    (∫⁻ w, ENNReal.ofReal (‖synchronousPosition U h x w (convexUlaBlockLength h * j) -
      synchronousPosition U h y w (convexUlaBlockLength h * j)‖ ^ 2) ∂synchronousGaussian) ≤
    ENNReal.ofReal (retention L m R ^ j * (‖x - y‖ ^ 2 *
      (((1 + β * V x) + (1 + β * V y)) / 2))) := by
  intro β
  have ht : 0 < duration m R := by unfold duration; positivity
  have hl : LipschitzWith (4 * L) (gradient U) := hLip.weaken (by
    exact le_mul_of_one_le_left (by positivity) (by norm_num))
  have h₄ : h * ((4 * L : ℝ≥0) : ℝ) ≤ 1 := by push_cast; linarith
  have hb := ula_root_secant U (4 * L) hconv hU hl hh hh₁ h₄ (duration m R) ht
    (fun _ ↦ 1) continuous_const (fun _ ↦ le_rfl)
  have hb' := hb (fun n h₁ h₂ ↦ ⟨fun z ↦ by
    have := ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac z) n
    exact ⟨integrable_const _, by simp; norm_num⟩,
    fun u v _ ↦ hs.block hm hR hconv hU hLip hh hh₁ (by linarith) n h₁ h₂ u v⟩) j x y
  have hβ : 0 ≤ β := div_nonneg (mul_nonneg (by norm_num)
    (rootLoss_bounds (4 * L) ht).1.le) (by norm_num)
  have hq := (retention_bounds L hm R).1
  refine hb'.trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hv x) hβ)) (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hv y) hβ))) (by norm_num))
      (sq_nonneg _)) (pow_nonneg hq.le _)

end ULA.StrictConvex
