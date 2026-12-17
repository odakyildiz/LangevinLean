import UnadjustedLangevin.Convex.DiagonalTransientScalar
import UnadjustedLangevin.Convex.FiniteResponse

set_option linter.style.header false

/-! # Response of the Gibbs law to a finite ULA block -/

noncomputable section
open MeasureTheory Filter WassersteinMixing
open scoped ENNReal Topology

namespace ULA.Convex.Diagonal

variable {d : ℕ} {α : Fin d → ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Coordinate standard deviation of the Gibbs image after n updates. -/
def blockScale (a h : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (1 - a * h / 2 * ((1 - a * h) ^ n) ^ 2) *
    ((Real.sqrt (1 - a * h / 2))⁻¹ * (Real.sqrt a)⁻¹)

private lemma block_sq {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (hs : a * h < 1) (n : ℕ) :
    blockScale a h n ^ 2 =
      (1 - a * h / 2 * ((1 - a * h) ^ n) ^ 2) / (a * (1 - a * h / 2)) := by
  have hq : ((1 - a * h) ^ n) ^ 2 ≤ 1 := pow_le_one₀ (pow_nonneg (sub_nonneg.mpr hs.le) n)
    (pow_le_one₀ (sub_nonneg.mpr hs.le) (sub_le_self _ (mul_pos ha hh).le))
  have ht : a * h / 2 * ((1 - a * h) ^ n) ^ 2 ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) hq).trans (by linarith only [hs])
  rw [blockScale, mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht), mul_pow, inv_pow, inv_pow,
    Real.sq_sqrt (by linarith only [hs]), Real.sq_sqrt ha.le,
    div_eq_mul_inv _ (a * _), mul_inv, mul_comm _ a⁻¹]

/-- The exact law in the block response, obtained using the ordinary ULA kernel. -/
theorem block_law [NeZero d] (ha : ∀ i, 0 < α i) (c : E) {h : ℝ} (hh : 0 < h)
    (hs : ∀ i, α i * h < 1) (n : ℕ) :
    (ulaLawStep (potential α c) h)^[n] (gibbsMeasure (potential α c)) =
      law c (fun i ↦ blockScale (α i) h n) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, gibbs_eq ha]
    congr 1
    funext i
    have hp : 0 < 1 - α i * h / 2 := by linarith only [hs i]
    simp [targetScale, blockScale, (Real.sqrt_pos.mpr hp).ne']
  | succ n ih =>
    have hv : ∀ i, blockScale (α i) h (n + 1) ^ 2 =
        ((1 - α i * h) * blockScale (α i) h n) ^ 2 + 2 * h := by
      intro i
      rw [block_sq (ha i) hh (hs i), mul_pow, block_sq (ha i) hh (hs i), pow_succ]
      have hp : 0 < 1 - α i * h / 2 := by linarith only [hs i]
      rw [← mul_div_assoc, div_eq_iff (mul_pos (ha i) hp).ne', add_mul,
        div_mul_cancel₀ _ (mul_pos (ha i) hp).ne']
      ring
    rw [Function.iterate_succ_apply', ih]
    simpa using step ha c 0 hh (r := fun i ↦ blockScale (α i) h n)
      (s := fun i ↦ blockScale (α i) h (n + 1)) hv

theorem block_eq [NeZero d] (ha : ∀ i, 0 < α i) (c : E) {h : ℝ} (hh : 0 < h)
    (hs : ∀ i, α i * h < 1) (T : ℝ) :
    blockResponse (potential α c) T h =
      Real.sqrt (∑ i, ((blockScale (α i) h ⌈T / h⌉₊ - (Real.sqrt (α i))⁻¹) / h) ^ 2) := by
  rw [blockResponse, block_law ha c hh hs, gibbs_eq ha, wasserstein2Real,
    distance _ _ (fun i ↦ by unfold blockScale; positivity)
      (fun i ↦ by unfold targetScale; positivity),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  simp only [targetScale, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, div_pow, ← Finset.sum_div]
  rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_sq hh.le]

private lemma ceiling_duration {T : ℝ} (ht : 0 ≤ T) :
    Tendsto (fun h : ℝ ↦ (⌈T / h⌉₊ : ℝ) * h) (𝓝[>] 0) (𝓝 T) := by
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : Tendsto (fun h : ℝ ↦ T + h) (𝓝[>] 0) (𝓝 T) := by simpa using hid.const_add T
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact (div_le_iff₀ (show 0 < h from hh)).mp (Nat.le_ceil _)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hp : 0 < h := hh
    have hl := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg ht hp.le)).le hp.le
    rwa [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at hl

private lemma factor_limit {a T : ℝ} (ha : 0 < a) (ht : 0 ≤ T) :
    Tendsto (fun h : ℝ ↦ (1 - a * h) ^ ⌈T / h⌉₊) (𝓝[>] 0) (𝓝 (Real.exp (-(a * T)))) := by
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hd := ceiling_duration ht
  have hc : Tendsto (fun h : ℝ ↦ a / (1 - a * h)) (𝓝[>] 0) (𝓝 a) := by
    have hc : ContinuousAt (fun h : ℝ ↦ a / (1 - a * h)) 0 := by fun_prop (disch := simp)
    simpa only [Function.comp_def, mul_zero, sub_zero, div_one] using hc.tendsto.comp hid
  have hl := (Real.continuous_exp.tendsto _).comp (hc.mul hd).neg
  have hu := (Real.continuous_exp.tendsto _).comp (hd.const_mul a).neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hid.eventually_lt_const (one_div_pos.mpr ha)] with h hs
    simpa only [Function.comp_def, mul_assoc] using
      (power_bounds ((lt_div_iff₀' ha).mp hs) ⌈T / h⌉₊).1
  · filter_upwards [hid.eventually_lt_const (one_div_pos.mpr ha)] with h hs
    simpa only [Function.comp_def, mul_assoc] using
      (power_bounds ((lt_div_iff₀' ha).mp hs) ⌈T / h⌉₊).2

/-- The finite-time correction in one coordinate. -/
theorem blockScale_limit {a T : ℝ} (ha : 0 < a) (ht : 0 ≤ T) :
    Tendsto (fun h : ℝ ↦ (blockScale a h ⌈T / h⌉₊ - (Real.sqrt a)⁻¹) / h)
      (𝓝[>] 0) (𝓝 (Real.sqrt a * (1 - Real.exp (-(2 * a * T))) / 4)) := by
  let q (h : ℝ) := (1 - a * h) ^ ⌈T / h⌉₊
  let s (h : ℝ) := Real.sqrt (1 - a * h / 2)
  let r (h : ℝ) := Real.sqrt (1 - a * h / 2 * q h ^ 2)
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hq : Tendsto (fun h ↦ q h ^ 2) (𝓝[>] 0) (𝓝 (Real.exp (-(2 * a * T)))) := by
    have he : Real.exp (-(a * T)) ^ 2 = Real.exp (-(2 * a * T)) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [← he]
    exact (factor_limit ha ht).pow 2
  have hc : Tendsto (fun h : ℝ ↦ a * h / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hid.const_mul a).div_const 2
  have hs : Tendsto s (𝓝[>] 0) (𝓝 1) := by simpa [s] using (hc.const_sub 1).sqrt
  have hr : Tendsto r (𝓝[>] 0) (𝓝 1) := by
    simpa [r] using ((hc.mul hq).const_sub 1).sqrt
  have hu := ((hq.const_sub 1).const_mul (Real.sqrt a)).div
    ((hs.const_mul 2).mul (hr.add hs)) (by norm_num)
  rw [show (4 : ℝ) = 2 * 1 * (1 + 1) by norm_num]
  apply hu.congr'
  filter_upwards [self_mem_nhdsWithin, hid.eventually_lt_const (one_div_pos.mpr ha)] with h hh hu
  have hp : 0 < h := hh
  have hf : a * h < 1 := (lt_div_iff₀' ha).mp hu
  have hq' : q h ^ 2 ≤ 1 := pow_le_one₀ (pow_nonneg (sub_nonneg.mpr hf.le) _)
    (pow_le_one₀ (sub_nonneg.mpr hf.le) (sub_le_self _ (mul_pos ha hp).le))
  have h₀ : 0 < 1 - a * h / 2 := by linarith only [hf]
  have h₁ : 0 < 1 - a * h / 2 * q h ^ 2 := sub_pos.mpr
    (lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hq') (by linarith only [hf]))
  have h₂ : 0 < s h := Real.sqrt_pos.mpr h₀
  have h₃ : 0 < r h := Real.sqrt_pos.mpr h₁
  have h₄ : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hf₀ : (s h) ^ 2 = 1 - a * h / 2 := Real.sq_sqrt h₀.le
  have hf₁ : (r h) ^ 2 = 1 - a * h / 2 * q h ^ 2 := Real.sq_sqrt h₁.le
  change Real.sqrt a * (1 - q h ^ 2) / (2 * s h * (r h + s h)) =
    (r h * ((s h)⁻¹ * (Real.sqrt a)⁻¹) - (Real.sqrt a)⁻¹) / h
  field_simp
  rw [Real.sq_sqrt ha.le]
  linarith only [hf₀, hf₁]

theorem response_diagonal [NeZero d] (ha : ∀ i, 0 < α i) (c : E) {T : ℝ} (ht : 0 ≤ T) :
    Tendsto (blockResponse (potential α c) T) (𝓝[>] 0)
      (𝓝 (Real.sqrt (∑ i, α i * (1 - Real.exp (-(2 * α i * T))) ^ 2) / 4)) := by
  have hu := tendsto_finsetSum Finset.univ
    (fun i _ ↦ (blockScale_limit (ha i) ht).pow 2)
  have he : Real.sqrt (∑ i, (Real.sqrt (α i) * (1 - Real.exp (-(2 * α i * T))) / 4) ^ 2) =
      Real.sqrt (∑ i, α i * (1 - Real.exp (-(2 * α i * T))) ^ 2) / 4 := by
    simp_rw [div_pow, mul_pow, Real.sq_sqrt (ha _).le, ← Finset.sum_div]
    rw [Real.sqrt_div (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i).le (sq_nonneg _)),
      Real.sqrt_sq (by norm_num)]
  rw [← he]
  apply hu.sqrt.congr'
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i, α i * h < 1 := by
    apply eventually_all.mpr
    intro i
    filter_upwards [hid.eventually_lt_const (one_div_pos.mpr (ha i))] with h hu
    exact (lt_div_iff₀' (ha i)).mp hu
  filter_upwards [self_mem_nhdsWithin, hs] with h hh hh'
  exact (block_eq ha c hh hh' T).symm

/-- Orthogonal coordinate changes preserve the whole finite response. -/
theorem rotate_response {U : E → ℝ} (hU : A1 U) (R : E ≃ₗᵢ[ℝ] E) (T : ℝ) :
    blockResponse (U ∘ R) T = blockResponse U T := by
  funext h
  obtain ⟨_, hd, ⟨L, _, hl⟩, hz⟩ := hU
  have := isProbabilityMeasure_gibbs_of_finite_partition U hd.continuous hz
  have hg : (gibbsMeasure U).map R.symm = gibbsMeasure (U ∘ R) := gibbsMeasure_map_isometry _ U
  have hi (n : ℕ) : (ulaLawStep (U ∘ R) h)^[n] (gibbsMeasure (U ∘ R)) =
      ((ulaLawStep U h)^[n] (gibbsMeasure U)).map R.symm := by
    induction n with
    | zero => exact hg.symm
    | succ n ih =>
      have := ulaLawStep_iterate_isProbability U L hl h (gibbsMeasure U) n
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ulaLawStep_map_isometry R.symm U hd L hl, ih]
      rfl
  rw [blockResponse, hi, ← hg, wasserstein2Real_map_isometry]
  rfl

end ULA.Convex.Diagonal

open scoped RealInnerProductSpace

namespace ULA.Convex.Gaussian

variable {d : ℕ} [NeZero d] {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The small-step limit of the normalized displacement at any fixed
physical time, expressed in terms of the precision spectrum. -/
theorem response_limit (hs : H.IsSymmetric) (hp : ∀ z, z ≠ 0 → 0 < ⟪H z, z⟫) (c : E)
    {T : ℝ} (ht : 0 ≤ T) :
    Tendsto (blockResponse (quadratic H c) T) (𝓝[>] 0)
      (𝓝 (Real.sqrt (∑ i, precision hs i *
        (1 - Real.exp (-(2 * precision hs i * T))) ^ 2) / 4)) := by
  rw [quadratic_eq hs c, Diagonal.rotate_response (Diagonal.admissible (precision_pos hs hp) _)]
  exact Diagonal.response_diagonal (precision_pos hs hp) _ ht

end ULA.Convex.Gaussian
