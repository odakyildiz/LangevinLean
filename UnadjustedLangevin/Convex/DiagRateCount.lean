import UnadjustedLangevin.Convex.DiagRateLimit
import UnadjustedLangevin.Convex.DiagRateLower
import UnadjustedLangevin.Convex.DiagRateStability
import UnadjustedLangevin.Convex.DiagRateSufficient

set_option linter.style.header false

/-! # Exact leading iteration count of fixed-step ULA for diagonal Gaussians

Every starting point and every positive diagonal precision are allowed.
The leading coefficient is the stationary slope divided by the slowest
active mean or variance rate, with no restriction on the competing steps. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ULA.Convex.Diagonal

variable {d : ℕ} [NeZero d] {α : Fin d → ℝ} {ε δ K : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A concrete sufficient count and an explicit step, for every later iterate. -/
theorem fixed_step (ha : ∀ i, 0 < α i) (c x : E) (he : 0 < ε)
    (hd : 0 < δ) (hd₁ : δ ≤ 1)
    (hsmall : ∀ j, α j * ε ≤ δ / 2 * slope α)
    (hK : Real.log (4 * radius α c x / δ) ≤ K) :
    let h := ε / (slope α * (1 + δ))
    0 < h ∧ ∀ n : ℕ, ⌈(Real.log (1 / ε) + K) / (rate α c x * h)⌉₊ ≤ n →
      wasserstein2 ((ulaLawStep (potential α c) h)^[n] (Measure.dirac x))
        (gibbsMeasure (potential α c)) ≤ ENNReal.ofReal ε := by
  intro h
  have hb := slope_pos ha
  have hh : 0 < h := by unfold h; positivity
  have hs (i : Fin d) : α i * h ≤ δ / 2 := by
    unfold h
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hsmall i, mul_nonneg (sq_nonneg δ) hb.le]
  have hs' (i : Fin d) : α i * h < 2 := by linarith only [hs i, hd₁]
  refine ⟨hh, ?_⟩
  intro n hn
  rw [error_eq ha c x hh hs' n]
  exact ENNReal.ofReal_le_ofReal (sufficient ha c x he hd hd₁ hK rfl hs n hn)

/-- The two bounds use the same slope and rate. Only the logarithmic
offset and a single rounded step depend on how the estimates are obtained. -/
theorem count_bounds (ha : ∀ i, 0 < α i) (c x : E) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hd : 0 < δ) (hd₁ : δ < 1)
    (hsmall : ∀ j, α j * ε ≤ δ / 2 * slope α)
    (i : Fin d) (hi : rate α c x = speed (α i) (x i - c i))
    (hK₀ : 0 ≤ K) (hK₁ : Real.log (multiplier (α i) (x i - c i)) ≤ K)
    (hK₂ : Real.log (4 * radius α c x / δ) ≤ K) :
    let N := coldUlaOptimalCount (potential α c) x ε
    slope α * (1 - δ) * (Real.log (1 / ε) - K) ≤ rate α c x * ε * (N : ℝ) ∧
    rate α c x * ε * (N : ℝ) ≤
      slope α * (1 + δ) * (Real.log (1 / ε) + K) + rate α c x * ε := by
  intro N
  have hb := slope_pos ha
  have hr := rate_pos ha c x
  obtain ⟨hconv, hU, ⟨L, hL, hLip⟩, hZ⟩ := admissible ha c
  have hmin := coldUlaOptimalCount_isLeast d (potential α c) L hL hconv hU hLip hZ x he
  constructor
  · obtain ⟨h, hh, hacc⟩ := hmin.1
    obtain ⟨_, hcap, hscalar⟩ := successful_step ha hh he hacc
    have hs (j : Fin d) : α j * h ≤ δ := by
      apply (mul_le_mul_iff_right₀ hb).mp
      linarith only [mul_le_mul_of_nonneg_left hcap (ha j).le, hsmall j, mul_pos hd hb]
    exact count_lower ha hh hd₁ hs he hscalar i hi hK₁
  · let h := ε / (slope α * (1 + δ))
    let y := (Real.log (1 / ε) + K) / (rate α c x * h)
    obtain ⟨hh, hacc⟩ := fixed_step ha c x he hd hd₁.le hsmall hK₂
    change 0 < h at hh
    have hlog := Real.log_nonneg ((one_le_div he).mpr he₁)
    have hy : 0 ≤ y := by unfold y; positivity
    have hN : N ≤ ⌈y⌉₊ := hmin.2 (show ⌈y⌉₊ ∈ coldUlaCounts (potential α c) x ε
      from ⟨h, hh, hacc⟩)
    have hu := (Nat.cast_le (α := ℝ) |>.mpr hN).trans (Nat.ceil_lt_add_one hy).le
    refine (mul_le_mul_of_nonneg_left hu (mul_pos hr he).le).trans_eq ?_
    unfold y h
    field_simp

/-- Exact leading constant for ordinary fixed-step ULA from an arbitrary
deterministic point. The minimum refers to accuracy at every subsequent iterate. -/
theorem count_limit (ha : ∀ i, 0 < α i) (c x : E) :
    Tendsto (fun ε : ℝ ↦ ε * (coldUlaOptimalCount (potential α c) x ε : ℝ) /
      Real.log (1 / ε)) (𝓝[>] 0) (𝓝 (slope α / rate α c x)) := by
  have hb := slope_pos ha
  apply cold_limit_of_envelopes hb (rate_pos ha c x)
  intro δ hd hd₁
  obtain ⟨i, hi⟩ := slowest α c x
  let K := max 0 (max (Real.log (multiplier (α i) (x i - c i)))
    (Real.log (4 * radius α c x / δ)))
  have hK : 0 ≤ K := le_max_left _ _
  refine ⟨K, hK, ?_⟩
  have ht : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, α j * ε ≤ δ / 2 * slope α := by
    apply eventually_all.mpr
    intro j
    have hp : 0 < δ / 2 * slope α / α j := by have := ha j; positivity
    filter_upwards [ht.eventually_le_const hp] with ε hε
    exact (le_div_iff₀' (ha j)).mp hε
  filter_upwards [self_mem_nhdsWithin, ht.eventually_le_const zero_lt_one, hs]
    with ε he he₁ hsmall
  exact count_bounds ha c x he he₁ hd hd₁ hsmall i hi hK
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))

end ULA.Convex.Diagonal
