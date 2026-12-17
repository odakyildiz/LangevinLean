import UnadjustedLangevin.Convex.DiagRateLimit

set_option linter.style.header false

/-! # Sharp counts from two observations of the transient -/

noncomputable section

open Filter
open scoped Topology

namespace ULA.Convex

/-- Observe the chain at physical time a log(1/h) / r, rounded up to a grid point. -/
def coldClock (r a h : ℝ) : ℕ := ⌈a * Real.log (1 / h) / (r * h)⌉₊

/-- For each relative tolerance ζ, the transient divided by the step
diverges at the earlier observation and vanishes at the later one. -/
def ColdCrossing (A : ℝ → ℕ → ℝ) (r : ℝ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ζ < 1 →
    Tendsto (fun h ↦ A h (coldClock r (1 - ζ) h) / h) (𝓝[>] 0) atTop ∧
    Tendsto (fun h ↦ A h (coldClock r (1 + ζ) h) / h) (𝓝[>] 0) (𝓝 0)

private lemma crossing_slack {b δ : ℝ} (hb : 0 < b) (hd : 0 < δ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 ∧ ζ < b ∧
      b * (1 - δ) ≤ (b - ζ) * (1 - ζ) ∧
      (b + 3 * ζ) * (1 + ζ) ≤ b * (1 + δ) := by
  have hid : Tendsto (fun z : ℝ ↦ z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlo := (hid.const_sub b).mul (hid.const_sub 1)
  have hhi := ((hid.const_mul 3).const_add b).mul (hid.const_add 1)
  have hp := mul_pos hb hd
  have ht := hlo.eventually_const_lt
    (show b * (1 - δ) < (b - 0) * (1 - 0) by linarith only [hp])
  have hu := hhi.eventually_lt_const
    (show (b + 3 * 0) * (1 + 0) < b * (1 + δ) by linarith only [hp])
  apply Eventually.exists (f := 𝓝[>] (0 : ℝ))
  filter_upwards [self_mem_nhdsWithin, hid.eventually_lt_const zero_lt_one,
    hid.eventually_lt_const hb, ht, hu] with ζ hz hz' hsmall hl hu'
  exact ⟨hz, hz', hsmall, hl.le, hu'.le⟩

variable {A : ℝ → ℕ → ℝ} {B : ℝ → ℝ} {N : ℕ} {b r δ ζ c D C h ε : ℝ}

private lemma crossing_lower (hr : 0 < r) (hz : ζ < 1) (hb : ζ < b)
    (hc : 0 < c) (hD : 0 < D) (he : 0 < ε) (hh : c * ε ≤ h) (hcap : h ≤ D * ε)
    (hC : Real.log D ≤ C) (hlog : C ≤ Real.log (1 / ε))
    (hcoef : b * (1 - δ) ≤ (b - ζ) * (1 - ζ)) (hs : (b - ζ) * h ≤ ε)
    (hm : 2 / c < A h (coldClock r (1 - ζ) h) / h)
    (hacc : ∀ n ≥ N, A h n ≤ 2 * ε) :
    b * (1 - δ) * (Real.log (1 / ε) - C) ≤ r * ε * N := by
  have hp := (mul_pos hc he).trans_le hh
  have hn : coldClock r (1 - ζ) h < N := by
    by_contra! hne
    rw [lt_div_iff₀ hp, div_mul_eq_mul_div, div_lt_iff₀ hc] at hm
    linarith only [hm, mul_le_mul_of_nonneg_right (hacc _ hne) hc.le, hh]
  have ht := (div_le_iff₀ (mul_pos hr hp)).mp
    ((Nat.le_ceil ((1 - ζ) * Real.log (1 / h) / (r * h))).trans (Nat.cast_le.mpr hn.le))
  have hl : Real.log (1 / ε) - C ≤ Real.log (1 / h) := by
    have hu := Real.log_le_log hp hcap
    rw [Real.log_mul hD.ne' he.ne'] at hu
    rw [one_div, Real.log_inv, one_div, Real.log_inv]
    linarith only [hu, hC]
  have hz₀ := sub_pos.mpr hz
  have hb₀ := sub_pos.mpr hb
  linarith only [mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hlog),
    mul_le_mul_of_nonneg_left hl (mul_pos hb₀ hz₀).le,
    mul_le_mul_of_nonneg_left ht hb₀.le,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ r * N by positivity)]

private lemma crossing_upper (hb : 0 < b) (hr : 0 < r) (hz : 0 < ζ)
    (he : 0 < ε) (hh₁ : h ≤ 1) (hx : h = ε / (b + 3 * ζ))
    (hC : Real.log (b + 3 * ζ) ≤ C) (hlog : 0 ≤ Real.log (1 / ε) + C)
    (hcoef : (b + 3 * ζ) * (1 + ζ) ≤ b * (1 + δ))
    (hm : A h (coldClock r (1 + ζ) h) / h < ζ) (hs : B h ≤ (b + ζ) * h)
    (hu : ∀ m : ℕ, A h m + B h ≤ ε → N ≤ m) :
    r * ε * N ≤ b * (1 + δ) * (Real.log (1 / ε) + C) + r * ε := by
  have hh : 0 < h := by rw [hx]; positivity
  have hsv : h * (b + 3 * ζ) = ε := by rw [hx, div_mul_cancel₀ _ (by positivity)]
  have hN : N ≤ coldClock r (1 + ζ) h := by
    apply hu
    linarith only [hsv, hs, (div_lt_iff₀ hh).mp hm, mul_pos hz hh]
  have hl : Real.log (1 / h) ≤ Real.log (1 / ε) + C := by
    rw [one_div, Real.log_inv, one_div, Real.log_inv, congrArg Real.log hx,
      Real.log_div he.ne' (by positivity)]
    linarith only [hC]
  have hpos := Real.log_nonneg ((one_le_div hh).mpr hh₁)
  have hy : 0 ≤ (1 + ζ) * Real.log (1 / h) / (r * h) := by positivity
  have hceil := (Nat.cast_le (α := ℝ) |>.mpr hN).trans (Nat.ceil_lt_add_one hy).le
  apply (mul_le_mul_of_nonneg_left hceil (mul_pos hr he).le).trans
  rw [mul_add, mul_one]
  apply add_le_add _ le_rfl
  rw [show r * ε * ((1 + ζ) * Real.log (1 / h) / (r * h)) =
    (b + 3 * ζ) * (1 + ζ) * Real.log (1 / h) by
      field_simp
      rw [← hsv]
      ring]
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans
    (mul_le_mul_of_nonneg_right hcoef hlog)

/-- A bias slope and a two-time crossing determine the asymptotic coefficient.
The cost model only needs necessary bounds at a minimizing step of order ε,
and a sufficient test using the sum of distances at a single iterate. -/
theorem cold_limit_of_crossing {M : ℝ → ℕ}
    (hb : 0 < b) (hr : 0 < r) (hbias : Tendsto (fun h ↦ B h / h) (𝓝[>] 0) (𝓝 b))
    (hmix : ColdCrossing A r)
    (hneed : ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ h : ℝ,
      c * ε ≤ h ∧ h ≤ D * ε ∧ B h ≤ ε ∧ ∀ n ≥ M ε, A h n ≤ 2 * ε)
    (hsuff : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ ε : ℝ, 0 < ε →
      ∀ m : ℕ, A h m + B h ≤ ε → M ε ≤ m) :
    Tendsto (fun ε : ℝ ↦ ε * (M ε : ℝ) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 (b / r)) := by
  obtain ⟨c, D, hc, hD, need⟩ := hneed
  apply cold_limit_of_envelopes hb hr
  intro δ hd _
  obtain ⟨ζ, hz, hz₁, hzb, hlo, hhi⟩ := crossing_slack hb hd
  obtain ⟨hm, hp⟩ := hmix ζ hz hz₁
  let C := max 0 (max (Real.log D) (Real.log (b + 3 * ζ)))
  have hC₀ : 0 ≤ C := le_max_left _ _
  have hC₁ : Real.log D ≤ C := le_max_of_le_right (le_max_left _ _)
  have hC₂ : Real.log (b + 3 * ζ) ≤ C := le_max_of_le_right (le_max_right _ _)
  refine ⟨C, hC₀, ?_⟩
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := hbias.eventually_const_lt (sub_lt_self b hz)
  have hu := hbias.eventually_lt_const (lt_add_of_pos_right b hz)
  have hgood := (hm.eventually (eventually_gt_atTop (2 / c))).and
    ((hp.eventually_lt_const hz).and (hl.and (hu.and (hsuff.and (hid.eventually_le_const
      zero_lt_one)))))
  obtain ⟨H, hH, hgood⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (eventually_iff.mp hgood)
  have hH₀ : 0 < H := hH
  have hstep : 0 < b + 3 * ζ := by positivity
  have ht : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin, need, hid.eventually_le_const (div_pos hH₀ hD),
    hid.eventually_le_const (mul_pos hH₀ hstep), ht.eventually (eventually_ge_atTop C)]
    with ε he hn heD heH hlog
  have hep : 0 < ε := he
  constructor
  · obtain ⟨h, hh, hcap, hB, hA⟩ := hn
    have hhH := hcap.trans ((le_div_iff₀' hD).mp heD)
    have hpos := (mul_pos hc hep).trans_le hh
    obtain ⟨hm, _, hl, _⟩ := hgood (Set.mem_Ioc.mpr ⟨hpos, hhH⟩)
    have hlin := ((lt_div_iff₀ hpos).mp hl).le.trans hB
    exact crossing_lower hr hz₁ hzb hc hD hep hh hcap hC₁ hlog hlo hlin hm hA
  · let h := ε / (b + 3 * ζ)
    have hh := div_pos hep hstep
    have hhH : h ≤ H := (div_le_iff₀ hstep).mpr heH
    obtain ⟨_, hm, _, hu, hs, h₁⟩ := hgood (Set.mem_Ioc.mpr ⟨hh, hhH⟩)
    exact crossing_upper hb hr hz hep h₁ rfl hC₂ (add_nonneg (hC₀.trans hlog) hC₀) hhi hm
      ((div_lt_iff₀ hh).mp hu).le (hs ε hep)

end ULA.Convex
