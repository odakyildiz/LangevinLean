import UnadjustedLangevin.Convex.DiagRateLimit

set_option linter.style.header false

/-! # A transient criterion at the scale of the stationary bias -/

noncomputable section

open Filter
open scoped Topology

namespace ULA.Convex

/-- The transient is comparable to an exponential, up to an arbitrarily
small multiple of h and an arbitrarily small perturbation of its rate.
The comparison starts after bounded physical time T, independently of h. -/
def ColdTransient (A : ℝ → ℕ → ℝ) (r : ℝ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ζ < r → ∃ K T : ℝ, 0 < K ∧ 0 ≤ T ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ n : ℕ, T ≤ (n : ℝ) * h →
      K⁻¹ * Real.exp (-((r + ζ) * (n : ℝ) * h)) - ζ * h ≤ A h n ∧
      A h n ≤ K * Real.exp (-((r - ζ) * (n : ℝ) * h)) + ζ * h

private lemma select_slack {b r δ : ℝ} (hb : 0 < b) (hr : 0 < r) (hd : 0 < δ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ < r ∧ 2 * ζ < b ∧
      b * (1 - δ) * (r + ζ) ≤ r * (b - ζ) ∧
      r * (b + 3 * ζ) ≤ b * (1 + δ) * (r - ζ) := by
  have hid : Tendsto (fun z : ℝ ↦ z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlo : ContinuousAt (fun z : ℝ ↦ r * (b - z) - b * (1 - δ) * (r + z)) 0 := by fun_prop
  have hhi : ContinuousAt (fun z : ℝ ↦ b * (1 + δ) * (r - z) - r * (b + 3 * z)) 0 := by fun_prop
  have hp : 0 < b * δ * r := by positivity
  have hn : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have ht := (hlo.tendsto.mono_left hn).eventually_const_lt
    (show 0 < r * (b - 0) - b * (1 - δ) * (r + 0) by linarith only [hp])
  have hu := (hhi.tendsto.mono_left hn).eventually_const_lt
    (show 0 < b * (1 + δ) * (r - 0) - r * (b + 3 * 0) by linarith only [hp])
  apply Eventually.exists (f := 𝓝[>] (0 : ℝ))
  filter_upwards [self_mem_nhdsWithin, hid.eventually_lt_const hr,
    hid.eventually_lt_const (half_pos hb), ht, hu] with ζ hz hz' hsmall hl hu'
  exact ⟨hz, hz', by linarith only [hsmall], (sub_pos.mp hl).le, (sub_pos.mp hu').le⟩

variable {A : ℝ → ℕ → ℝ} {B : ℝ → ℝ} {N : ℕ} {b r δ ζ K T C h ε : ℝ}

private lemma lower_time (hr : 0 < r) (hz : 0 < ζ) (hK : 0 < K) (hT : 0 ≤ T)
    (he : 0 < ε) (hh : 0 < h) (hh₁ : h ≤ 1) (hzh : ζ * h ≤ ε)
    (hC : Real.log (3 * K) + (r + ζ) * (T + 1) ≤ C)
    (hm : ∀ n : ℕ, T ≤ (n : ℝ) * h →
      K⁻¹ * Real.exp (-((r + ζ) * (n : ℝ) * h)) - ζ * h ≤ A h n)
    (hacc : ∀ n ≥ N, A h n ≤ 2 * ε) :
    Real.log (1 / ε) - C ≤ (r + ζ) * (N : ℝ) * h := by
  let m := ⌈T / h⌉₊
  have hlo : T ≤ (m : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hhi : (m : ℝ) * h ≤ T + 1 := by
    have hlt := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hT hh.le)).le hh.le
    rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hlt
    exact hlt.trans (add_le_add le_rfl hh₁)
  let n := N + m
  have ht : T ≤ (n : ℝ) * h := by
    unfold n
    rw [Nat.cast_add, add_mul]
    exact hlo.trans (le_add_of_nonneg_left (by positivity))
  have hu : Real.exp (-((r + ζ) * (n : ℝ) * h)) ≤ 3 * K * ε := by
    apply (mul_le_mul_iff_right₀ (inv_pos.mpr hK)).mp
    rw [show K⁻¹ * (3 * K * ε) = 3 * ε by field_simp]
    linarith only [hm n ht, hacc n (Nat.le_add_right ..), hzh]
  have hl := (Real.le_log_iff_exp_le (by positivity)).mpr hu
  unfold n at hl
  rw [Nat.cast_add, Real.log_mul (by positivity) he.ne'] at hl
  rw [one_div, Real.log_inv]
  linarith only [hl, hC, mul_le_mul_of_nonneg_left hhi (add_pos hr hz).le]

private lemma lower_bound (hr : 0 < r) (hz : 0 < ζ) (hb : 2 * ζ < b)
    (hK : 0 < K) (hT : 0 ≤ T) (he : 0 < ε) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hC : Real.log (3 * K) + (r + ζ) * (T + 1) ≤ C)
    (hcoef : b * (1 - δ) * (r + ζ) ≤ r * (b - ζ))
    (hlog : C ≤ Real.log (1 / ε)) (hs : (b - ζ) * h ≤ ε)
    (hm : ∀ n : ℕ, T ≤ (n : ℝ) * h →
      K⁻¹ * Real.exp (-((r + ζ) * (n : ℝ) * h)) - ζ * h ≤ A h n)
    (hacc : ∀ n ≥ N, A h n ≤ 2 * ε) :
    b * (1 - δ) * (Real.log (1 / ε) - C) ≤ r * ε * N := by
  have hp : 0 < b - ζ := by linarith only [hb, hz]
  have hzh : ζ * h ≤ ε := (mul_le_mul_of_nonneg_right (by linarith : ζ ≤ b - ζ) hh.le).trans hs
  have ht := lower_time hr hz hK hT he hh hh₁ hzh hC hm hacc
  apply (mul_le_mul_iff_left₀ (add_pos hr hz)).mp
  linarith only [mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hlog),
    mul_le_mul_of_nonneg_left ht (mul_pos hr hp).le,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ r * (r + ζ) * N by positivity)]

private lemma upper_time (hr : ζ < r) (hz : 0 < ζ) (hK : 0 < K)
    (hh : 0 < h) (htr : (r - ζ) * T ≤ C)
    (hC : Real.log (K * (b + 3 * ζ) / ζ) ≤ C) (hb : 0 < b)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hx : h = ε / (b + 3 * ζ))
    (hm : ∀ n : ℕ, T ≤ (n : ℝ) * h →
      A h n ≤ K * Real.exp (-((r - ζ) * (n : ℝ) * h)) + ζ * h)
    (hs : B h ≤ (b + ζ) * h) :
    ∀ n ≥ ⌈(Real.log (1 / ε) + C) / ((r - ζ) * h)⌉₊, A h n + B h ≤ ε := by
  intro n hn
  have hp := sub_pos.mpr hr
  have ht := (div_le_iff₀ (mul_pos hp hh)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
  have hl := Real.log_nonneg ((one_le_div he).mpr he₁)
  have hT : T ≤ (n : ℝ) * h := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [htr, hl, ht]
  have hu : K * Real.exp (-((r - ζ) * (n : ℝ) * h)) ≤ ζ * h := by
    rw [← le_div_iff₀' hK, ← Real.le_log_iff_exp_le (by positivity),
      Real.log_div (by positivity) hK.ne', Real.log_mul hz.ne' hh.ne',
      congrArg Real.log hx, Real.log_div he.ne' (by positivity)]
    rw [one_div, Real.log_inv] at ht
    rw [Real.log_div (by positivity) hz.ne', Real.log_mul hK.ne' (by positivity)] at hC
    linarith only [ht, hC]
  have hsv : h * (b + 3 * ζ) = ε := by rw [hx, div_mul_cancel₀ _ (by positivity)]
  linarith only [hu, hm n hT, hs, hsv]

private lemma upper_bound (hb : 0 < b) (hr : ζ < r) (hz : 0 < ζ) (hK : 0 < K)
    (htr : (r - ζ) * T ≤ C) (hC : Real.log (K * (b + 3 * ζ) / ζ) ≤ C) (hC₀ : 0 ≤ C)
    (hcoef : r * (b + 3 * ζ) ≤ b * (1 + δ) * (r - ζ))
    (he : 0 < ε) (he₁ : ε ≤ 1) (hx : h = ε / (b + 3 * ζ))
    (hm : ∀ n : ℕ, T ≤ (n : ℝ) * h →
      A h n ≤ K * Real.exp (-((r - ζ) * (n : ℝ) * h)) + ζ * h)
    (hs : B h ≤ (b + ζ) * h)
    (hu : ∀ m : ℕ, (∀ n ≥ m, A h n + B h ≤ ε) → N ≤ m) :
    r * ε * N ≤ b * (1 + δ) * (Real.log (1 / ε) + C) + r * ε := by
  have hp := sub_pos.mpr hr
  have hr₀ := hz.trans hr
  have hh : 0 < h := by rw [hx]; positivity
  let y := (Real.log (1 / ε) + C) / ((r - ζ) * h)
  have hl := add_nonneg (Real.log_nonneg ((one_le_div he).mpr he₁)) hC₀
  have hy : 0 ≤ y := div_nonneg hl (mul_pos hp hh).le
  have hN : N ≤ ⌈y⌉₊ := hu _ (upper_time hr hz hK hh htr hC hb he he₁ hx hm hs)
  have hceil := (Nat.cast_le (α := ℝ) |>.mpr hN).trans (Nat.ceil_lt_add_one hy).le
  apply (mul_le_mul_of_nonneg_left hceil (mul_pos hr₀ he).le).trans
  rw [mul_add, mul_one]
  apply add_le_add _ le_rfl
  unfold y
  rw [hx]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hcoef hl]

/-- The normalized count converges if the bias has a positive first
variation and the transient has a sharp exponential rate at scale h.
Success forces an O(ε) step and small stationary and transient distances.
Conversely, bounding their sum on a tail gives a sufficient count. -/
theorem cold_limit_of_transient {M : ℝ → ℕ}
    (hb : 0 < b) (hr : 0 < r) (hbias : Tendsto (fun h ↦ B h / h) (𝓝[>] 0) (𝓝 b))
    (hmix : ColdTransient A r)
    (hneed : ∃ D : ℝ, 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ h : ℝ,
      0 < h ∧ h ≤ D * ε ∧ B h ≤ ε ∧ ∀ n ≥ M ε, A h n ≤ 2 * ε)
    (hsuff : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ ε : ℝ, 0 < ε →
      ∀ m : ℕ, (∀ n ≥ m, A h n + B h ≤ ε) → M ε ≤ m) :
    Tendsto (fun ε : ℝ ↦ ε * (M ε : ℝ) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 (b / r)) := by
  obtain ⟨D, hD, need⟩ := hneed
  apply cold_limit_of_envelopes hb hr
  intro δ hd _
  obtain ⟨ζ, hz, hzr, hzb, hlo, hhi⟩ := select_slack hb hr hd
  obtain ⟨K, T, hK, hT, hmix⟩ := hmix ζ hz hzr
  let C := max (Real.log (3 * K) + (r + ζ) * (T + 1))
    (max ((r - ζ) * T) (Real.log (K * (b + 3 * ζ) / ζ)))
  have hC₁ : Real.log (3 * K) + (r + ζ) * (T + 1) ≤ C := le_max_left _ _
  have hC₂ : (r - ζ) * T ≤ C := le_max_of_le_right (le_max_left _ _)
  have hC₃ : Real.log (K * (b + 3 * ζ) / ζ) ≤ C := le_max_of_le_right (le_max_right _ _)
  have hC : 0 ≤ C := (mul_nonneg (sub_nonneg.mpr hzr.le) hT).trans hC₂
  refine ⟨C, hC, ?_⟩
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := hbias.eventually_const_lt (sub_lt_self b hz)
  have hu := hbias.eventually_lt_const (lt_add_of_pos_right b hz)
  have hgood := hmix.and (hl.and (hu.and (hsuff.and (hid.eventually_le_const zero_lt_one))))
  obtain ⟨H, hH, hgood⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (eventually_iff.mp hgood)
  have hH₀ : 0 < H := hH
  have hstep : 0 < b + 3 * ζ := by positivity
  have ht : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin, need, hid.eventually_le_const zero_lt_one,
    hid.eventually_le_const (div_pos hH₀ hD),
    hid.eventually_le_const (mul_pos hH₀ hstep), ht.eventually (eventually_ge_atTop C)]
    with ε he hn he₁ heD heH hlog
  have hep : 0 < ε := he
  constructor
  · obtain ⟨h, hh, hcap, hB, hA⟩ := hn
    have hhH := hcap.trans ((le_div_iff₀' hD).mp heD)
    obtain ⟨hm, hl, _, _, hh₁⟩ := hgood (Set.mem_Ioc.mpr ⟨hh, hhH⟩)
    have hlin := ((lt_div_iff₀ hh).mp hl).le.trans hB
    exact lower_bound hr hz hzb hK hT hep hh hh₁ hC₁ hlo hlog hlin
      (fun n ht ↦ (hm n ht).1) hA
  · let h := ε / (b + 3 * ζ)
    have hh := div_pos hep hstep
    have hhH : h ≤ H := (div_le_iff₀ hstep).mpr heH
    obtain ⟨hm, _, hu, hs, _⟩ := hgood (Set.mem_Ioc.mpr ⟨hh, hhH⟩)
    exact upper_bound hb hzr hz hK hC₂ hC₃ hC hhi hep he₁ rfl
      (fun n ht ↦ (hm n ht).2) ((div_lt_iff₀ hh).mp hu).le (hs ε hep)

end ULA.Convex
