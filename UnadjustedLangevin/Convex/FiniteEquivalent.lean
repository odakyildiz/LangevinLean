import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Equivalence of leading counts under a quadratic change in tolerance

Only the two comparisons of counts are used. Neither count needs to be
monotone, and the results include nonconvergent normalized counts.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace ULA.Convex

private def reduced (ε : ℝ) := ε - ε ^ 2

private lemma small_tolerances :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 ∧ 0 < reduced ε ∧ reduced ε < 1 := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hid.eventually_lt_const zero_lt_one] with ε he hl
  have hp : 0 < ε := he
  refine ⟨hp, hl, ?_, lt_of_le_of_lt (sub_le_self _ (sq_nonneg ε)) hl⟩
  unfold reduced
  nlinarith only [mul_pos hp (sub_pos.mpr hl)]

/-- Every small positive tolerance occurs as the reduced tolerance of
another small positive input. -/
private lemma reduce_eventual {p : ℝ → Prop} :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), p (reduced ε)) ↔ ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ε := by
  have h₀ : reduced 0 = 0 := by simp [reduced]
  constructor
  · intro h
    obtain ⟨t, ht, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
      (eventually_iff.mp (h.and small_tolerances))
    have hp : 0 < t := ht
    have ht' : 0 < reduced t := (hsub (show t ∈ Ioc 0 t from ⟨hp, le_rfl⟩)).2.2.2.1
    refine mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨reduced t, ht', ?_⟩
    have hs := intermediate_value_Ioc hp.le
      (show ContinuousOn reduced (Icc 0 t) by unfold reduced; fun_prop)
    rw [h₀] at hs
    intro ε he
    obtain ⟨u, hu, rfl⟩ := hs he
    exact (hsub hu).1
  · have hd : ContinuousAt reduced 0 := by unfold reduced; fun_prop
    have hlim : Tendsto reduced (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, small_tolerances.mono fun ε h ↦ h.2.2.1⟩
      simpa only [h₀] using hd.tendsto.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    exact hlim.eventually

private def normalized (M : ℝ → ℕ) (ε : ℝ) := ε * (M ε : ℝ) / Real.log (1 / ε)

private def factor (ε : ℝ) := (1 - ε) / (1 - Real.log (1 - ε) / Real.log (1 / ε))

private lemma factor_limit : Tendsto factor (𝓝[>] 0) (𝓝 1) := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have h := hid.const_sub 1
  have hd := ((h.log (by simp)).div_atTop hl).const_sub 1
  simpa only [sub_zero, div_one] using! h.div hd (by simp)

private lemma log_positive {ε : ℝ} (he : 0 < ε) (hl : ε < 1) :
    0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div he).mpr hl)

variable {P N : ℝ → ℕ}

private lemma normalized_le (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε ≤ N ε) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), normalized P ε ≤ normalized N ε := by
  filter_upwards [h, small_tolerances] with ε hε ht
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hε) ht.1.le) (log_positive ht.1 ht.2.1).le

private lemma shifted_le (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), N ε ≤ P (ε - ε ^ 2)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), normalized N ε * factor ε ≤ normalized P (reduced ε) := by
  filter_upwards [h, small_tolerances] with ε hε ht
  obtain ⟨he, hε', hr, hr'⟩ := ht
  have hl := log_positive he hε'
  have hl' := log_positive hr hr'
  have hd : Real.log (1 / reduced ε) = Real.log (1 / ε) - Real.log (1 - ε) := by
    rw [show 1 / reduced ε = (1 / ε) / (1 - ε) by
      rw [show reduced ε = ε * (1 - ε) by unfold reduced; ring]
      simp [div_eq_mul_inv, mul_comm]]
    exact Real.log_div (one_div_ne_zero he.ne') (sub_pos.mpr hε').ne'
  have hf : 1 - Real.log (1 - ε) / Real.log (1 / ε) =
      Real.log (1 / reduced ε) / Real.log (1 / ε) := by
    rw [hd, sub_div, div_self hl.ne']
  calc
    _ = reduced ε * (N ε : ℝ) / Real.log (1 / reduced ε) := by
      rw [normalized, factor, hf]
      field_simp
      unfold reduced
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hε) hr.le) hl'.le

private lemma lower_transfer (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), N ε ≤ P (ε - ε ^ 2))
    {a b : ℝ} (hab : a < b) (hn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), b < normalized N ε) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), a < normalized P ε := by
  have hb : Tendsto (fun ε ↦ b * factor ε) (𝓝[>] 0) (𝓝 b) := by
    simpa only [mul_one] using factor_limit.const_mul b
  apply reduce_eventual.mp
  filter_upwards [hn, shifted_le h, hb.eventually_const_lt hab,
    factor_limit.eventually_const_lt zero_lt_one] with ε h₁ h₂ h₃ h₄
  exact (h₃.trans (mul_lt_mul_of_pos_right h₁ h₄)).trans_le h₂

private lemma upper_transfer (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), N ε ≤ P (ε - ε ^ 2))
    {a b : ℝ} (hab : a < b) (hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), normalized P ε < a) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), normalized N ε < b := by
  have hb : Tendsto (fun ε ↦ b * factor ε) (𝓝[>] 0) (𝓝 b) := by
    simpa only [mul_one] using factor_limit.const_mul b
  filter_upwards [reduce_eventual.mpr hp, shifted_le h, hb.eventually_const_lt hab,
    factor_limit.eventually_const_lt zero_lt_one] with ε h₁ h₂ h₃ h₄
  exact lt_of_mul_lt_mul_right ((h₂.trans_lt h₁).trans h₃) h₄.le

/-- The normalized count converges to the same coefficient on either side
of a quadratic change in tolerance. No growth bound is needed. -/
theorem cold_limit_iff_of_counts {c : ℝ}
    (hlo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε ≤ N ε)
    (hhi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), N ε ≤ P (ε - ε ^ 2)) :
    Tendsto (fun ε : ℝ ↦ ε * (N ε : ℝ) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 c) ↔
    Tendsto (fun ε : ℝ ↦ ε * (P ε : ℝ) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 c) := by
  change Tendsto (normalized N) _ _ ↔ Tendsto (normalized P) _ _
  rw [tendsto_order, tendsto_order]
  constructor
  · rintro ⟨hnl, hnu⟩
    constructor
    · intro a ha
      obtain ⟨b, hab, hb⟩ := exists_between ha
      exact lower_transfer hhi hab (hnl b hb)
    · intro b hb
      filter_upwards [normalized_le hlo, hnu b hb] with ε h₁ h₂ using h₁.trans_lt h₂
  · rintro ⟨hpl, hpu⟩
    constructor
    · intro a ha
      filter_upwards [normalized_le hlo, hpl a ha] with ε h₁ h₂ using h₂.trans_le h₁
    · intro b hb
      obtain ⟨a, ha, hab⟩ := exists_between hb
      exact upper_transfer hhi hab (hpu a ha)

private lemma normalized_below (M : ℝ → ℕ) :
    IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) (normalized M) := by
  apply isBoundedUnder_of_eventually_ge (a := 0)
  filter_upwards [small_tolerances] with ε ht
  exact div_nonneg (mul_nonneg ht.1.le (Nat.cast_nonneg _)) (log_positive ht.1 ht.2.1).le

/-- Even when the coefficient oscillates, both counts have the same
lower and upper limiting coefficients. Only an upper bound is needed. -/
theorem cold_extrema_of_counts
    (hlo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε ≤ N ε)
    (hhi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), N ε ≤ P (ε - ε ^ 2))
    (hb : ∃ B : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * (N ε : ℝ) / Real.log (1 / ε) ≤ B) :
    liminf (fun ε : ℝ ↦ ε * (N ε : ℝ) / Real.log (1 / ε)) (𝓝[>] 0) =
      liminf (fun ε : ℝ ↦ ε * (P ε : ℝ) / Real.log (1 / ε)) (𝓝[>] 0) ∧
    limsup (fun ε : ℝ ↦ ε * (N ε : ℝ) / Real.log (1 / ε)) (𝓝[>] 0) =
      limsup (fun ε : ℝ ↦ ε * (P ε : ℝ) / Real.log (1 / ε)) (𝓝[>] 0) := by
  change liminf (normalized N) _ = liminf (normalized P) _ ∧
    limsup (normalized N) _ = limsup (normalized P) _
  obtain ⟨B, hB⟩ := hb
  have hu : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (normalized N) :=
    isBoundedUnder_of_eventually_le hB
  have hu' : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (normalized P) := by
    apply isBoundedUnder_of_eventually_le (a := B)
    filter_upwards [normalized_le hlo, hB] with ε h₁ h₂ using h₁.trans h₂
  have hl := normalized_below N
  have hl' := normalized_below P
  constructor
  · apply le_antisymm _ (liminf_le_liminf (normalized_le hlo) hl' hu.isCoboundedUnder_ge)
    apply (le_liminf_iff hu'.isCoboundedUnder_ge hl').mpr
    intro a ha
    obtain ⟨b, hab, hb⟩ := exists_between ha
    exact lower_transfer hhi hab ((le_liminf_iff hu.isCoboundedUnder_ge hl).mp le_rfl b hb)
  · apply le_antisymm _ (limsup_le_limsup (normalized_le hlo) hl'.isCoboundedUnder_le hu)
    apply (limsup_le_iff hl.isCoboundedUnder_le hu).mpr
    intro b hb
    obtain ⟨a, ha, hab⟩ := exists_between hb
    exact upper_transfer hhi hab ((limsup_le_iff hl'.isCoboundedUnder_le hu').mp le_rfl a ha)

end ULA.Convex
