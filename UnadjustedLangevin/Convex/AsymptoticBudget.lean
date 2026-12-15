import UnadjustedLangevin.Convex.ColdA1

set_option linter.style.header false

/-! # The same coefficient controls the optimal error under a fixed budget -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ULA.Convex

private lemma count_at_budget {a c : ℝ} {M : ℝ → ℕ}
    (h : Tendsto (fun ε : ℝ ↦ ε * (M ε : ℝ) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 a))
    (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (M (c * (Real.log n / n)) : ℝ) / n) atTop (𝓝 (a / c)) := by
  let e (n : ℕ) := c * (Real.log n / n)
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop := Real.tendsto_log_atTop.comp ht
  have hr : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have he : Tendsto e atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [mul_zero, e, Function.comp_def] using (hr.comp ht).const_mul c
    filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n hn
    exact mul_pos hc (div_pos (Real.log_pos hn) (zero_lt_one.trans hn))
  have hratio : Tendsto (fun n : ℕ ↦ Real.log (1 / e n) / Real.log n) atTop (𝓝 1) := by
    have haux := ((hl.const_div_atTop (Real.log c)).add (hr.comp hl)).const_sub 1
    simp only [add_zero, sub_zero, Function.comp_def] at haux
    apply haux.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n hn
    have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
    have hln := Real.log_pos hn
    unfold e
    rw [one_div, Real.log_inv, Real.log_mul hc.ne' (by positivity),
      Real.log_div hln.ne' hn₀.ne']
    field_simp
    ring
  have ha := ((h.comp he).mul hratio).div_const c
  rw [mul_one] at ha
  apply ha.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 1),
    (he.mono_right nhdsWithin_le_nhds).eventually_lt_const zero_lt_one,
    he.eventually self_mem_nhdsWithin] with n hn he₁ he₀
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hln := Real.log_pos hn
  have hle := Real.log_pos ((one_lt_div (show 0 < e n from he₀)).mpr he₁)
  simp only [Function.comp_def]
  rw [← mul_div_assoc, div_mul_cancel₀ _ hle.ne']
  unfold e
  field_simp

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- For a fixed target and starting point, the sharp count coefficient also
gives the sharp coefficient of the best tail error under iteration budget n. -/
theorem A1.ula_budget_limit {U : E → ℝ} (hu : A1 U) (x : E) {a : ℝ}
    (h : HasColdCoefficient U x a) :
    Tendsto (fun n : ℕ ↦ n * (coldUlaOptimalError U x n).toReal / Real.log n) atTop (𝓝 a) := by
  have ha := hu.cold_coefficient_pos x h
  obtain ⟨hm, _, _, C, _, _, _, _, _, _, he⟩ := hu.cold_matching x
  have hf (n : ℕ) : coldUlaOptimalError U x n ≠ ⊤ := by
    obtain ⟨_, _, hb, hu⟩ := he n
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb.trans hu)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨c, hbc, hc⟩ := exists_between (max_lt hb ha)
    obtain ⟨hbc, hc₀⟩ := max_lt_iff.mp hbc
    have ht := count_at_budget h hc₀
    filter_upwards [eventually_gt_atTop 1, ht.eventually_const_lt ((one_lt_div hc₀).mpr hc)]
      with n hn hlarge
    have hn' : 1 < (n : ℝ) := Nat.one_lt_cast.mpr hn
    have hn₀ := zero_lt_one.trans hn'
    have hl := Real.log_pos hn'
    let ε := c * (Real.log n / n)
    have hp : 0 < ε := mul_pos hc₀ (div_pos hl hn₀)
    have hlt : n < coldUlaOptimalCount U x ε :=
      Nat.cast_lt (α := ℝ) |>.mp ((one_lt_div hn₀).mp hlarge)
    have hlow : ENNReal.ofReal ε ≤ coldUlaOptimalError U x n := by
      refine le_iInf₂ (fun t ht ↦ ?_)
      by_contra! hbad
      apply hlt.not_ge
      apply (hm ε hp).2
      exact ⟨t, ht, fun m hm ↦ (le_iSup₂ (f := fun k _ ↦
        wasserstein2 ((ulaLawStep U t)^[k] (Measure.dirac x)) (gibbsMeasure U)) m hm).trans
        hbad.le⟩
    have hu := (ENNReal.ofReal_le_iff_le_toReal (hf n)).mp hlow
    unfold ε at hu
    field_simp at hu
    apply hbc.trans_le
    rw [le_div_iff₀ hl]
    linarith only [hu]
  · intro b hb
    obtain ⟨c, hc, hcb⟩ := exists_between hb
    have hc₀ := ha.trans hc
    have ht := count_at_budget h hc₀
    filter_upwards [eventually_gt_atTop 1, ht.eventually_lt_const ((div_lt_one hc₀).mpr hc)]
      with n hn hsmall
    have hn' : 1 < (n : ℝ) := Nat.one_lt_cast.mpr hn
    have hn₀ := zero_lt_one.trans hn'
    have hl := Real.log_pos hn'
    let ε := c * (Real.log n / n)
    have hp : 0 < ε := mul_pos hc₀ (div_pos hl hn₀)
    have hlt : coldUlaOptimalCount U x ε < n :=
      Nat.cast_lt (α := ℝ) |>.mp ((div_lt_one hn₀).mp hsmall)
    obtain ⟨t, ht, hgood⟩ := (hm ε hp).1
    have hhi : coldUlaOptimalError U x n ≤ ENNReal.ofReal ε :=
      (coldUlaOptimalError_le U x n ht).trans (iSup₂_le fun m hm ↦ hgood m (hlt.le.trans hm))
    have hu := (ENNReal.le_ofReal_iff_toReal_le (hf n) hp.le).mp hhi
    unfold ε at hu
    field_simp at hu
    apply lt_of_le_of_lt _ hcb
    rw [div_le_iff₀ hl]
    linarith only [hu]

end ULA.Convex
