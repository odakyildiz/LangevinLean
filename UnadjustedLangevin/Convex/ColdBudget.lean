import UnadjustedLangevin.Convex.ColdEnvelope

set_option linter.style.header false

/-! # Optimal persistent error for a prescribed gradient budget

Fix the potential and the initial point. Optimize over every positive constant
step, including those outside the small-step range. A single step chosen from
the budget gives the matching upper bound at all future iterates.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Infimum of the persistent absolute W₂ errors attained using one positive
step for the entire chain. No attainment of this infimum is assumed. -/
def coldUlaOptimalError (U : E → ℝ) (x : E) (N : ℕ) : ℝ≥0∞ :=
  ⨅ h : ℝ, ⨅ _ : 0 < h, coldUlaTailError U x h N

theorem coldUlaOptimalError_le (U : E → ℝ) (x : E) (N : ℕ) {h : ℝ} (hh : 0 < h) :
    coldUlaOptimalError U x N ≤ coldUlaTailError U x h N :=
  iInf_le_of_le h (iInf_le_of_le hh le_rfl)

private theorem log_budget_bounds {n : ℝ} (hn : 0 ≤ n) :
    0 < Real.log (n + 2) / (n + 1) ∧ Real.log (n + 2) / (n + 1) ≤ 1 := by
  refine ⟨div_pos (Real.log_pos (by linarith)) (by positivity), ?_⟩
  apply (div_le_one (by positivity)).2
  linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < n + 2)]

-- The tangent inequality for exp yields a lower bound without optimizing a
-- transcendental function, including at the zero budget.
private theorem log_budget_lower {n R h : ℝ} (hn : 0 ≤ n) (hR : 0 < R) (hh : 0 < h) :
    Real.log (n + 2) / (n + 1) ≤ (R + 2) * (h + Real.exp (-(R * n * h))) := by
  have ht := Real.add_one_le_exp (Real.log (n + 2) + -(R * n * h))
  rw [Real.exp_add, Real.exp_log (by positivity)] at ht
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ R * n * h + (n + 2) * Real.exp (-(R * n * h)) := by linarith only [ht]
    _ ≤ (R + 2) * (n + 1) * h + ((R + 2) * (n + 1)) * Real.exp (-(R * n * h)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by nlinarith only [hn, hR]) hh.le
      · exact mul_le_mul_of_nonneg_right (by nlinarith only [hn, hR]) (Real.exp_pos _).le
    _ = _ := by ring

private theorem log_budget_upper {n r H : ℝ} (hn : 0 ≤ n) (hr : 0 < r) (hH : 0 < H) :
    let q := Real.log (n + 2) / (n + 1)
    let h := min H (q / r)
    h + Real.exp (-(r * n * h)) ≤
      (1 / r + (Real.exp 1 + 1 + 1 / (r * H)) / Real.log 2) * q := by
  intro q h
  have hq : q ≤ 1 := (log_budget_bounds hn).2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B := Real.exp 1 + 1 + 1 / (r * H)
  have hB : 0 < B := by unfold B; positivity
  have hexp : Real.exp (-(r * n * h)) ≤ B / (n + 1) := by
    rcases le_total H (q / r) with he | he
    · rw [show h = H from min_eq_left he, Real.exp_neg, ← one_div]
      refine (one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp _)).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hm : 1 + 1 / (r * H) ≤ B := by
        unfold B
        linarith only [Real.exp_pos 1]
      apply le_trans _ (mul_le_mul_of_nonneg_right hm (by positivity))
      have heq : 1 / (r * H) * (r * n * H) = n := by field_simp
      linarith only [heq, show 0 ≤ r * n * H by positivity, show 0 ≤ 1 / (r * H) by positivity]
    · have heq : -(r * n * h) = q - Real.log (n + 2) := by
        rw [show h = q / r from min_eq_right he]
        have hq' : q * (n + 1) = Real.log (n + 2) :=
          div_mul_cancel₀ _ (by positivity : n + 1 ≠ 0)
        rw [← hq']
        field_simp
        ring
      rw [heq, Real.exp_sub, Real.exp_log (by positivity)]
      refine div_le_div₀ hB.le ?_ (by positivity) (by linarith)
      exact (Real.exp_le_exp.mpr hq).trans (by
        unfold B
        linarith only [show 0 ≤ 1 / (r * H) by positivity])
  rw [add_mul]
  apply add_le_add
  · rw [one_div, inv_mul_eq_div]
    exact min_le_right _ _
  · apply hexp.trans
    calc
      B / (n + 1) = B / Real.log 2 * (Real.log 2 / (n + 1)) := by field_simp
      _ ≤ B / Real.log 2 * q := by
        unfold q
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (Real.log_le_log (by norm_num) (by linarith)) (by positivity)) (by positivity)

variable [Nonempty ι]

/-- For every cold start and every budget N, the best persistent absolute W₂
error is of order log(N+2)/(N+1). The lower bound allows arbitrary positive
constant steps. The displayed step witnesses the upper bound. -/
theorem convex_gibbs_ula_cold_budget (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (x : E) :
    ∃ c C r H : ℝ, 0 < c ∧ 0 < C ∧ 0 < r ∧ 0 < H ∧ ∀ N : ℕ,
      let q := Real.log ((N : ℝ) + 2) / ((N : ℝ) + 1)
      let h := min H (q / r)
      0 < h ∧ ENNReal.ofReal (c * q) ≤ coldUlaOptimalError U x N ∧
        coldUlaOptimalError U x N ≤ coldUlaTailError U x h N ∧
        coldUlaTailError U x h N ≤ ENNReal.ofReal (C * q) := by
  obtain ⟨a, A, r, R, H, ha, hA, hr, hR, hH, henv⟩ :=
    convex_gibbs_ula_cold_envelope U L hL hconv hU hLip hZ x
  obtain ⟨D, hD, hcap⟩ := convex_gibbs_ula_cold_step_limit U L hL hconv hU hLip hZ x
  let c := min (a / (R + 2)) (min 1 (H / D))
  let C := A * (1 / r + (Real.exp 1 + 1 + 1 / (r * H)) / Real.log 2)
  have hc : 0 < c := by unfold c; positivity
  have hC : 0 < C := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold C
    positivity
  refine ⟨c, C, r, H, hc, hC, hr, hH, ?_⟩
  intro N q h
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  obtain ⟨hq, hq₁⟩ := log_budget_bounds hn
  have hh : 0 < h := lt_min hH (div_pos hq hr)
  refine ⟨hh, ?_, coldUlaOptimalError_le U x N hh, ?_⟩
  · refine le_iInf fun s ↦ le_iInf fun hs ↦ ?_
    rcases le_or_gt s H with hsH | hsH
    · apply le_trans _ (henv s hs hsH N).1
      apply ENNReal.ofReal_le_ofReal
      have hc' : c * (R + 2) ≤ a := (le_div_iff₀ (by positivity : 0 < R + 2)).mp
        (min_le_left _ _)
      apply (mul_le_mul_of_nonneg_left (log_budget_lower hn hR hs) hc.le).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc' (by positivity)
    · have hc₁ : c ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have hcH : D * c ≤ H := by
        rw [mul_comm]
        exact (le_div_iff₀ hD).mp ((min_le_right _ _).trans (min_le_right _ _))
      apply (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hc.le hq₁)).trans
      by_contra! hlt
      have hs' := hcap c hc hc₁ s hs N (fun n hn ↦ (le_iSup₂_of_le n hn le_rfl).trans hlt.le)
      exact hsH.not_ge (hs'.trans hcH)
  · apply (henv h hh (min_le_left _ _) N).2.trans
    apply ENNReal.ofReal_le_ofReal
    unfold C
    rw [mul_assoc A]
    exact mul_le_mul_of_nonneg_left (log_budget_upper hn hr hH) hA.le

private theorem log_budget_precision {K δ n : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (hn : 0 ≤ n)
    (hn' : Real.exp (4 * max (Real.log K + 2 * Real.log 2) (Real.log (1 / δ))) ≤ n) :
    let ε := K * (Real.log (n + 2) / (n + 1))
    ε ≤ δ ∧ Real.log (n + 2) / 4 ≤ Real.log (1 / ε) := by
  intro ε
  have ht : 0 < Real.log (n + 2) := Real.log_pos (by linarith)
  have hε : 0 < ε := mul_pos hK (log_budget_bounds hn).1
  have hbig := Real.log_le_log (Real.exp_pos _) (hn'.trans
    (show n ≤ n + 2 by linarith))
  rw [Real.log_exp] at hbig
  have hmax := (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    (show max (Real.log K + 2 * Real.log 2) (Real.log (1 / δ)) * 4 ≤ Real.log (n + 2)
      by linarith only [hbig])
  obtain ⟨hK', hδ'⟩ := max_le_iff.mp hmax
  have hl := Real.log_le_sub_one_of_pos (half_pos ht)
  rw [Real.log_div ht.ne' (by norm_num)] at hl
  have hn₁ := Real.log_le_log (by positivity : 0 < n + 2)
    (show n + 2 ≤ 2 * (n + 1) by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at hn₁
  have he : Real.log (n + 2) / 4 ≤ Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]
    unfold ε
    rw [Real.log_mul hK.ne' (by positivity), Real.log_div ht.ne' (by positivity)]
    linarith only [hl, hn₁, hK']
  refine ⟨?_, he⟩
  have h := hδ'.trans he
  rw [one_div, one_div, Real.log_inv, Real.log_inv, neg_le_neg_iff] at h
  exact (Real.log_le_log_iff hε hδ).mp h

/-- The step scale is necessary too. For any fixed accuracy multiplier K,
every constant step attaining the optimal error order at budget N must lie
between two positive multiples of log(N+2)/(N+1) for all large N. -/
theorem convex_gibbs_ula_cold_budget_step (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (x : E)
    {K : ℝ} (hK : 0 < K) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ h : ℝ, 0 < h →
      let q := Real.log ((N : ℝ) + 2) / ((N : ℝ) + 1)
      coldUlaTailError U x h N ≤ ENNReal.ofReal (K * q) → a * q ≤ h ∧ h ≤ b * q := by
  obtain ⟨D, hD, hcap⟩ := convex_gibbs_ula_cold_step_limit U L hL hconv hU hLip hZ x
  obtain ⟨c, δ, hc, hδ, hδ₁, htime⟩ := convex_gibbs_ula_cold_time U L hL hconv hU hLip hZ x
  let B := Real.exp (4 * max (Real.log K + 2 * Real.log 2) (Real.log (1 / δ)))
  refine ⟨c / 4, D * K, by positivity, by positivity, ⌈B⌉₊, ?_⟩
  intro N hN h hh q herr
  have hlarge : B ≤ (N : ℝ) := (Nat.le_ceil B).trans (Nat.cast_le.mpr hN)
  obtain ⟨hε₀, hlog⟩ := log_budget_precision hK hδ (Nat.cast_nonneg N) hlarge
  have hε : 0 < K * q := mul_pos hK (log_budget_bounds (Nat.cast_nonneg N)).1
  have hacc (n : ℕ) (hn : N ≤ n) :
      wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        ENNReal.ofReal (K * q) :=
    (le_iSup₂_of_le n hn le_rfl).trans herr
  constructor
  · have ht := htime _ hε hε₀ h hh N hacc
    unfold q at ht ⊢
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hc, hh, ht, mul_le_mul_of_nonneg_left hlog hc.le]
  · rw [mul_assoc]
    exact hcap _ hε (hε₀.trans hδ₁) h hh N hacc

end ULA.Convex
