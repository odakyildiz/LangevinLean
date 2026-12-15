import UnadjustedLangevin.Convex.ColdUnbounded

set_option linter.style.header false

/-! # Choosing a Gaussian scale to realize a prescribed iteration count

Holding the distance of the starting point from the center at ε/2, we choose
the relative step and radius so that both endpoint errors equal ε. For every
shorter budget and every admissible step, the mean error is strictly larger
and the standard deviation error is at least as large.
-/

noncomputable section

open Set

namespace ULA.Convex

private theorem realization_root {N : ℕ} (hN : N ≠ 0) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      let q := (1 - u) ^ N
      let s := Real.sqrt (1 - u / 2)
      s - Real.sqrt (1 - q ^ 2) = (1 - s) * Real.sqrt (1 - q ^ 2 / 4) := by
  let f (u : ℝ) := Real.sqrt (1 - u / 2) - Real.sqrt (1 - ((1 - u) ^ N) ^ 2) -
    (1 - Real.sqrt (1 - u / 2)) * Real.sqrt (1 - ((1 - u) ^ N) ^ 2 / 4)
  have hcont : Continuous f := by unfold f; fun_prop
  have h₀ : 0 < f 0 := by simp [f]
  have h₁ : f 1 < 0 := by
    have hlt : Real.sqrt (1 - 1 / 2) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by norm_num)
    simp only [f, sub_self, zero_pow hN, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero,
      Real.sqrt_one, mul_one]
    linarith
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
    (show 0 ∈ Icc (f 1) (f 0) from ⟨h₁.le, h₀.le⟩)
  exact ⟨u, lt_of_le_of_ne hu.1 (fun h ↦ h₀.ne (he.symm.trans (congrArg f h.symm))),
    lt_of_le_of_ne hu.2 (fun h ↦ h₁.ne ((congrArg f h.symm).trans he)), sub_eq_zero.mp he⟩

private theorem realization_scale {ε u q : ℝ} (he : 0 < ε) (hu : 0 < u)
    (hu₁ : u < 1) (hq : q ^ 2 ≤ 1)
    (hroot : Real.sqrt (1 - u / 2) - Real.sqrt (1 - q ^ 2) =
      (1 - Real.sqrt (1 - u / 2)) * Real.sqrt (1 - q ^ 2 / 4)) :
    ∃ b : ℝ, 0 < b ∧ 2 * (1 - (b / (b + ε)) ^ 2) = u ∧
      Real.sqrt (1 - q ^ 2) ≤ Real.sqrt (1 - u / 2) ∧
      q ^ 2 * (ε / 2) ^ 2 +
        b ^ 2 * (Real.sqrt (1 - q ^ 2) * (Real.sqrt (1 - u / 2))⁻¹ - 1) ^ 2 = ε ^ 2 := by
  let s := Real.sqrt (1 - u / 2)
  let r := Real.sqrt (1 - q ^ 2)
  let b := ε * s / (1 - s)
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs₁ : s < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have hs' := sub_pos.mpr hs₁
  have hb : 0 < b := by unfold b; positivity
  have hrat : b / (b + ε) = s := by
    apply (div_eq_iff (by positivity)).mpr
    unfold b
    field_simp
    ring
  have hrs : r ≤ s := sub_nonneg.mp (le_trans (by positivity) hroot.ge)
  refine ⟨b, hb, ?_, hrs, ?_⟩
  · rw [hrat, show s ^ 2 = 1 - u / 2 from Real.sq_sqrt (by linarith)]
    ring
  · have herr : b * (r * s⁻¹ - 1) = -ε * Real.sqrt (1 - q ^ 2 / 4) := by
      calc
        _ = -ε * (s - r) / (1 - s) := by unfold b; field_simp; ring
        _ = _ := by
          rw [show s - r = (1 - s) * Real.sqrt (1 - q ^ 2 / 4) from hroot]
          field_simp
    change q ^ 2 * (ε / 2) ^ 2 + b ^ 2 * (r * s⁻¹ - 1) ^ 2 = _
    rw [← mul_pow b, herr, mul_pow, Real.sq_sqrt (by linarith)]
    ring

private theorem realization_earlier {ε b u v : ℝ} {M N : ℕ}
    (he : 0 < ε) (hu : 0 < u) (hu₁ : u < 1) (hv : v ≤ u) (hm : M < N)
    (hr : Real.sqrt (1 - ((1 - u) ^ N) ^ 2) ≤ Real.sqrt (1 - u / 2)) :
    let q := (1 - u) ^ N
    let p := (1 - v) ^ M
    q ^ 2 * (ε / 2) ^ 2 + b ^ 2 * (Real.sqrt (1 - q ^ 2) * (Real.sqrt (1 - u / 2))⁻¹ - 1) ^ 2 <
      p ^ 2 * (ε / 2) ^ 2 +
        b ^ 2 * (Real.sqrt (1 - p ^ 2) * (Real.sqrt (1 - v / 2))⁻¹ - 1) ^ 2 := by
  intro q p
  have hz := sub_pos.mpr hu₁
  have hqp : q < p := calc
    _ ≤ (1 - u) ^ (M + 1) := pow_le_pow_of_le_one hz.le (by linarith) hm
    _ < (1 - u) ^ M := by
      rw [pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos hz _) (by linarith)
    _ ≤ p := pow_le_pow_left₀ hz.le (by linarith) _
  have hsq : q ^ 2 < p ^ 2 := pow_lt_pow_left₀ hqp (pow_nonneg hz.le _) (by decide)
  have hs : 0 < Real.sqrt (1 - u / 2) := Real.sqrt_pos.mpr (by linarith)
  have hratio : Real.sqrt (1 - p ^ 2) / Real.sqrt (1 - v / 2) ≤
      Real.sqrt (1 - q ^ 2) / Real.sqrt (1 - u / 2) :=
    div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith only [hsq])) hs
      (Real.sqrt_le_sqrt (by linarith only [hv]))
  apply add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hsq (by positivity))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← neg_sq, ← neg_sq (_ - 1)]
  exact pow_le_pow_left₀ (neg_nonneg.mpr (sub_nonpos.mpr ((div_le_one hs).mpr hr)))
    (neg_le_neg (by linarith only [hratio])) 2


/-- Given the tolerance and a desired least feasible count, choose a target
radius b for which that count is attainable while every earlier count fails.
The starting point is always at distance ε/2 from the target center. -/
theorem cold_realization_scalar {ε : ℝ} (he : 0 < ε) (N : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ M : ℕ, M ≤ N → (N ≤ M ↔
      ∃ u : ℝ, 0 < u ∧ u ≤ 2 * (1 - (b / (b + ε)) ^ 2) ∧
        let q := (1 - u) ^ M
        let t := (Real.sqrt (1 - u / 2))⁻¹
        q ^ 2 * (ε / 2) ^ 2 + b ^ 2 * (Real.sqrt (1 - q ^ 2) * t - 1) ^ 2 ≤ ε ^ 2) := by
  by_cases hN : N = 0
  · subst N
    refine ⟨ε / 2, by positivity, fun M hM ↦ ⟨fun _ ↦ ⟨1, zero_lt_one, ?_, ?_⟩, fun _ ↦
      Nat.zero_le M⟩⟩
    · rw [show ε / 2 / (ε / 2 + ε) = 1 / 3 by field_simp; ring]
      norm_num
    · simp only [Nat.eq_zero_of_le_zero hM, pow_zero, one_pow, sub_self, Real.sqrt_zero,
        zero_mul, zero_sub, neg_sq, mul_one, one_mul]
      nlinarith only [sq_nonneg ε]
  obtain ⟨u, hu, hu₁, hroot⟩ := realization_root hN
  have hq : ((1 - u) ^ N) ^ 2 ≤ 1 :=
    pow_le_one₀ (pow_nonneg (sub_nonneg.mpr hu₁.le) _)
      (pow_le_one₀ (sub_nonneg.mpr hu₁.le) (sub_le_self _ hu.le))
  obtain ⟨b, hb, hcap, hr, heq⟩ := realization_scale he hu hu₁ hq hroot
  refine ⟨b, hb, fun M hM ↦ ⟨?_, ?_⟩⟩
  · intro hNM
    have heqM := le_antisymm hM hNM
    subst M
    exact ⟨u, hu, hcap.ge, heq.le⟩
  · rintro ⟨v, _, hv, hacc⟩
    by_contra! hm
    have hlt := realization_earlier (b := b) he hu hu₁ (hv.trans hcap.le) hm hr
    exact (heq.ge.trans_lt hlt).not_ge hacc

end ULA.Convex
