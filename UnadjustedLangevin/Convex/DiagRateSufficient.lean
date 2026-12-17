import UnadjustedLangevin.Convex.DiagRateUpper

set_option linter.style.header false

/-! # Finite, explicit counts with the leading Gaussian coefficient -/

noncomputable section

open Filter
open scoped Topology

namespace ULA.Convex.Diagonal

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {α : Fin d → ℝ} {h δ ε K : ℝ}

private lemma inflation_upper {a : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hd : δ ≤ 1) (hs : a * h ≤ δ / 2) :
    (((Real.sqrt (1 - a * h / 2))⁻¹ - 1) * (Real.sqrt a)⁻¹) ^ 2 ≤
      ((1 + δ / 2) * h / 4) ^ 2 * a := by
  let t := a * h
  let s := Real.sqrt (1 - t / 2)
  have ht : 0 < t := mul_pos ha hh
  have ht' : t ≤ 1 / 2 := hs.trans (by linarith)
  have hp : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hsq : s ^ 2 = 1 - t / 2 := Real.sq_sqrt (by linarith)
  have hm : 4 * (1 - s) * s ≤ t := by
    nlinarith only [hsq, sq_nonneg (1 - s)]
  have hf : 1 ≤ (1 + t) * s ^ 2 := by
    rw [hsq]
    nlinarith only [ht, ht']
  have hl : 1 ≤ s⁻¹ := by
    rw [← one_div]
    exact (one_le_div hp).mpr (Real.sqrt_le_one.mpr (sub_le_self _ (by positivity)))
  have hv : 4 * (s⁻¹ - 1) ≤ (1 + δ / 2) * t := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hp)).mp
    calc
      _ = 4 * (1 - s) * s := by field_simp
      _ ≤ t := hm
      _ ≤ (1 + t) * t * s ^ 2 := by
        linarith only [mul_le_mul_of_nonneg_left hf ht.le]
      _ ≤ _ := by gcongr
  have hu := pow_le_pow_left₀ (show 0 ≤ 4 * (s⁻¹ - 1) from
    mul_nonneg (by norm_num) (sub_nonneg.mpr hl)) hv 2
  rw [mul_pow (_ - 1), inv_pow, Real.sq_sqrt ha.le, ← div_eq_mul_inv, div_le_iff₀ ha]
  unfold s t at hu
  linarith only [hu]

theorem bias_upper (ha : ∀ i, 0 < α i) (hh : 0 < h) (hd : 0 < δ)
    (hd₁ : δ ≤ 1) (hs : ∀ i, α i * h ≤ δ / 2) :
    bias α h ≤ (1 + δ / 2) * slope α * h := by
  refine Real.sqrt_le_iff.mpr ⟨by unfold slope; positivity, ?_⟩
  have hn : 0 ≤ ∑ i, α i := Finset.sum_nonneg fun i _ ↦ (ha i).le
  unfold slope
  rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hn,
    show (1 + δ / 2) ^ 2 * ((∑ i, α i) / 4 ^ 2) * h ^ 2 =
      ((1 + δ / 2) * h / 4) ^ 2 * (∑ i, α i) by ring, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ inflation_upper (ha i) hh hd₁ (hs i)

variable [NeZero d]

theorem radius_pos (ha : ∀ i, 0 < α i) (c x : E) : 0 < radius α c x := by
  apply Real.sqrt_pos.mpr
  exact Finset.sum_pos (fun i _ ↦ by have := ha i; positivity) Finset.univ_nonempty

private lemma transient_bound {r V : ℝ} (hr : 0 < r) (hV : 0 < V) (hh : 0 < h)
    (hd : 0 < δ) (he : 0 < ε) (hk : Real.log (4 * V / δ) ≤ K) (n : ℕ)
    (hn : ⌈(Real.log (1 / ε) + K) / (r * h)⌉₊ ≤ n) :
    V * Real.exp (-(r * h * n)) ≤ δ * ε / 4 := by
  have ht := (div_le_iff₀ (mul_pos hr hh)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
  rw [← le_div_iff₀' hV, ← Real.le_log_iff_exp_le (by positivity)]
  rw [Real.log_div (by positivity) hV.ne', Real.log_div (by positivity) (by norm_num),
    Real.log_mul hd.ne' he.ne']
  rw [one_div, Real.log_inv] at ht
  rw [Real.log_div (by positivity) hd.ne', Real.log_mul (by norm_num) hV.ne'] at hk
  linarith only [ht, hk]

/-- A single fixed step with a relative slack δ suffices for every n after
the stated count. The step restriction is checked directly coordinatewise. -/
theorem sufficient (ha : ∀ i, 0 < α i) (c x : E) (he : 0 < ε) (hd : 0 < δ)
    (hd₁ : δ ≤ 1) (hk : Real.log (4 * radius α c x / δ) ≤ K)
    (hstep : h = ε / (slope α * (1 + δ))) (hs : ∀ i, α i * h ≤ δ / 2) :
    ∀ n : ℕ, ⌈(Real.log (1 / ε) + K) / (rate α c x * h)⌉₊ ≤ n →
      error α c x h n ≤ ε := by
  intro n hn
  have hb := slope_pos ha
  have hh : 0 < h := by rw [hstep]; positivity
  have hcap : ∀ i, α i * h ≤ 1 := fun i ↦ (hs i).trans (by linarith)
  have hsum := error_sq_upper ha c x hh hcap n
  have ht := transient_bound (rate_pos ha c x) (radius_pos ha c x) hh hd he hk n hn
  have hδ := bias_upper ha hh hd hd₁ hs
  have hc : ε = slope α * (1 + δ) * h := by rw [hstep, mul_div_cancel₀ _ (by positivity)]
  have hbias : bias α h + δ * ε / 4 ≤ ε := by
    apply (mul_le_mul_iff_right₀ (show 0 < 1 + δ by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_left hδ (show 0 ≤ 1 + δ by positivity),
      congrArg (fun u : ℝ ↦ (1 + δ / 2) * u) hc,
      mul_le_mul_of_nonneg_right hd₁ (mul_pos hd he).le]
  have hv := (add_le_add (le_refl (bias α h)) ht).trans hbias
  have h₀ : 0 ≤ bias α h := Real.sqrt_nonneg _
  have h₁ : 0 ≤ radius α c x := (radius_pos ha c x).le
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) he.le).mp
  have hx := pow_le_pow_left₀ (by positivity) hv 2
  have hp := mul_nonneg h₀ (mul_nonneg h₁ (Real.exp_pos (-(rate α c x * h * n))).le)
  refine hsum.trans ?_
  linarith only [hx, hp]

end ULA.Convex.Diagonal
