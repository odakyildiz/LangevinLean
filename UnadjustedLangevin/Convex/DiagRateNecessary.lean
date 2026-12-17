import UnadjustedLangevin.Convex.DiagRateData

set_option linter.style.header false

/-! # Step and transient restrictions for arbitrary diagonal Gaussians -/

noncomputable section

open Filter
open scoped Topology

namespace ULA.Convex.Diagonal

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {α : Fin d → ℝ} {c x : EuclideanSpace ℝ (Fin d)} {h ε : ℝ} {N : ℕ}

/-- The limiting error is the bias whenever all coordinate steps are
in the stability interval. -/
theorem error_tendsto (ha : ∀ i, 0 < α i) (c x : E) (hh : 0 < h)
    (hs : ∀ i, α i * h < 2) :
    Tendsto (error α c x h) atTop (𝓝 (bias α h)) := by
  unfold error bias
  apply Tendsto.sqrt
  apply tendsto_finsetSum
  intro i _
  have hq := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (r := 1 - α i * h) (abs_lt.mpr ⟨by linarith only [hs i], sub_lt_self _ (mul_pos (ha i) hh)⟩)
  have hμ := (hq.mul_const (x i - c i)).pow 2
  have hv := (((((tendsto_const_nhds (x := (1 : ℝ))).sub (hq.pow 2)).sqrt.mul_const
    (Real.sqrt (1 - α i * h / 2))⁻¹).sub_const 1).mul_const (Real.sqrt (α i))⁻¹).pow 2
  simpa only [zero_mul, zero_pow (by decide : 2 ≠ 0), sub_zero,
    Real.sqrt_one, one_mul, zero_add] using hμ.add hv

private lemma inflation_lower {a : ℝ} (ha : 0 < a) (hh : 0 < h) (hs : a * h < 2) :
    (h / 4) ^ 2 * a ≤ (((Real.sqrt (1 - a * h / 2))⁻¹ - 1) * (Real.sqrt a)⁻¹) ^ 2 := by
  let s := Real.sqrt (1 - a * h / 2)
  have hp : 0 < s := Real.sqrt_pos.mpr (by linarith only [hs])
  have hsq : s ^ 2 = 1 - a * h / 2 := Real.sq_sqrt (by linarith only [hs])
  have hrec : 2 ≤ s + s⁻¹ := by
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [add_mul, inv_mul_cancel₀ hp.ne']
    nlinarith only [sq_nonneg (s - 1)]
  have hl : a * h ≤ 4 * (s⁻¹ - 1) := by
    nlinarith only [hsq, hrec, sq_nonneg (s - 1)]
  have hu := pow_le_pow_left₀ (mul_pos ha hh).le hl 2
  rw [mul_pow (_ - 1), inv_pow, Real.sq_sqrt ha.le, ← div_eq_mul_inv, le_div_iff₀ ha]
  unfold s at hu
  linarith only [hu]

/-- The limiting inflation is never smaller than its linearization. -/
theorem bias_lower (ha : ∀ i, 0 < α i) (hh : 0 < h) (hs : ∀ i, α i * h < 2) :
    slope α * h ≤ bias α h := by
  have hn : 0 ≤ ∑ i, α i := Finset.sum_nonneg fun i _ ↦ (ha i).le
  apply Real.le_sqrt_of_sq_le
  unfold slope
  rw [mul_pow, div_pow, Real.sq_sqrt hn,
    show (∑ i, α i) / 4 ^ 2 * h ^ 2 = (h / 4) ^ 2 * (∑ i, α i) by ring, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ inflation_lower (ha i) hh (hs i)

variable [NeZero d]

theorem slope_pos (ha : ∀ i, 0 < α i) : 0 < slope α :=
  div_pos (Real.sqrt_pos.mpr (Finset.sum_pos (fun i _ ↦ ha i)
    Finset.univ_nonempty)) (by norm_num)

theorem rate_pos (ha : ∀ i, 0 < α i) (c x : E) : 0 < rate α c x := by
  refine (Finset.lt_inf'_iff _).mpr fun i _ ↦ ?_
  unfold speed
  split <;> have := ha i <;> positivity

theorem slowest (α : Fin d → ℝ) (c x : E) :
    ∃ i, rate α c x = speed (α i) (x i - c i) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i ↦ speed (α i) (x i - c i))
  exact ⟨i, hi⟩

omit [NeZero d] in
/-- Any persistent scalar error bound controls the step and both types of
coordinate transient. -/
theorem necessary (ha : ∀ i, 0 < α i) (hh : 0 < h) (hs : ∀ i, α i * h ≤ 1)
    (he : 0 < ε) (hacc : ∀ n ≥ N, error α c x h n ≤ ε) :
    slope α * h ≤ ε ∧ ∀ i, (1 - α i * h) ^ N * |x i - c i| ≤ ε ∧
      (1 - α i * h) ^ (2 * N) ≤ 4 * ε * Real.sqrt (α i) := by
  have hs' : ∀ i, α i * h < 2 := fun i ↦ lt_of_le_of_lt (hs i) (by norm_num)
  have hl : bias α h ≤ ε :=
    le_of_tendsto (error_tendsto ha c x hh hs') (eventually_atTop.2 ⟨N, hacc⟩)
  refine ⟨(bias_lower ha hh hs').trans hl, ?_⟩
  intro i
  let a := α i
  let q := (1 - a * h) ^ N
  let r := Real.sqrt (1 - q ^ 2)
  let t := (Real.sqrt (1 - a * h / 2))⁻¹
  let w := Real.sqrt a
  have ha' : 0 < a := ha i
  have hw : 0 < w := Real.sqrt_pos.mpr ha'
  have hq : 0 ≤ q := pow_nonneg (sub_nonneg.mpr (hs i)) _
  have hq₁ : q ≤ 1 := pow_le_one₀ (sub_nonneg.mpr (hs i)) (sub_le_self _ (by positivity))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr₁ : r ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have hr₂ : r ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hq hq₁))
  have hN := (Real.sqrt_le_iff.mp (hacc N le_rfl)).2
  have hlast := (Real.sqrt_le_iff.mp hl).2
  have hfirst : (q * (x i - c i)) ^ 2 + ((r * t - 1) * w⁻¹) ^ 2 ≤ ε ^ 2 :=
    (Finset.single_le_sum (f := fun j ↦ (((1 - α j * h) ^ N * (x j - c j)) ^ 2 +
      ((Real.sqrt (1 - ((1 - α j * h) ^ N) ^ 2) * (Real.sqrt (1 - α j * h / 2))⁻¹ - 1) *
        (Real.sqrt (α j))⁻¹) ^ 2)) (fun j _ ↦ by positivity) (Finset.mem_univ i)).trans hN
  have hb : ((t - 1) * w⁻¹) ^ 2 ≤ ε ^ 2 :=
    (Finset.single_le_sum (f := fun j ↦ (((Real.sqrt (1 - α j * h / 2))⁻¹ - 1) *
      (Real.sqrt (α j))⁻¹) ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hlast
  constructor
  · change q * |x i - c i| ≤ ε
    apply (sq_le_sq₀ (by positivity) he.le).mp
    rw [mul_pow, sq_abs, ← mul_pow]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hfirst
  · have ht : t - 1 ≤ ε * w := by
      rw [← div_le_iff₀ hw, div_eq_mul_inv]
      exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) he.le).mp (by
        rw [sq_abs]; exact hb))
    have hv : -(r * t - 1) ≤ ε * w := by
      rw [← div_le_iff₀ hw, div_eq_mul_inv, neg_mul]
      exact (neg_le_abs _).trans ((sq_le_sq₀ (abs_nonneg _) he.le).mp (by
        rw [sq_abs]; exact (le_add_of_nonneg_left (sq_nonneg _)).trans hfirst))
    rw [mul_comm 2 N, pow_mul]
    change q ^ 2 ≤ 4 * ε * w
    linarith only [hr₂, sq_nonneg (1 - r), hv, mul_le_mul_of_nonneg_left ht hr,
      mul_le_mul_of_nonneg_right hr₁ (mul_pos he hw).le]

end ULA.Convex.Diagonal
