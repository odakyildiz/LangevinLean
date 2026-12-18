import UnadjustedLangevin.Convex.DiagRateCount
import UnadjustedLangevin.StrictConvex.Gap

set_option linter.style.header false

/-! # Strict convexity alone cannot give a uniform dimension bound

All examples start at the minimizer. One adjustable variance suffices even
with the *optimal* gradient Lipschitz constant fixed at one. We track the
cost of this slow direction separately from the bias imposed by the others.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.StrictConvex

open ULA.Convex ULA.Convex.Diagonal

/-- No finite worst-case count in any positive dimension at any accuracy,
even with a unit gradient Lipschitz ceiling and a start at the mode. -/
theorem unbounded_at_mode (d : ℕ) [NeZero d] {ε : ℝ} (he : 0 < ε) (M : ℕ) :
    ∃ U : EuclideanSpace ℝ (Fin d) → ℝ,
      StrictConvexOn ℝ univ U ∧ Differentiable ℝ U ∧ LipschitzWith 1 (gradient U) ∧
      gibbsPartition U ≠ ⊤ ∧ IsMinOn U univ 0 ∧ M < coldUlaOptimalCount U 0 ε := by
  obtain ⟨α, ha, hc, hd, hl, hz, hslow⟩ := flatGaussian_cold_start_exceeds_budget
    (H := EuclideanSpace ℝ (Fin d)) (by simpa using NeZero.pos d) ε he M
  let U : EuclideanSpace ℝ (Fin d) → ℝ := flatGaussianPotential α
  have hsc : StrongConvexOn univ α U := by
    rw [strongConvexOn_iff_convex]
    simpa [U, flatGaussianPotential] using
      convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)))
  obtain ⟨h, hh, hacc⟩ :=
    (coldUlaOptimalCount_isLeast d U 1 (by norm_num) hc hd hl hz 0 he).1
  refine ⟨U, hsc.strictConvexOn ha.1, hd, hl, hz, ?_, hslow h hh _ hacc⟩
  intro x _
  change α / 2 * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ α / 2 * ‖x‖ ^ 2
  have := ha.1
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  positivity

/-- Every positive diagonal precision yields a strictly convex potential. -/
theorem diagonal_strict {d : ℕ} {α : Fin d → ℝ} (ha : ∀ i, 0 < α i)
    (c : EuclideanSpace ℝ (Fin d)) : StrictConvexOn ℝ univ (potential α c) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha' hb hab ↦ ?_⟩
  have hgap (i : Fin d) :
      a * (α i / 2 * (x i - c i) ^ 2) + b * (α i / 2 * (y i - c i) ^ 2) =
        α i / 2 * ((a • x + b • y) i - c i) ^ 2 + α i / 2 * a * b * (x i - y i) ^ 2 := by
    change _ = α i / 2 * (a * x i + b * y i - c i) ^ 2 + _
    obtain rfl := eq_sub_of_add_eq hab
    ring
  have hd : ∃ i, x i ≠ y i := by
    by_contra! heq
    exact hxy (by ext i; exact heq i)
  simp only [potential, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, hgap]
  rw [Finset.sum_add_distrib]
  apply lt_add_of_pos_right
  obtain ⟨i, hi⟩ := hd
  exact Finset.sum_pos' (fun j _ ↦ by have := ha j; positivity)
    ⟨i, Finset.mem_univ _, mul_pos (by have := ha i; positivity)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))⟩

local notation:max "E" k:max => EuclideanSpace ℝ (Fin (k + 2))

/-- The first coordinate has variance v, while all k+1 others have variance one. -/
def flatPrecision (k : ℕ) (v : ℝ) (i : Fin (k + 2)) : ℝ := if i = 0 then v⁻¹ else 1

/-- The centered quadratic with a single adjustable variance. -/
def flatAxis (k : ℕ) (v : ℝ) : E k → ℝ := potential (flatPrecision k v) 0

variable (k : ℕ) {v ε : ℝ}

private lemma prec_pos (hv : 1 ≤ v) (i : Fin (k + 2)) : 0 < flatPrecision k v i := by
  have := zero_lt_one.trans_le hv
  unfold flatPrecision
  split <;> positivity

private lemma prec_le (hv : 1 ≤ v) (i : Fin (k + 2)) : flatPrecision k v i ≤ 1 := by
  unfold flatPrecision
  split
  · exact inv_le_one_of_one_le₀ hv
  · exact le_rfl

private lemma flatAxis_radius (hv : 1 ≤ v) :
    radius (flatPrecision k v) 0 0 = Real.sqrt (v + (k : ℝ) + 1) := by
  have hv₀ := zero_lt_one.trans_le hv
  unfold radius
  rw [Fin.sum_univ_succ]
  simp [flatPrecision, Real.sq_sqrt hv₀.le, add_assoc]

/-- The scale can be read directly from the initial absolute W₂ distance. -/
theorem flatAxis_data (hv : 1 ≤ v) :
    let U := flatAxis k v
    StrictConvexOn ℝ univ U ∧ Differentiable ℝ U ∧ LipschitzWith 1 (gradient U) ∧
      (∀ L : ℝ≥0, LipschitzWith L (gradient U) → 1 ≤ (L : ℝ)) ∧
      gibbsPartition U ≠ ⊤ ∧ IsMinOn U univ 0 ∧
      wasserstein2 (Measure.dirac 0) (gibbsMeasure U) =
        ENNReal.ofReal (Real.sqrt (v + (k : ℝ) + 1)) := by
  intro U
  have hp := prec_pos k hv
  obtain ⟨_, hd, _, hz⟩ := admissible hp 0
  refine ⟨diagonal_strict hp 0, hd, gradient_lipschitz hp 0 1 (by simpa using prec_le k hv),
    ?_, hz, minimizer hp 0, ?_⟩
  · intro L hL
    let e : E k := EuclideanSpace.single 1 1
    have he : ‖e‖ = 1 := by
      simpa only [norm_one] using PiLp.norm_single 2 (fun _ : Fin (k + 2) ↦ ℝ)
        (1 : Fin (k + 2)) (1 : ℝ)
    have hc := PiLp.norm_apply_le (gradient U e - gradient U 0) (1 : Fin (k + 2))
    have h₁ : (gradient U e - gradient U 0) 1 = 1 := by
      change gradient U e 1 - gradient U 0 1 = 1
      simp [U, flatAxis, potential_gradient, flatPrecision, e, Fin.zero_ne_one.symm]
    rw [h₁, norm_one] at hc
    have ht := hL.norm_sub_le e 0
    rw [sub_zero e, he, mul_one] at ht
    exact hc.trans ht
  · have hx := error_eq hp 0 0 (h := 1) zero_lt_one
      (fun i ↦ by rw [mul_one]; exact (prec_le k hv i).trans_lt (by norm_num)) 0
    rw [← flatAxis_radius k hv]
    simpa [U, flatAxis, error, radius] using hx

private lemma flatAxis_slope (hv : 1 ≤ v) :
    Real.sqrt ((k : ℝ) + 1) / 4 ≤ slope (flatPrecision k v) ∧
      slope (flatPrecision k v) ≤ Real.sqrt ((k : ℝ) + 2) / 4 := by
  have hv₀ := zero_lt_one.trans_le hv
  unfold Diagonal.slope
  rw [Fin.sum_univ_succ]
  simp only [flatPrecision, ite_true, Fin.succ_ne_zero, ite_false, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  constructor
  · apply div_le_div_of_nonneg_right (Real.sqrt_le_sqrt _) (by norm_num)
    exact le_add_of_nonneg_left (by positivity)
  · apply div_le_div_of_nonneg_right (Real.sqrt_le_sqrt _) (by norm_num)
    linarith only [inv_le_one_of_one_le₀ hv]

private lemma flatAxis_rate (hv : 1 ≤ v) : rate (flatPrecision k v) 0 0 = 2 * v⁻¹ := by
  apply le_antisymm
  · exact (Finset.inf'_le (fun i ↦ speed (flatPrecision k v i)
      ((0 : E k) i - (0 : E k) i)) (Finset.mem_univ 0)).trans_eq (by simp [speed, flatPrecision])
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    simp only [speed, sub_self, ite_true, flatPrecision]
    split
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hv) (by norm_num)

/-- Two-sided bounds at a *common* range of tolerances, for every dimension
and every variance v ≥ 1. The lower bound competes with all positive steps. -/
theorem flatAxis_count (hv : 1 ≤ v) (he : 0 < ε) (he' : ε ≤ 1 / 8) :
    let N := coldUlaOptimalCount (flatAxis k v) 0 ε
    v * Real.sqrt ((k : ℝ) + 1) * Real.log (Real.sqrt v / (4 * ε)) / (16 * ε) ≤ (N : ℝ) ∧
      (N : ℝ) ≤ v * Real.sqrt ((k : ℝ) + 2) * Real.log (4 * Real.sqrt (v + (k : ℝ) + 1) / ε) /
        (4 * ε) + 1 := by
  intro N
  let α := flatPrecision k v
  let B := Diagonal.slope α
  let r := rate α 0 0
  have hv₀ : 0 < v := zero_lt_one.trans_le hv
  have ha : ∀ i, 0 < α i := prec_pos k hv
  have hB : 0 < B := slope_pos ha
  have hr : r = 2 * v⁻¹ := flatAxis_rate k hv
  obtain ⟨hB₁, hB₂⟩ := flatAxis_slope k hv
  have hB₀ : 1 / 4 ≤ B :=
    (div_le_div_of_nonneg_right (Real.one_le_sqrt.mpr (by
      linarith only [Nat.cast_nonneg (α := ℝ) k])) (by norm_num)).trans hB₁
  obtain ⟨hc, hd, ⟨L, hL, hl⟩, hz⟩ := admissible ha 0
  have hmin : IsLeast (coldUlaCounts (potential α 0) 0 ε) N :=
    coldUlaOptimalCount_isLeast _ _ L hL hc hd hl hz _ he
  constructor
  · obtain ⟨h, hh, hacc⟩ := hmin.1
    obtain ⟨_, hb, hscalar⟩ := successful_step ha hh he hacc
    have hcap (i : Fin (k + 2)) : α i * h ≤ 1 / 2 := by
      apply (mul_le_of_le_one_left hh.le (prec_le k hv i)).trans
      linarith only [mul_le_mul_of_nonneg_right hB₀ hh.le, hb, he']
    have his : r = speed (α 0) ((0 : E k) 0 - (0 : E k) 0) := by
      simp [hr, speed, α, flatPrecision]
    have hlow := count_lower ha hh (by norm_num : (1 : ℝ) / 2 < 1) hcap he hscalar 0 his le_rfl
    have hx : Real.log (1 / ε) - Real.log (multiplier (α 0) ((0 : E k) 0 - (0 : E k) 0)) =
        Real.log (Real.sqrt v / (4 * ε)) := by
      simp only [multiplier, sub_self, ite_true, α, flatPrecision, Real.sqrt_inv]
      rw [Real.log_div (by positivity) (by positivity), Real.log_one,
        Real.log_mul (by norm_num) (by positivity), Real.log_inv,
        Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) he.ne']
      ring
    rw [hx, flatAxis_rate k hv] at hlow
    have hlog := Real.log_nonneg ((one_le_div (by positivity : 0 < 4 * ε)).mpr
      (le_trans (by linarith : 4 * ε ≤ 1) (Real.one_le_sqrt.mpr hv)))
    have haux := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB₁ (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)) hlog).trans hlow
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left haux hv₀.le
    rw [← mul_assoc v _ (N : ℝ), ← mul_assoc v _ ε, mul_left_comm v 2,
      mul_inv_cancel₀ hv₀.ne'] at hmul
    linarith only [hmul]
  · let h := ε / (B * (1 + 1))
    let K := Real.log (4 * Real.sqrt (v + (k : ℝ) + 1))
    let y := (Real.log (1 / ε) + K) / (r * h)
    have hsmall (i : Fin (k + 2)) : α i * ε ≤ 1 / 2 * B :=
      (mul_le_of_le_one_left he.le (prec_le k hv i)).trans (by linarith only [hB₀, he'])
    obtain ⟨hh, hacc⟩ := fixed_step ha 0 0 he zero_lt_one le_rfl hsmall
      (K := K) (by rw [div_one, flatAxis_radius k hv])
    have hN : N ≤ ⌈y⌉₊ := hmin.2 ⟨h, hh, hacc⟩
    have hlog := Real.log_nonneg ((one_le_div he).mpr (by
      have := Real.one_le_sqrt.mpr (show 1 ≤ v + (k : ℝ) + 1 by
        linarith only [hv, Nat.cast_nonneg (α := ℝ) k])
      linarith only [this, he'] : ε ≤ 4 * Real.sqrt (v + (k : ℝ) + 1)))
    have hy : y = v * B * Real.log (4 * Real.sqrt (v + (k : ℝ) + 1) / ε) / ε := by
      unfold y h K
      rw [hr, one_div, Real.log_inv, Real.log_div (by positivity) he.ne']
      field_simp
      ring
    have hy₀ : 0 ≤ y := by rw [hy]; positivity
    apply (Nat.cast_le.mpr hN).trans
    apply (Nat.ceil_lt_add_one hy₀).le.trans
    rw [hy]
    apply add_le_add_left
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB₂ hv₀.le) hlog) he.le)
    exact le_of_eq (by ring)

/-- When v ≥ d the two bounds have the same dimension and accuracy dependence.
In particular v = d gives initial W₂ distance √(2d−1) yet costs a factor d
more than the well-conditioned benchmark. Taking v = 4^d gives exponential cost. -/
theorem flatAxis_matching (hv : (k : ℝ) + 2 ≤ v) (he : 0 < ε) (he' : ε ≤ 1 / 8) :
    let F := v * Real.sqrt ((k : ℝ) + 2) * Real.log (Real.sqrt v / ε) / ε
    let N := coldUlaOptimalCount (flatAxis k v) 0 ε
    F / 96 ≤ (N : ℝ) ∧ (N : ℝ) ≤ F / 2 + 1 := by
  intro F N
  have hv₁ : 1 ≤ v := by linarith only [hv, Nat.cast_nonneg (α := ℝ) k]
  have hv₀ := zero_lt_one.trans_le hv₁
  let s := Real.sqrt v / ε
  have hs : 8 ≤ s := (le_div_iff₀ he).mpr
    ((by linarith only [he'] : 8 * ε ≤ 1).trans (Real.one_le_sqrt.mpr hv₁))
  have hs₁ : 1 ≤ s := by linarith only [hs]
  have hs₀ := zero_lt_one.trans_le hs₁
  obtain ⟨hlo, hhi⟩ := flatAxis_count k hv₁ he he'
  constructor
  · have hdim : Real.sqrt ((k : ℝ) + 2) / 2 ≤ Real.sqrt ((k : ℝ) + 1) := by
      apply Real.le_sqrt_of_sq_le
      rw [div_pow, Real.sq_sqrt (by positivity)]
      linarith only [Nat.cast_nonneg (α := ℝ) k]
    have hlog : Real.log s / 3 ≤ Real.log (Real.sqrt v / (4 * ε)) := by
      have h₈ := Real.log_le_log (by norm_num : (0 : ℝ) < 8) hs
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h₈
      rw [show Real.sqrt v / (4 * ε) = s / 4 by unfold s; ring,
        Real.log_div hs₀.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast at h₈ ⊢
      linarith only [h₈]
    have ht := mul_le_mul (mul_le_mul_of_nonneg_left hdim hv₀.le) hlog
      (div_nonneg (Real.log_nonneg hs₁) (by norm_num)) (by positivity)
    refine le_trans ?_ ((div_le_div_of_nonneg_right ht (by positivity : 0 ≤ 16 * ε)).trans hlo)
    unfold F s
    exact le_of_eq (by ring)
  · have hrad : Real.sqrt (v + (k : ℝ) + 1) ≤ 2 * Real.sqrt v := by
      apply Real.sqrt_le_iff.mpr
      rw [mul_pow, Real.sq_sqrt hv₀.le]
      exact ⟨by positivity, by linarith only [hv, hv₀]⟩
    have hlog : Real.log (4 * Real.sqrt (v + (k : ℝ) + 1) / ε) ≤ 2 * Real.log s := by
      rw [two_mul, ← Real.log_mul hs₀.ne' hs₀.ne']
      apply Real.log_le_log (by positivity)
      apply le_trans _ (mul_le_mul_of_nonneg_right hs hs₀.le)
      unfold s
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ he.le
      linarith only [hrad]
    apply hhi.trans
    apply add_le_add_left
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog
      (by positivity : 0 ≤ v * Real.sqrt ((k : ℝ) + 2))) (by positivity : 0 ≤ 4 * ε)).trans_eq ?_
    unfold F s
    ring

/-- Starting exactly at the mode with an optimal smoothness constant of one
still permits arbitrarily large iteration counts at fixed dimension. -/
theorem unbounded_unit_smoothness (he : 0 < ε) (he' : ε ≤ 1 / 8) (M : ℕ) :
    ∃ U : E k → ℝ,
      StrictConvexOn ℝ univ U ∧ Differentiable ℝ U ∧ LipschitzWith 1 (gradient U) ∧
      (∀ L : ℝ≥0, LipschitzWith L (gradient U) → 1 ≤ (L : ℝ)) ∧
      gibbsPartition U ≠ ⊤ ∧ IsMinOn U univ 0 ∧ M < coldUlaOptimalCount U 0 ε := by
  let v := (k : ℝ) + 2 + 96 * (M : ℝ)
  have hv : (k : ℝ) + 2 ≤ v := le_add_of_nonneg_right (by positivity)
  have hv₁ : 1 ≤ v := by linarith only [hv, Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨hc, hd, hl, hL, hz, hm, _⟩ := flatAxis_data k hv₁
  refine ⟨flatAxis k v, hc, hd, hl, hL, hz, hm, Nat.cast_lt (α := ℝ) |>.mp ?_⟩
  apply lt_of_lt_of_le _ (flatAxis_matching k hv he he').1
  have hlog : 1 ≤ Real.log (Real.sqrt v / ε) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ he]
    exact le_trans ((mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le he.le).trans
      (by linarith only [he'] : 3 * ε ≤ 1)) (Real.one_le_sqrt.mpr hv₁)
  have hdim := Real.one_le_sqrt.mpr (show 1 ≤ (k : ℝ) + 2 by
    linarith only [Nat.cast_nonneg (α := ℝ) k])
  have hh : v ≤ v * Real.sqrt ((k : ℝ) + 2) * Real.log (Real.sqrt v / ε) :=
    (le_mul_of_one_le_right (by positivity) hdim).trans
      (le_mul_of_one_le_right (by positivity) hlog)
  rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ he]
  apply lt_of_lt_of_le _ hh
  unfold v
  linarith only [Nat.cast_nonneg (α := ℝ) k,
    mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ M * 96) (by linarith only [he'] : ε ≤ 1)]


/-- The best lower secant bound is 1/v, even when arbitrary short
separations are excluded. This identifies the missing uniform parameter. -/
theorem flatAxis_secants (hv : 1 ≤ v) (m R : ℝ) :
    let U := flatAxis k v
    (∀ x y, R ≤ ‖x - y‖ → m * ‖x - y‖ ^ 2 ≤ inner ℝ (gradient U x - gradient U y) (x - y)) ↔
      m ≤ v⁻¹ := by
  intro U
  constructor
  · intro hs
    let a := max 1 R
    have ha : 0 < a := zero_lt_one.trans_le (le_max_left _ _)
    let e : E k := EuclideanSpace.single 0 a
    have he : ‖e‖ = a := by
      simpa only [Real.norm_of_nonneg ha.le] using PiLp.norm_single 2
        (fun _ : Fin (k + 2) ↦ ℝ) (0 : Fin (k + 2)) a
    have hd : gradient U e - gradient U 0 = v⁻¹ • e := by
      ext i
      change gradient U e i - gradient U 0 i = v⁻¹ * e i
      by_cases hi : i = 0 <;>
        simp [U, flatAxis, potential_gradient, flatPrecision, e, hi, EuclideanSpace.single,
          PiLp.single_apply]
    have hx := hs e 0 (by rw [sub_zero, he]; exact le_max_right _ _)
    rw [hd, sub_zero, real_inner_smul_left, real_inner_self_eq_norm_sq, he] at hx
    exact (mul_le_mul_iff_left₀ (sq_pos_of_pos ha)).mp hx
  · intro hm x y _
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, PiLp.inner_apply]
    apply Finset.sum_le_sum
    intro i _
    have hmi : m ≤ flatPrecision k v i := by
      unfold flatPrecision
      split
      · exact hm
      · exact hm.trans (inv_le_one_of_one_le₀ hv)
    simp only [PiLp.sub_apply, U, flatAxis, potential_gradient, RCLike.inner_apply, conj_trivial,
      ← mul_sub, sub_sub_sub_cancel_right]
    exact (mul_le_mul_of_nonneg_right hmi (sq_nonneg (x i - y i))).trans_eq (by ring)

/-- The chord from zero along the first coordinate has gap R²/(8v). -/
theorem flatAxis_midpoint (hv : 1 ≤ v) {R : ℝ} (hR : 0 < R) :
    let U := flatAxis k v
    let e : E k := EuclideanSpace.single 0 R
    ‖0 - e‖ = R ∧ (U 0 + U e) / 2 - U (midpoint ℝ 0 e) = R ^ 2 / (8 * v) := by
  intro U e
  constructor
  · rw [zero_sub, norm_neg]
    simpa only [Real.norm_of_nonneg hR.le] using PiLp.norm_single 2
      (fun _ : Fin (k + 2) ↦ ℝ) (0 : Fin (k + 2)) R
  · have hv₀ := zero_lt_one.trans_le hv
    rw [midpoint_eq_smul_add, zero_add, invOf_eq_inv]
    simp [U, flatAxis, potential, flatPrecision, e, EuclideanSpace.single, PiLp.single_apply]
    field_simp
    ring

/-- At any positive separation, the midpoint parameter is at most 1/(2v). -/
theorem flatAxis_gap_cap (hv : 1 ≤ v) {μ R : ℝ} (hR : 0 < R)
    (hg : MidpointGap (flatAxis k v) μ R) : μ ≤ 1 / (2 * v) := by
  obtain ⟨hd, he⟩ := flatAxis_midpoint k hv hR
  have h := (hg _ _ hd).trans_eq he
  have hv₀ := zero_lt_one.trans_le hv
  field_simp at h ⊢
  linarith only [h]

end ULA.StrictConvex
