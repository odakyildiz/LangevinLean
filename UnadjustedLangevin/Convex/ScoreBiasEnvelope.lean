import UnadjustedLangevin.Convex.ScoreBias
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable

set_option linter.style.header false

/-! # First variation of the radial test along quadratic transport

The penalized secant envelope at y is a supremum over all displacements.
Its penalty grows with n, localizing it to the derivative at differentiable
points. Rademacher and dominated convergence give an L² limit under A1.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ULA.Convex

section Secants

variable {E : Type*} [NormedAddCommGroup E]
variable {f : E → ℝ} {B : E → ℝ} {L : ℝ}

/-- A global upper bound on the difference quotient, with a penalty on
long increments. The zero displacement contributes zero. -/
def scoreSecant (f : E → ℝ) (K : ℝ) (y : E) : ℝ :=
  ⨆ v : E, ‖f (y + v) - f y‖ / ‖v‖ - K * ‖v‖

private lemma secant_bdd (hb : ∀ y, 0 ≤ B y)
    (hs : ∀ y v, ‖f (y + v) - f y‖ ≤ (B y + L * ‖v‖) * ‖v‖)
    {K : ℝ} (hk : L ≤ K) (y v : E) :
    ‖f (y + v) - f y‖ / ‖v‖ - K * ‖v‖ ≤ B y := by
  by_cases hv : v = 0
  · simpa [hv] using hb y
  rw [sub_le_iff_le_add, div_le_iff₀ (norm_pos_iff.mpr hv)]
  exact (hs y v).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hk (norm_nonneg v))) (norm_nonneg v))

private lemma secant_finite (hb : ∀ y, 0 ≤ B y)
    (hs : ∀ y v, ‖f (y + v) - f y‖ ≤ (B y + L * ‖v‖) * ‖v‖)
    {K : ℝ} (hk : L ≤ K) (y : E) :
    BddAbove (range fun v : E ↦ ‖f (y + v) - f y‖ / ‖v‖ - K * ‖v‖) :=
  ⟨B y, by rintro _ ⟨v, rfl⟩; exact secant_bdd hb hs hk y v⟩

lemma scoreSecant_spec (hb : ∀ y, 0 ≤ B y)
    (hs : ∀ y v, ‖f (y + v) - f y‖ ≤ (B y + L * ‖v‖) * ‖v‖)
    {K : ℝ} (hk : L ≤ K) (y : E) :
    0 ≤ scoreSecant f K y ∧ scoreSecant f K y ≤ B y ∧
    ∀ x, ‖f x - f y‖ ≤ (scoreSecant f K y + K * ‖x - y‖) * ‖x - y‖ := by
  have hu (v : E) : ‖f (y + v) - f y‖ / ‖v‖ - K * ‖v‖ ≤ scoreSecant f K y :=
    le_ciSup (secant_finite hb hs hk y) v
  refine ⟨by simpa using hu 0, ciSup_le (secant_bdd hb hs hk y), ?_⟩
  intro x
  by_cases he : x = y
  · simp [he]
  have hv := hu (x - y)
  rw [add_sub_cancel, sub_le_iff_le_add, div_le_iff₀ (norm_sub_pos_iff.mpr he)] at hv
  exact hv

theorem scoreSecant_tendsto [NormedSpace ℝ E] (hL : 0 ≤ L) (hb : ∀ y, 0 ≤ B y)
    (hs : ∀ y v, ‖f (y + v) - f y‖ ≤ (B y + L * ‖v‖) * ‖v‖)
    (y : E) (hd : DifferentiableAt ℝ f y) :
    Tendsto (fun n : ℕ ↦ scoreSecant f (L + n) y) atTop (𝓝 ‖fderiv ℝ f y‖) := by
  have hk (n : ℕ) : L ≤ L + n := le_add_of_nonneg_right (by positivity)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards with n
    refine ha.trans_le (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨hn, _, htest⟩ := scoreSecant_spec hb hs (hk n) y
    have ht : Tendsto (fun x ↦ (L + n) * ‖x - y‖) (𝓝 y) (𝓝 0) := by
      have hc : Continuous (fun x ↦ (L + n) * ‖x - y‖) := by fun_prop
      simpa using hc.tendsto y
    refine hd.hasFDerivAt.le_of_lip' (add_nonneg hn hε.le) ?_
    filter_upwards [ht.eventually_le_const hε] with x hx
    exact (htest x).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hx) (norm_nonneg _))
  · intro a ha
    obtain ⟨b, hb₀, hb₁⟩ := exists_between ha
    have hb' := (norm_nonneg _).trans hb₀.le
    obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff.mp
      (hd.hasFDerivAt.isLittleO.bound (sub_pos.mpr hb₀))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (B y / δ))] with n hn
    refine lt_of_le_of_lt (ciSup_le fun v ↦ ?_) hb₁
    by_cases hv : v = 0
    · simpa [hv] using hb'
    by_cases h : ‖v‖ < δ
    · have hu := hh (y := y + v) (by simpa [dist_eq_norm] using h)
      simp only [add_sub_cancel_left] at hu
      have hw := norm_le_norm_sub_add (f (y + v) - f y) (fderiv ℝ f y v)
      rw [sub_le_iff_le_add, div_le_iff₀ (norm_pos_iff.mpr hv)]
      linarith only [hu, hw, (fderiv ℝ f y).le_opNorm v,
        show 0 ≤ (L + n) * ‖v‖ ^ 2 by positivity]
    · have hlow : B y ≤ n * ‖v‖ := (div_le_iff₀ hδ).mp hn |>.trans
        (mul_le_mul_of_nonneg_left (not_lt.mp h) (by positivity))
      linarith only [secant_bdd hb hs le_rfl y v, hlow, hb']

end Secants

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The radial test attached to an arbitrary center. -/
def scoreRadial (U : E → ℝ) (c y : E) := ⟪gradient U y, y - c⟫

/-- Universal majorant for the penalized secants. -/
def scoreMajorant (U : E → ℝ) (L : ℝ≥0) (c y : E) :=
  ‖gradient U y‖ + (L : ℝ) * ‖y - c‖

lemma scoreMajorant_bound (U : E → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
    (c y v : E) : ‖scoreRadial U c (y + v) - scoreRadial U c y‖ ≤
      (scoreMajorant U L c y + (L : ℝ) * ‖v‖) * ‖v‖ := by
  let H := gradient U (y + v) - gradient U y
  have he : scoreRadial U c (y + v) - scoreRadial U c y =
      ⟪H, y - c⟫ + ⟪gradient U (y + v), v⟫ := by
    unfold scoreRadial H
    simp only [inner_sub_left, inner_sub_right, inner_add_right]
    ring
  have hh : ‖H‖ ≤ (L : ℝ) * ‖v‖ := by
    simpa only [H, dist_eq_norm, add_sub_cancel_left] using hLip.dist_le_mul (y + v) y
  have hg : ‖gradient U (y + v)‖ ≤ ‖gradient U y‖ + (L : ℝ) * ‖v‖ := by
    linarith only [hh, show ‖gradient U (y + v)‖ ≤ ‖H‖ + ‖gradient U y‖ from
      norm_le_norm_sub_add _ _]
  rw [he, Real.norm_eq_abs]
  unfold scoreMajorant
  refine (abs_add_le ..).trans ((add_le_add (abs_real_inner_le_norm ..)
    (abs_real_inner_le_norm ..)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hh (norm_nonneg (y - c)),
    mul_le_mul_of_nonneg_right hg (norm_nonneg v)]

/-- RMS linear part of the transport test at finite penalty K. -/
def scoreSecantRMS (U : E → ℝ) (c : E) (K : ℝ) : ℝ :=
  Real.sqrt (∫ y, scoreSecant (scoreRadial U c) K y ^ 2 ∂gibbsMeasure U)

/-- RMS norm of the almost everywhere derivative of the radial test. -/
def scoreDerivativeRMS (U : E → ℝ) (c : E) : ℝ :=
  Real.sqrt (∫ y, ‖fderiv ℝ (scoreRadial U c) y‖ ^ 2 ∂gibbsMeasure U)

lemma scoreSecant_mem (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) {K : ℝ} (hk : (L : ℝ) ≤ K) :
    MemLp (scoreSecant (scoreRadial U c) K) 2 (gibbsMeasure U) := by
  have hb (y) : 0 ≤ scoreMajorant U L c y := by unfold scoreMajorant; positivity
  have hs := scoreMajorant_bound U L hLip c
  have hf : Continuous (scoreRadial U c) :=
    hLip.continuous.inner (continuous_id.sub continuous_const)
  have hm : Measurable (scoreSecant (scoreRadial U c) K) := by
    exact (lowerSemicontinuous_ciSup (f := fun (v y : E) ↦
      ‖scoreRadial U c (y + v) - scoreRadial U c y‖ / ‖v‖ - K * ‖v‖)
      (secant_finite hb hs hk) (fun _ ↦ Continuous.lowerSemicontinuous (by fun_prop))).measurable
  have hg := memLp_gradient_gibbsMeasure U L hU hLip hZ
  have hr : MemLp (fun y ↦ y - c) 2 (gibbsMeasure U) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (convex_gibbs_integrable_norm_pow U hU.continuous hconv hZ c 2)
  have hx : MemLp (scoreMajorant U L c) 2 (gibbsMeasure U) :=
    hg.norm.add (hr.norm.const_mul _)
  refine hx.of_le hm.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  obtain ⟨hu, hl, _⟩ := scoreSecant_spec hb hs hk y
  rw [Real.norm_eq_abs, abs_of_nonneg hu, Real.norm_eq_abs, abs_of_nonneg (hb y)]
  exact hl

theorem scoreSecantRMS_tendsto (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) :
    Tendsto (fun n : ℕ ↦ scoreSecantRMS U c ((L : ℝ) + n)) atTop
      (𝓝 (scoreDerivativeRMS U c)) := by
  have hb (y) : 0 ≤ scoreMajorant U L c y := by unfold scoreMajorant; positivity
  have hs := scoreMajorant_bound U L hLip c
  have hg := memLp_gradient_gibbsMeasure U L hU hLip hZ
  have hr : MemLp (fun y ↦ y - c) 2 (gibbsMeasure U) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (convex_gibbs_integrable_norm_pow U hU.continuous hconv hZ c 2)
  have hx : MemLp (scoreMajorant U L c) 2 (gibbsMeasure U) :=
    hg.norm.add (hr.norm.const_mul _)
  have hμ : gibbsMeasure U ≪ volume :=
    (withDensity_absolutelyContinuous _ _).smul_left _
  have hk (n : ℕ) : (L : ℝ) ≤ L + n := le_add_of_nonneg_right (by positivity)
  unfold scoreSecantRMS scoreDerivativeRMS
  apply Filter.Tendsto.sqrt
  refine tendsto_integral_of_dominated_convergence (fun y ↦ scoreMajorant U L c y ^ 2)
    ?_ hx.integrable_sq ?_ ?_
  · intro n
    exact (scoreSecant_mem U L hconv hU hLip hZ c (hk n)).integrable_sq.aestronglyMeasurable
  · intro n
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    obtain ⟨hl, hu, _⟩ := scoreSecant_spec hb hs (hk n) y
    exact pow_le_pow_left₀ hl hu 2
  · filter_upwards [hμ.ae_le hLip.ae_differentiableAt] with y hy
    have hd : DifferentiableAt ℝ (scoreRadial U c) y :=
      hy.inner ℝ (differentiableAt_id.sub_const c)
    exact (scoreSecant_tendsto L.coe_nonneg hb hs y hd).pow 2

end ULA.Convex
