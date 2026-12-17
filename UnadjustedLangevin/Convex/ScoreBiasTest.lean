import UnadjustedLangevin.Convex.Comparison

set_option linter.style.header false

/-! # Controlling the radial score of the Euler step in a Hilbert space

For the Gibbs endpoint y put g = ∇U(y). Split the gradient increment H into
(L/2)(x-y) and a residual bounded by (L/2)‖x-y‖, using cocoercivity. This
keeps the cross term with g in the square of the linear coefficient. The
sharp quadratic coefficient retains the contribution from the step size.
-/

noncomputable section
open scoped RealInnerProductSpace

namespace ULA.Convex

/-- Linear coefficient for a radial test. S is the target second moment
about the test center, I is the target gradient second moment. -/
def scoreLinearPart (d S I L t : ℝ) : ℝ :=
  Real.sqrt ((1 - t * L / 2) ^ 2 * I + L * (1 - t * L / 2) * d + L ^ 2 * S / 4) +
    (L / 2) * Real.sqrt (S - 2 * t * d + t ^ 2 * I)

/-- The second-order term comes from the actual Euler update. -/
def scoreTest (d S I L t r : ℝ) :=
  scoreLinearPart d S I L t * r + (L - t * L ^ 2 / 2) * r ^ 2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma score_quadratic {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) (htL : t * L ≤ 1)
    {a b : H} (hc : ‖a‖ ^ 2 ≤ L * ⟪a, b⟫) :
    ⟪a, b⟫ - t / 2 * ‖a‖ ^ 2 ≤ (L - t * L ^ 2 / 2) * ‖b‖ ^ 2 := by
  have ip := real_inner_le_norm a b
  have hl : ‖a‖ ≤ L * ‖b‖ := by
    by_cases h : ‖a‖ = 0
    · rw [h]; positivity
    apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg a) (Ne.symm h))).mp
    linarith only [hc, mul_le_mul_of_nonneg_left ip hL.le]
  have hs : 0 ≤ (1 - t * L) * ‖b‖ := mul_nonneg (sub_nonneg.mpr htL) (norm_nonneg _)
  linarith only [ip, mul_nonneg (sub_nonneg.mpr hl) hs,
    mul_nonneg ht (sq_nonneg (L * ‖b‖ - ‖a‖))]

private lemma score_centered {L : ℝ} (hL : 0 < L)
    {a b : H} (hc : ‖a‖ ^ 2 ≤ L * ⟪a, b⟫) :
    ‖a - (L / 2) • b‖ ≤ (L / 2) * ‖b‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < L / 2),
    real_inner_smul_right]
  linarith only [hc]

private lemma score_linear {L t : ℝ} (hL : 0 < L)
    {a b : H} (hc : ‖a‖ ^ 2 ≤ L * ⟪a, b⟫) (y g : H) :
    ⟪g, b⟫ + ⟪a, y - t • g⟫ ≤
      scoreLinearPart ⟪g, y⟫ (‖y‖ ^ 2) (‖g‖ ^ 2) L t * ‖b‖ := by
  let z := y - t • g
  have h₁ := real_inner_le_norm (g + (L / 2) • z) b
  have h₂ := (real_inner_le_norm (a - (L / 2) • b) z).trans
    (mul_le_mul_of_nonneg_right (score_centered hL hc) (norm_nonneg _))
  have hz : ‖z‖ = Real.sqrt (‖y‖ ^ 2 - 2 * t * ⟪g, y⟫ + t ^ 2 * ‖g‖ ^ 2) := by
    have hsq : ‖z‖ ^ 2 = ‖y‖ ^ 2 - 2 * t * ⟪g, y⟫ + t ^ 2 * ‖g‖ ^ 2 := by
      unfold z
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm y g, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hu : ‖g + (L / 2) • z‖ =
      Real.sqrt ((1 - t * L / 2) ^ 2 * ‖g‖ ^ 2 + L * (1 - t * L / 2) * ⟪g, y⟫ +
        L ^ 2 * ‖y‖ ^ 2 / 4) := by
    have hsq : ‖g + (L / 2) • z‖ ^ 2 =
        (1 - t * L / 2) ^ 2 * ‖g‖ ^ 2 + L * (1 - t * L / 2) * ⟪g, y⟫ +
          L ^ 2 * ‖y‖ ^ 2 / 4 := by
      unfold z
      rw [norm_add_sq_real, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        norm_sub_sq_real, real_inner_smul_right, real_inner_comm y g, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [inner_add_left, real_inner_smul_left, hu] at h₁
  rw [inner_sub_left, real_inner_smul_left, real_inner_comm z b, hz] at h₂
  change ⟪g, b⟫ + ⟪a, z⟫ ≤ _
  unfold scoreLinearPart
  linarith only [h₁, h₂]

/-- The test has pointwise and L² versions by specializing H. -/
theorem score_inner_gap {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) (htL : t * L ≤ 1)
    (x y f g : H) (hc : ‖f - g‖ ^ 2 ≤ L * ⟪f - g, x - y⟫) :
    (⟪f, x⟫ - t / 2 * ‖f‖ ^ 2) - (⟪g, y⟫ - t / 2 * ‖g‖ ^ 2) ≤
      scoreTest ⟪g, y⟫ (‖y‖ ^ 2) (‖g‖ ^ 2) L t ‖x - y‖ := by
  have ha := score_quadratic hL ht htL hc
  have hb := score_linear (t := t) hL hc y g
  unfold scoreTest
  rw [norm_sub_sq_real f g, inner_sub_left, inner_sub_right, inner_sub_right] at ha
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hb
  linarith only [ha, hb]

section Scalar

variable {L S d I t : ℝ}

lemma scoreTest_mono (hL : 0 < L) (htL : t * L ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    scoreTest d S I L t a ≤ scoreTest d S I L t b := by
  have hB : 0 ≤ L - t * L ^ 2 / 2 := by
    linarith only [mul_le_mul_of_nonneg_right htL hL.le, hL]
  have hA : 0 ≤ scoreLinearPart d S I L t := by unfold scoreLinearPart; positivity
  exact add_le_add (mul_le_mul_of_nonneg_left hab hA)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) hB)

private lemma score_shrink_sq (hd : 0 ≤ d) (hS : 0 ≤ S) (hI : 0 < I)
    (hL : 0 < L) (hIL : I ≤ L * d) (ht : 0 ≤ t) (htL : t * L ≤ 1) :
    t * L * I ≤ 2 * scoreLinearPart d S I L 0 *
      (scoreLinearPart d S I L 0 - scoreLinearPart d S I L t) := by
  let P (u : ℝ) := (1 - u * L / 2) ^ 2 * I + L * (1 - u * L / 2) * d + L ^ 2 * S / 4
  let Q (u : ℝ) := S - 2 * u * d + u ^ 2 * I
  have hP₀ : 0 ≤ P 0 := by unfold P; ring_nf; positivity
  have hPt : 0 ≤ P t := by
    have hu : 0 ≤ 1 - t * L / 2 := by linarith
    unfold P
    positivity
  have hgap : t * L * I ≤ P 0 - P t := by
    unfold P
    have hz := mul_le_mul_of_nonneg_left
      (show t * L * I ≤ L * d from
        (mul_le_mul_of_nonneg_right htL hI.le).trans (by simpa using hIL))
      (mul_nonneg ht hL.le)
    linarith only [hz, mul_nonneg (mul_nonneg ht hL.le) (mul_nonneg hL.le hd)]
  have hP := Real.sqrt_le_sqrt (show P t ≤ P 0 by
    linarith only [hgap, show 0 ≤ t * L * I by positivity])
  have hQ : Real.sqrt (Q t) ≤ Real.sqrt (Q 0) := by
    refine Real.sqrt_le_sqrt ?_
    have hv : t * I ≤ d := by
      linarith only [mul_le_mul_of_nonneg_left hIL ht, mul_le_mul_of_nonneg_right htL hd]
    unfold Q
    linarith only [mul_le_mul_of_nonneg_left hv ht, mul_nonneg ht hd]
  let A := scoreLinearPart d S I L 0
  have h0 : Real.sqrt (P 0) ≤ A :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.sqrt_nonneg (Q 0)))
  have h1 : 0 ≤ A := (Real.sqrt_nonneg _).trans h0
  have h2 : Real.sqrt (P 0) - Real.sqrt (P t) ≤ A - scoreLinearPart d S I L t := by
    change _ ≤ Real.sqrt (P 0) + L / 2 * Real.sqrt (Q 0) -
      (Real.sqrt (P t) + L / 2 * Real.sqrt (Q t))
    linarith only [mul_le_mul_of_nonneg_left hQ hL.le]
  refine hgap.trans ?_
  calc
    P 0 - P t = (Real.sqrt (P 0) + Real.sqrt (P t)) *
        (Real.sqrt (P 0) - Real.sqrt (P t)) := by
      linarith only [Real.sq_sqrt hP₀, Real.sq_sqrt hPt]
    _ ≤ 2 * A * (A - scoreLinearPart d S I L t) :=
      mul_le_mul (by linarith only [h0, hP]) h2 (sub_nonneg.mpr hP) (by positivity)

/-- The loss in the linear part absorbs the quadratic remainder, preserving
the limiting coefficient at every positive step up to 1/L. -/
lemma scoreTest_linear (hd : 0 ≤ d) (hS : 0 ≤ S) (hI : 0 < I)
    (hL : 0 < L) (hIL : I ≤ L * d) (ht : 0 ≤ t) (htL : t * L ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (h : t * I / 2 ≤ scoreTest d S I L t ε) :
    t * I ≤ 2 * scoreLinearPart d S I L 0 * ε := by
  by_contra! hf
  have hA : 0 < scoreLinearPart d S I L 0 := by
    unfold scoreLinearPart
    ring_nf
    positivity
  have hgap := score_shrink_sq hd hS hI hL hIL ht htL
  have hsmall : L * ε ≤ scoreLinearPart d S I L 0 - scoreLinearPart d S I L t := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * scoreLinearPart d S I L 0 by positivity)).mp
    linarith only [hgap, mul_lt_mul_of_pos_left hf hL]
  unfold scoreTest at h
  linarith only [h, hf, mul_le_mul_of_nonneg_right hsmall hε,
    mul_nonneg (mul_nonneg ht (sq_nonneg L)) (sq_nonneg ε)]

/-- Solve the finite-step quadratic constraint by rationalizing its root. -/
def scoreBiasRoot (d S I L t : ℝ) : ℝ :=
  let A := scoreLinearPart d S I L t
  t * I / (A + Real.sqrt (A ^ 2 + 2 * (L - t * L ^ 2 / 2) * t * I))

lemma scoreTest_root (hL : 0 < L) (htL : t * L ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (h : t * I / 2 ≤ scoreTest d S I L t ε) :
    scoreBiasRoot d S I L t ≤ ε := by
  let A := scoreLinearPart d S I L t
  let B := L - t * L ^ 2 / 2
  have hB : 0 < B := by
    unfold B
    linarith only [mul_le_mul_of_nonneg_right htL hL.le, hL]
  have hA : 0 ≤ A := by unfold A scoreLinearPart; positivity
  change t * I / 2 ≤ A * ε + B * ε ^ 2 at h
  change t * I / (A + Real.sqrt (A ^ 2 + 2 * B * t * I)) ≤ ε
  by_cases ht : 0 < t * I
  · let r := Real.sqrt (A ^ 2 + 2 * B * t * I)
    have hr₂ : 0 < A ^ 2 + 2 * B * t * I := by rw [mul_assoc (2 * B)]; positivity
    have hr : 0 < r := Real.sqrt_pos.mpr hr₂
    have hr' : r ≤ A + 2 * B * ε := by
      unfold r
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      linarith only [mul_le_mul_of_nonneg_left h hB.le]
    have hx : A ^ 2 + 2 * B * t * I = r ^ 2 := (Real.sq_sqrt hr₂.le).symm
    apply (div_le_iff₀ (show 0 < A + r by positivity)).mpr
    apply (mul_le_mul_iff_right₀ hB).mp
    linarith only [hx, mul_le_mul_of_nonneg_left hr' (show 0 ≤ A + r by positivity)]
  · exact (div_nonpos_of_nonpos_of_nonneg (not_lt.mp ht) (by positivity)).trans hε

end Scalar
end ULA.Convex
