import UnadjustedLangevin.Convex.ModeHinge
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

/-! # Axial concentration for a tapered product potential

The axial coordinate is denoted by `t`, and `k` is the number of transverse
coordinates. The estimates use the ratio of the axial density to its value at
`k`, so the unknown partition function cancels.
-/

noncomputable section

open MeasureTheory Set Real

namespace ULA.Convex

/-- Relative axial density. The factor `Z` is the one - coordinate transverse integral. -/
def axialRelativeDensity (k : ℕ) (c : ℝ) (Z : ℝ → ℝ) (t : ℝ) : ℝ :=
  exp (-axialHinge (-t) + (axialHinge k - axialHinge t) / 16 - 2 * axialHinge (t - k)) *
    (Z (t / k) / (c + 1)) ^ k

/-- A common upper envelope around the typical axial location. Only the value
of the transverse integral on the positive half - line and its upper bound to
the left of zero enter the estimate. -/
theorem axialRelativeDensity_upper {k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc : 1 ≤ c) (hc' : c ≤ 3) {Z : ℝ → ℝ} (hn : ∀ s, 0 ≤ Z s)
    (hu : ∀ s, Z s ≤ c + max s 0) (t : ℝ) :
    axialRelativeDensity k c Z t ≤ exp 1 * exp (-(|t - k| / 8)) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hc0 : 0 < c + 1 := by linarith
  let x := max t 0
  have hx : max (t / k) 0 = x / k := by
    dsimp [x]
    rcases le_total 0 t with h | h
    · rw [max_eq_left h, max_eq_left (div_nonneg h hk0.le)]
    · rw [max_eq_right h, max_eq_right (div_nonpos_of_nonpos_of_nonneg h hk0.le), zero_div]
  have hr : Z (t / k) / (c + 1) ≤ exp ((x / k - 1) / (c + 1)) := by
    calc
      _ ≤ (c + x / k) / (c + 1) := by gcongr; simpa only [hx] using hu (t / k)
      _ = (x / k - 1) / (c + 1) + 1 := by field_simp; ring
      _ ≤ _ := Real.add_one_le_exp _
  have hp := pow_le_pow_left₀ (div_nonneg (hn _) hc0.le) hr k
  rw [← Real.exp_nat_mul] at hp
  have he : (k : ℝ) * ((x / k - 1) / (c + 1)) = (x - k) / (c + 1) := by field_simp
  rw [he] at hp
  unfold axialRelativeDensity
  refine (mul_le_mul_of_nonneg_left hp (exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, exp_le_exp, hinge_linear hk']
  rcases le_total t 0 with ht | ht
  · have hx' : x = 0 := max_eq_right ht
    rw [hx', hinge_zero ht, hinge_zero (by linarith : t - (k : ℝ) ≤ 0),
      abs_of_nonpos (by linarith : t - (k : ℝ) ≤ 0)]
    have hq : (0 - (k : ℝ)) / (c + 1) ≤ -(k : ℝ) / 4 := by
      apply (div_le_iff₀ hc0).mpr
      nlinarith [mul_nonneg hk0.le (sub_nonneg.mpr hc')]
    linarith [hinge_lower (-t)]
  · have hx' : x = t := max_eq_left ht
    rw [hx', hinge_zero (by linarith : -t ≤ 0)]
    rcases le_total t (k : ℝ) with ht' | ht'
    · rw [hinge_zero (by linarith : t - (k : ℝ) ≤ 0), abs_of_nonpos (by linarith : t - (k : ℝ) ≤ 0)]
      have hq : (t - (k : ℝ)) / (c + 1) ≤ (t - (k : ℝ)) / 4 := by
        apply (div_le_iff₀ hc0).mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hc')]
      linarith [hinge_lower t]
    · rw [hinge_linear (hk'.trans ht'), abs_of_nonneg (sub_nonneg.mpr ht')]
      have hq : (t - (k : ℝ)) / (c + 1) ≤ t - (k : ℝ) := by
        apply (div_le_iff₀ hc0).mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr ht') (by linarith : 0 ≤ c)]
      linarith [hinge_lower (t - k)]

/-- A unit interval near `k` carries a dimension - independent amount of the
relative axial density. -/
theorem axialRelativeDensity_lower {k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc : 1 ≤ c) {Z : ℝ → ℝ} (hZ : ∀ s, 0 ≤ s → Z s = c + s)
    {t : ℝ} (ht : t ∈ Icc (k : ℝ) (k + 1)) :
    exp (-3) ≤ axialRelativeDensity k c Z t := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨htl,htr⟩ := ht
  have h : (1 : ℝ) ≤ (c + t / k) / (c + 1) := by
    apply (le_div_iff₀ (by linarith)).mpr
    have := (le_div_iff₀ hk0).mpr (by simpa using htl : 1 * (k : ℝ) ≤ t)
    linarith
  unfold axialRelativeDensity
  rw [hZ _ (div_nonneg (by linarith) hk0.le), hinge_linear hk', hinge_linear (hk'.trans htl),
    hinge_zero (by linarith : -t ≤ 0)]
  calc
    _ ≤ exp (-(0 : ℝ) + ((k : ℝ) - 1 / 2 - (t - 1 / 2)) / 16 - 2 * axialHinge (t - k)) := by
      rw [exp_le_exp]; linarith [hinge_upper (sub_nonneg.mpr htl)]
    _ ≤ _ := le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ h)

private lemma axialEnvelope_integral (k : ℝ) (n : ℕ) :
    ∫ t : ℝ, |t - k| ^ n * exp (-(|t - k| / 8)) = 2 * 8 ^ (n + 1) * n.factorial := by
  rw [integral_sub_right_eq_self (fun t : ℝ => |t| ^ n * exp (-(|t| / 8))) k,
    integral_comp_abs (f := fun t : ℝ => t ^ n * exp (-(t / 8)))]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (n : ℝ) + 1) (r := 1 / 8) (by positivity) (by norm_num)
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  rw [show (n : ℝ) + 1 = ((n + 1 : ℕ):ℝ) by push_cast; rfl, Real.rpow_natCast] at h
  norm_num at h
  simpa only [one_div, ← div_eq_inv_mul, mul_assoc] using congrArg (2 * ·) h

lemma axialEnvelope_integrable (k : ℝ) (n : ℕ) :
    Integrable (fun t : ℝ => |t - k| ^ n * exp (-(|t - k| / 8))) := by
  by_contra h
  have he := axialEnvelope_integral k n
  rw [integral_undef h] at he
  have : (0 : ℝ) < 2 * 8 ^ (n + 1) * n.factorial := by positivity
  linarith

lemma axialMoment_integrable {w : ℝ → ℝ} (hw : Measurable w)
    (hn : ∀ t, 0 ≤ w t) {k : ℝ} (hu : ∀ t, w t ≤ exp 1 * exp (-(|t - k| / 8))) (n : ℕ) :
    Integrable (fun t => |t - k| ^ n * w t) := by
  refine ((axialEnvelope_integrable k n).const_mul (exp 1)).mono' (by fun_prop) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hn t))]
  simpa only [mul_left_comm] using
    mul_le_mul_of_nonneg_left (hu t) (by positivity : 0 ≤ |t - k| ^ n)

lemma axialMass_lower {w : ℝ → ℝ} {k : ℝ} (hw : Integrable w) (hn : ∀ t, 0 ≤ w t)
    (hl : ∀ t ∈ Icc k (k + 1), exp (-3) ≤ w t) : exp (-3) ≤ ∫ t, w t := by
  calc
    _ = ∫ _ : ℝ in Icc k (k + 1), exp (-3) := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
    _ ≤ ∫ t in Icc k (k + 1), w t :=
      setIntegral_mono_on (integrableOn_const (by simp)) hw.integrableOn measurableSet_Icc hl
    _ ≤ _ := setIntegral_le_integral hw (ae_of_all _ hn)

/-- The normalized axial density has uniformly bounded centered absolute
moments of every fixed order. All constants are independent of the dimension. -/
theorem axialCenteredMoment_bound {w : ℝ → ℝ} (hw : Measurable w)
    (hn : ∀ t, 0 ≤ w t) {k : ℝ} (hu : ∀ t, w t ≤ exp 1 * exp (-(|t - k| / 8)))
    (hl : ∀ t ∈ Icc k (k + 1), exp (-3) ≤ w t) (n : ℕ) :
    (∫ t : ℝ, |t - k| ^ n * w t) / (∫ t, w t) ≤ exp 4 * (2 * 8 ^ (n + 1) * n.factorial) := by
  have hwi : Integrable w := by simpa using axialMoment_integrable hw hn hu 0
  have hmass := axialMass_lower hwi hn hl
  apply (div_le_iff₀ ((exp_pos _).trans_le hmass)).mpr
  calc
    _ ≤ ∫ t : ℝ, exp 1 * (|t - k| ^ n * exp (-(|t - k| / 8))) := by
      refine integral_mono (axialMoment_integrable hw hn hu n)
        ((axialEnvelope_integrable k n).const_mul _) fun t => ?_
      simpa only [mul_left_comm] using
        mul_le_mul_of_nonneg_left (hu t) (by positivity : 0 ≤ |t - k| ^ n)
    _ = exp 1 * (2 * 8 ^ (n + 1) * n.factorial) := by
      rw [integral_const_mul, axialEnvelope_integral]
    _ = (exp 4 * (2 * 8 ^ (n + 1) * n.factorial)) * exp (-3) := by
      have he : exp 4 * exp (-3) = exp 1 := by rw [← exp_add]; norm_num
      rw [← he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)

/-- A lower bound on the normalized mean and a dimension - independent bound
on the second moment about the center `k`. -/
theorem axialMean_and_secondMoment {w : ℝ → ℝ} (hw : Measurable w)
    (hn : ∀ t, 0 ≤ w t) {k : ℝ} (hu : ∀ t, w t ≤ exp 1 * exp (-(|t - k| / 8)))
    (hl : ∀ t ∈ Icc k (k + 1), exp (-3) ≤ w t) :
    k - 128 * exp 4 ≤ (∫ t, t * w t) / (∫ t, w t) ∧
    (∫ t, (t - k) ^ 2 * w t) / (∫ t, w t) ≤ 2048 * exp 4 := by
  have hwi : Integrable w := by simpa using axialMoment_integrable hw hn hu 0
  have hmass := (exp_pos _).trans_le (axialMass_lower hwi hn hl)
  have hmi : Integrable (fun t => |t - k| * w t) := by simpa using axialMoment_integrable hw hn hu 1
  have hlin : Integrable (fun t => (k - t) * w t) := by
    refine hmi.mono' (by fun_prop) ?_
    filter_upwards with t
    simp [Real.norm_eq_abs, abs_sub_comm k t, abs_of_nonneg (hn t)]
  have hti : Integrable (fun t => t * w t) := by
    have h := (hwi.const_mul k).sub hlin
    convert h using 1
    ext t
    simp only [Pi.sub_apply]
    ring
  constructor
  · have hfirst := axialCenteredMoment_bound hw hn hu hl 1
    norm_num [Nat.factorial] at hfirst
    have hi : ∫ t, (k - t) * w t ≤ ∫ t, |t - k| * w t := by
      refine integral_mono hlin hmi fun t => mul_le_mul_of_nonneg_right ?_ (hn t)
      simpa [abs_sub_comm] using le_abs_self (k - t)
    simp_rw [sub_mul] at hi
    rw [integral_sub (hwi.const_mul k) hti, integral_const_mul] at hi
    apply (le_div_iff₀ hmass).mpr
    have hmax := (div_le_iff₀ hmass).mp hfirst
    nlinarith
  · have := axialCenteredMoment_bound hw hn hu hl 2
    norm_num [sq_abs, Nat.factorial] at this
    linarith

/-- Half of the partition function of one transverse coordinate. The other
half has the same mass by reflection. -/
def axialHalfFibre (s : ℝ) : ℝ :=
  ∫ y : ℝ in Ioi 0, exp (-axialHinge (y - s) - axialHinge (-y - s))

@[fun_prop] lemma axialHalfFibre_measurable : Measurable axialHalfFibre := by
  have h : Measurable (fun p : ℝ × ℝ =>
      exp (-axialHinge (p.2 - p.1) - axialHinge (-p.2 - p.1))) := by
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable

private lemma hingeExp_int (a : ℝ) : IntegrableOn (fun y => exp (-axialHinge y)) (Ioi a) := by
  refine ((integrableOn_exp_neg_Ioi a).const_mul (exp (1 / 2))).mono' ?_ ?_
  · fun_prop
  · filter_upwards with y
    rw [norm_of_nonneg (exp_pos _).le, ← exp_add, exp_le_exp]
    linarith [hinge_lower y]

private lemma fibre_zero_eq : axialHalfFibre 0 = ∫ y in Ioi (0 : ℝ), exp (-axialHinge y) := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  simp [hinge_zero (by linarith [Set.mem_Ioi.mp hy] : -y ≤ 0)]

theorem axialHalfFibre_scale : 1 ≤ axialHalfFibre 0 ∧ axialHalfFibre 0 ≤ 3 := by
  rw [fibre_zero_eq]
  constructor
  · rw [← integral_exp_neg_Ioi_zero]
    exact setIntegral_mono_on (integrableOn_exp_neg_Ioi 0) (hingeExp_int 0) measurableSet_Ioi
      fun y hy => exp_le_exp.mpr (neg_le_neg (hinge_upper hy.le))
  · calc
      _ ≤ ∫ y : ℝ in Ioi 0, exp (1 / 2) * exp (-y) := by
        refine setIntegral_mono_on (hingeExp_int _) ((integrableOn_exp_neg_Ioi _).const_mul _)
          measurableSet_Ioi fun y _ => ?_
        rw [← exp_add, exp_le_exp]; linarith [hinge_lower y]
      _ ≤ 3 := by
        rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
        exact (exp_le_exp.mpr (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans Real.exp_one_lt_three.le

theorem axialHalfFibre_pos_side {s : ℝ} (hs : 0 ≤ s) :
    axialHalfFibre s = axialHalfFibre 0 + s := by
  have hs' : -s ≤ 0 := by linarith
  have htrans : (∫ y in Ioi (0 : ℝ), exp (-axialHinge (y - s))) =
      ∫ y in Ioi (-s), exp (-axialHinge y) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_sub_right_eq_self ((Ioi (-s)).indicator (fun y => exp (-axialHinge y))) s]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases h : 0 < y
    · simp [Set.indicator, h, show -s < y - s by linarith]
    · simp [Set.indicator, h, show ¬ -s < y - s by linarith]
  have hinterval : (∫ y in -s..0, exp (-axialHinge y)) = s := by
    calc
      _ = ∫ _ : ℝ in -s..0, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le hs'] at hy
        simp [hinge_zero hy.2]
      _ = _ := by simp
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi (hingeExp_int (-s)) hs'
  rw [hinterval] at hsplit
  calc
    _ = ∫ y in Ioi (0 : ℝ), exp (-axialHinge (y - s)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      dsimp only
      rw [hinge_zero (by linarith [Set.mem_Ioi.mp hy] : -y - s ≤ 0), sub_zero]
    _ = _ := by rw [htrans, fibre_zero_eq]; linarith

private lemma axialHinge_mono : Monotone axialHinge := by
  intro x y hxy
  by_cases hx : x ≤ 0
  · rw [hinge_zero hx]
    exact hinge_nonneg _
  by_cases hx' : 1 ≤ x
  · rw [hinge_linear hx', hinge_linear (hx'.trans hxy)]
    linarith
  have hx0 : 0 ≤ x := le_of_not_ge hx
  have hxl : x ≤ 1 := le_of_not_ge hx'
  have hφ : axialHinge x = x ^ 2 / 2 := by simp [axialHinge, hx, hxl]
  rw [hφ]
  by_cases hy : 1 ≤ y
  · rw [hinge_linear hy]
    nlinarith [mul_self_le_mul_self hx0 hxl]
  · have hy0 : ¬ y ≤ 0 := by linarith
    have hyl : y ≤ 1 := le_of_not_ge hy
    simp only [axialHinge, hy0, ↓reduceIte, hyl]
    nlinarith [mul_self_le_mul_self hx0 hxy]

theorem axialHalfFibre_le (s : ℝ) : axialHalfFibre s ≤ axialHalfFibre 0 + max s 0 := by
  rcases le_total 0 s with hs | hs
  · rw [axialHalfFibre_pos_side hs, max_eq_left hs]
  rw [max_eq_right hs, add_zero, fibre_zero_eq]
  have hb (y : ℝ) : exp (-axialHinge (y - s) - axialHinge (-y - s)) ≤ exp (-axialHinge y) := by
    apply exp_le_exp.mpr
    linarith [axialHinge_mono (by linarith : y ≤ y - s), hinge_nonneg (-y - s)]
  apply integral_mono _ (hingeExp_int 0) hb
  refine (hingeExp_int 0).mono' ?_ (ae_of_all _ fun y => ?_)
  · fun_prop
  · simpa only [norm_of_nonneg (exp_pos _).le] using hb y

/-- Concentration and mean location for the explicit one - dimensional
marginal. The normalized mass incorporates all transverse coordinates. -/
theorem taperedAxial_mean_and_secondMoment {k : ℕ} (hk : 1 ≤ k) :
    let w := axialRelativeDensity k (axialHalfFibre 0) axialHalfFibre
    (k : ℝ) - 128 * exp 4 ≤ (∫ t, t * w t) / (∫ t, w t) ∧
    (∫ t, (t - k) ^ 2 * w t) / (∫ t, w t) ≤ 2048 * exp 4 := by
  dsimp only
  have hn (s : ℝ) : 0 ≤ axialHalfFibre s := integral_nonneg fun _ => (exp_pos _).le
  apply axialMean_and_secondMoment
  · unfold axialRelativeDensity
    fun_prop
  · intro t
    unfold axialRelativeDensity
    positivity [hn (t / k), hn 0]
  · exact axialRelativeDensity_upper hk axialHalfFibre_scale.1 axialHalfFibre_scale.2
      hn axialHalfFibre_le
  · exact fun _ ht => axialRelativeDensity_lower hk axialHalfFibre_scale.1
      (fun _ hs => axialHalfFibre_pos_side hs) ht

/-- The axial weight relative to its value at the typical location. -/
def taperedAxialWeight (k : ℕ) : ℝ → ℝ :=
  axialRelativeDensity k (axialHalfFibre 0) axialHalfFibre

@[fun_prop] lemma taperedAxialWeight_measurable (k : ℕ) : Measurable (taperedAxialWeight k) := by
  unfold taperedAxialWeight axialRelativeDensity
  fun_prop

lemma taperedAxialWeight_nonneg (k : ℕ) (s : ℝ) : 0 ≤ taperedAxialWeight k s := by
  have hn (t : ℝ) : 0 ≤ axialHalfFibre t := integral_nonneg fun _ => (exp_pos _).le
  unfold taperedAxialWeight axialRelativeDensity
  positivity [hn (s / k), hn 0]

lemma taperedAxialWeight_integrable {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Integrable (fun t : ℝ => |t - k| ^ n * taperedAxialWeight k t) :=
  axialMoment_integrable (taperedAxialWeight_measurable k) (taperedAxialWeight_nonneg k)
    (axialRelativeDensity_upper hk axialHalfFibre_scale.1 axialHalfFibre_scale.2
      (fun _ => integral_nonneg fun _ => (exp_pos _).le) axialHalfFibre_le) n

lemma taperedAxialWeight_mass_pos {k : ℕ} (hk : 1 ≤ k) : 0 < ∫ t, taperedAxialWeight k t := by
  apply (exp_pos (-3)).trans_le
  apply axialMass_lower (by simpa using taperedAxialWeight_integrable hk 0)
    (taperedAxialWeight_nonneg k) (k := (k : ℝ))
  exact fun _ ht => axialRelativeDensity_lower hk axialHalfFibre_scale.1
    (fun _ hs => axialHalfFibre_pos_side hs) ht

end ULA.Convex
