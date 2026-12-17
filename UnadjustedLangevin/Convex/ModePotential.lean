import UnadjustedLangevin.Convex.ModeHinge
import UnadjustedLangevin.Convex.Comparison
import UnadjustedLangevin.Gibbs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere

set_option linter.style.header false

/-! # Geometry of the smooth tapered product potential -/

noncomputable section

open Set MeasureTheory
open scoped NNReal RealInnerProductSpace

namespace ULA.Convex

/-- Derivative of the one-sided Huber function. -/
def axialClip (s : ℝ) : ℝ := min (max s 0) 1

theorem axialClip_lipschitz : LipschitzWith 1 axialClip :=
  (LipschitzWith.id.max_const 0).min_const 1

theorem axialHinge_hasDerivAt (s : ℝ) : HasDerivAt axialHinge (axialClip s) s := by
  have hc := axialClip_lipschitz.continuous
  suffices h : axialHinge = fun u ↦ ∫ t in (0 : ℝ)..u, axialClip t by
    rw [h]
    exact (hc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hmiddle {u : ℝ} (hu : 0 ≤ u) (h₁ : u ≤ 1) :
      (∫ t in (0 : ℝ)..u, axialClip t) = u ^ 2 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ t) (by
      intro t ht
      rw [uIcc_of_le hu] at ht
      simp [axialClip, max_eq_left ht.1, min_eq_left (ht.2.trans h₁)])]
    simp
  ext u
  by_cases hu : u ≤ 0
  · rw [intervalIntegral.integral_congr (g := fun _ : ℝ ↦ (0 : ℝ)) (by
      intro t ht
      rw [uIcc_comm, uIcc_of_le hu] at ht
      simp [axialClip, max_eq_right ht.2])]
    simp [axialHinge, hu]
  by_cases h₁ : u ≤ 1
  · simp [axialHinge, hu, h₁, hmiddle (le_of_not_ge hu) h₁]
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 u),
      hmiddle zero_le_one le_rfl, intervalIntegral.integral_congr
        (a := 1) (g := fun _ : ℝ ↦ (1 : ℝ)) (by
          intro t ht
          rw [uIcc_of_le (le_of_not_ge h₁)] at ht
          simp [axialClip, max_eq_left (zero_le_one.trans ht.1), min_eq_right ht.1])]
    simp [axialHinge, hu, h₁]
    ring

private lemma clip_nonneg (s : ℝ) : 0 ≤ axialClip s := le_min (le_max_right _ _) zero_le_one
private lemma clip_le_one (s : ℝ) : axialClip s ≤ 1 := min_le_right _ _

private lemma hinge_zero_iff (s : ℝ) : axialHinge s = 0 ↔ s ≤ 0 := by
  unfold axialHinge
  split_ifs <;> constructor <;> intro h <;> nlinarith

/-- One axial, `k` transverse, and `k` independent Gaussian coordinates. -/
abbrev ModeSpace (k : ℕ) := EuclideanSpace ℝ (Option (Fin k ⊕ Fin k))

private abbrev Term (k : ℕ) := Fin 3 ⊕ ((Fin k ⊕ Fin k) ⊕ Fin k)

private def form (k : ℕ) : Term k → ModeSpace k →L[ℝ] ℝ
  | .inl j => if j = 0 then -(EuclideanSpace.proj none) else EuclideanSpace.proj none
  | .inr (.inl (.inl i)) => EuclideanSpace.proj (some (.inl i)) -
      (k : ℝ)⁻¹ • EuclideanSpace.proj none
  | .inr (.inl (.inr i)) => -EuclideanSpace.proj (some (.inl i)) -
      (k : ℝ)⁻¹ • EuclideanSpace.proj none
  | .inr (.inr i) => EuclideanSpace.proj (some (.inr i))

private def coeff (k : ℕ) : Term k → ℝ
  | .inl j => if j = 1 then 1 / 16 else if j = 2 then 2 else 1
  | .inr _ => 1

private def shift (k : ℕ) : Term k → ℝ
  | .inl j => if j = 2 then k else 0
  | .inr _ => 0

private def profile (k : ℕ) : Term k → ℝ → ℝ
  | .inr (.inr _) => fun s ↦ s ^ 2 / 2
  | _ => axialHinge

private def slope (k : ℕ) : Term k → ℝ → ℝ
  | .inr (.inr _) => id
  | _ => axialClip

/-- The tapered convex potential with its independent Gaussian coordinates. -/
def modePotential (k : ℕ) (x : ModeSpace k) : ℝ :=
  ∑ j : Term k, coeff k j * profile k j (form k j x - shift k j)

/-- The coordinate expression, with `none` labeling the axis. -/
theorem modePotential_apply (k : ℕ) (x : ModeSpace k) :
    modePotential k x =
      axialHinge (-x none) + (1/16) * axialHinge (x none) + 2 * axialHinge (x none - k) +
        ((∑ i : Fin k, axialHinge (x (some (.inl i)) - (k : ℝ)⁻¹ * x none)) +
         (∑ i : Fin k, axialHinge (-x (some (.inl i)) - (k : ℝ)⁻¹ * x none))) +
        ∑ i : Fin k, x (some (.inr i)) ^ 2 / 2 := by
  simp [modePotential, Fintype.sum_sum_type, Fin.sum_univ_three, form, coeff, profile, shift]
  ring

private lemma coeff_bounds {k : ℕ} (j : Term k) : 0 ≤ coeff k j ∧ coeff k j ≤ 2 := by
  cases j with
  | inl j => fin_cases j <;> norm_num [coeff]
  | inr j => norm_num [coeff]

private lemma profile_deriv {k : ℕ} (j : Term k) (s : ℝ) :
    HasDerivAt (profile k j) (slope k j s) s := by
  rcases j with j | (j | j)
  · exact axialHinge_hasDerivAt s
  · exact axialHinge_hasDerivAt s
  · simpa [profile, slope] using (((hasDerivAt_id s).pow 2).div_const 2)

private lemma profile_lip {k : ℕ} (j : Term k) : LipschitzWith 1 (slope k j) := by
  rcases j with j | (j | j)
  · exact axialClip_lipschitz
  · exact axialClip_lipschitz
  · exact LipschitzWith.id

private lemma slope_mono {k : ℕ} (j : Term k) : Monotone (slope k j) := by
  rcases j with j | (j | j)
  · exact fun _ _ h ↦ min_le_min (max_le_max h le_rfl) le_rfl
  · exact fun _ _ h ↦ min_le_min (max_le_max h le_rfl) le_rfl
  · exact monotone_id

private lemma profile_convex {k : ℕ} (j : Term k) : ConvexOn ℝ univ (profile k j) := by
  apply Monotone.convexOn_univ_of_deriv (fun x ↦ (profile_deriv j x).differentiableAt)
  simpa only [show deriv (profile k j) = slope k j from funext (fun s ↦ (profile_deriv j s).deriv)]
    using slope_mono j

theorem modePotential_convex (k : ℕ) : ConvexOn ℝ univ (modePotential k) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [modePotential, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have h := (profile_convex j).2 (mem_univ (form k j x - shift k j))
    (mem_univ (form k j y - shift k j)) ha hb hab
  simp only [smul_eq_mul] at h
  have e : form k j (a • x + b • y) - shift k j =
      a * (form k j x - shift k j) + b * (form k j y - shift k j) := by
    simp only [map_add, map_smul, smul_eq_mul]
    nlinarith only [congrArg (fun u => u * shift k j) hab]
  rw [e]
  nlinarith only [mul_le_mul_of_nonneg_left h (coeff_bounds j).1]

private lemma potential_deriv (k : ℕ) (x : ModeSpace k) :
    HasFDerivAt (modePotential k)
      (∑ j : Term k, (coeff k j * slope k j (form k j x - shift k j)) • form k j) x := by
  apply HasFDerivAt.fun_sum
  intro j _
  have h := (profile_deriv j (form k j x - shift k j)).comp_hasFDerivAt x
    ((form k j).hasFDerivAt.sub_const (shift k j))
  simpa only [mul_smul, Function.comp_def] using h.const_mul (coeff k j)

theorem modePotential_differentiable (k : ℕ) : Differentiable ℝ (modePotential k) :=
  fun x ↦ (potential_deriv k x).differentiableAt

private lemma potential_gradient_pair (k : ℕ) (x v : ModeSpace k) :
    ⟪gradient (modePotential k) x, v⟫ =
      ∑ j : Term k, (coeff k j * slope k j (form k j x - shift k j)) * form k j v := by
  rw [inner_gradient_left, (potential_deriv k x).fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul]


private lemma form_sq_sum_le (k : ℕ) (hk : 2 ≤ k) (x : ModeSpace k) :
    ∑ j : Term k, (form k j x) ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
  let t := x none
  let y (i : Fin k) := x (some (.inl i))
  let z (i : Fin k) := x (some (.inr i))
  have hdim : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < k := by linarith
  have hp : (∑ i, (y i - (k : ℝ)⁻¹ * t)^2) + (∑ i, (-y i - (k : ℝ)⁻¹ * t)^2) =
      2 * ∑ i, y i ^ 2 + 2 * t ^ 2 / k := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ i, (2 * y i ^ 2 + 2 * ((k : ℝ)⁻¹ * t) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; field_simp
  have ht : 2 * t ^ 2 / (k : ℝ) ≤ t ^ 2 :=
    (div_le_iff₀ hpos).2 (by nlinarith only [mul_le_mul_of_nonneg_right hdim (sq_nonneg t)])
  have hY : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hZ : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  suffices h : t ^ 2 + t ^ 2 + t ^ 2 +
      (((∑ i, (y i - (k : ℝ)⁻¹ * t) ^ 2) + (∑ i, (-y i - (k : ℝ)⁻¹ * t) ^ 2)) +
      ∑ i, z i ^ 2) ≤ 4 * (t ^ 2 + ((∑ i, y i ^ 2) + ∑ i, z i ^ 2)) by
    simpa [EuclideanSpace.real_norm_sq_eq, Fintype.sum_option, Fintype.sum_sum_type,
      Fin.sum_univ_three, form, t, y, z] using h
  rw [hp]
  linarith only [ht, hY, hZ]

/-- A uniform gradient Lipschitz bound in dimension `2k+1`. -/
theorem modePotential_lipschitz (k : ℕ) (hk : 2 ≤ k) :
    LipschitzWith 8 (gradient (modePotential k)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let v := gradient (modePotential k) x - gradient (modePotential k) y
  let D (j : Term k) := coeff k j * (slope k j (form k j x - shift k j) -
    slope k j (form k j y - shift k j))
  have hdiff (j : Term k) : |D j| ≤ 2 * |form k j (x - y)| := by
    have h := (profile_lip j).dist_le_mul (form k j x - shift k j) (form k j y - shift k j)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_sub_cancel_right] at h
    simpa only [D, abs_mul, abs_of_nonneg (coeff_bounds j).1, map_sub] using
      mul_le_mul (coeff_bounds j).2 h (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  have hD : (∑ j, D j ^ 2) ≤ 4 * (∑ j, form k j (x - y) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hdiff j) 2
    simpa only [mul_pow, sq_abs, show (2 : ℝ)^2 = 4 by norm_num] using hsq
  have rootD : Real.sqrt (∑ j, D j ^ 2) ≤ 4 * ‖x-y‖ := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [hD, form_sq_sum_le k hk (x-y)]
  have rootV : Real.sqrt (∑ j, form k j v ^ 2) ≤ 2 * ‖v‖ := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [form_sq_sum_le k hk v]
  have heq : ‖v‖ ^ 2 = ∑ j, D j * form k j v := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪gradient (modePotential k) x - gradient (modePotential k) y, v⟫ = _
    rw [inner_sub_left, potential_gradient_pair, potential_gradient_pair, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [D]
    ring
  have hcauchy := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ D (fun j ↦ form k j v)
  have he := heq.le.trans (hcauchy.trans
    (mul_le_mul rootD rootV (Real.sqrt_nonneg _) (by positivity)))
  change ‖v‖ ≤ (8 : ℝ) * ‖x-y‖
  rcases eq_or_lt_of_le (norm_nonneg v) with hz | hv
  · rw [← hz]; positivity
  · nlinarith only [he, hv, sq_nonneg (‖v‖ - 8 * ‖x-y‖)]


private lemma term_nonneg (k : ℕ) (x : ModeSpace k) (j : Term k) :
    0 ≤ coeff k j * profile k j (form k j x - shift k j) := by
  apply mul_nonneg (coeff_bounds j).1
  rcases j with j | (j | j)
  · exact hinge_nonneg _
  · exact hinge_nonneg _
  · dsimp [profile]; positivity

theorem modePotential_nonneg (k : ℕ) (x : ModeSpace k) : 0 ≤ modePotential k x :=
  Finset.sum_nonneg (fun j _ ↦ term_nonneg k x j)

theorem modePotential_zero (k : ℕ) : modePotential k 0 = 0 := by
  simp [modePotential_apply, axialHinge]

/-- The origin is the unique point attaining the minimum. -/
theorem modePotential_isMinOn_iff (k : ℕ) (x : ModeSpace k) :
    IsMinOn (modePotential k) univ x ↔ x = 0 := by
  constructor
  · intro hmin
    have hx : modePotential k x = 0 := le_antisymm
      ((hmin (mem_univ (0 : ModeSpace k))).trans_eq (modePotential_zero k))
      (modePotential_nonneg k x)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ term_nonneg k x j)).mp hx
    have h₀ := hall (.inl 0) (Finset.mem_univ _)
    have h₁ := hall (.inl 1) (Finset.mem_univ _)
    norm_num [coeff, form, shift, profile, hinge_zero_iff] at h₀ h₁
    have ht : x none = 0 := by linarith
    ext j
    rcases j with _ | (i | i)
    · exact ht
    · have hp := hall (.inr (.inl (.inl i))) (Finset.mem_univ _)
      have hm := hall (.inr (.inl (.inr i))) (Finset.mem_univ _)
      simp [coeff, form, shift, profile, ht, hinge_zero_iff] at hp hm
      change x (some (.inl i)) = 0
      linarith
    · have hz := hall (.inr (.inr i)) (Finset.mem_univ _)
      simpa [coeff, form, shift, profile] using hz
  · rintro rfl y _
    rw [modePotential_zero]
    exact modePotential_nonneg k y

/-- The last `k` coordinates have independent standard quadratic potential terms. -/
theorem modePotential_gradient_gaussian (k : ℕ) (x : ModeSpace k) (i : Fin k) :
    gradient (modePotential k) x (some (.inr i)) = x (some (.inr i)) := by
  have h := potential_gradient_pair k x (EuclideanSpace.single (some (.inr i)) 1)
  rw [EuclideanSpace.inner_single_right] at h
  simpa [Fintype.sum_sum_type, Fin.sum_univ_three,
    coeff, slope, form, shift] using h

/-- The axial component of the gradient is bounded below by `-3` in every dimension. -/
theorem modePotential_gradient_axis (k : ℕ) (hk : 0 < k) (x : ModeSpace k) :
    -3 ≤ ⟪EuclideanSpace.single none (1 : ℝ), gradient (modePotential k) x⟫ := by
  rw [real_inner_comm, potential_gradient_pair]
  let t : ℝ := x none
  let y (i : Fin k) := x (some (.inl i))
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  have hsum (f : Fin k → ℝ) :
      -(1 : ℝ) ≤ ∑ i, axialClip (f i) * -(k : ℝ)⁻¹ := by
    calc
      _ = ∑ _i : Fin k, -(k : ℝ)⁻¹ := by simp; field_simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        have h := mul_le_mul_of_nonpos_right (clip_le_one (f i))
          (neg_nonpos.mpr (inv_nonneg.mpr hp.le))
        simpa using h
  have hpSum := hsum (fun i ↦ y i - (k : ℝ)⁻¹ * t)
  have hmSum := hsum (fun i ↦ -y i - (k : ℝ)⁻¹ * t)
  dsimp only [t, y] at hpSum hmSum
  simp only [mul_neg, Finset.sum_neg_distrib] at hpSum hmSum
  simpa [Fintype.sum_sum_type, Fin.sum_univ_three, coeff, slope, form, shift] using
    show -3 ≤ -axialClip (-x none) + 16⁻¹ * axialClip (x none) + 2 * axialClip (x none - k) +
      ((-∑ i, axialClip (y i - (k : ℝ)⁻¹ * t) * (k : ℝ)⁻¹) +
       (-∑ i, axialClip (-y i - (k : ℝ)⁻¹ * t) * (k : ℝ)⁻¹)) by
        dsimp only [t, y]
        nlinarith only [clip_le_one (-x none), clip_nonneg (x none),
          clip_nonneg (x none - k), hpSum, hmSum]

/-- The tapered target has a finite partition in every dimension. The strictly positive
minimum on the unit sphere yields a dimension-dependent linear envelope at infinity. -/
theorem modePotential_partition_finite (k : ℕ) : gibbsPartition (modePotential k) ≠ ⊤ := by
  let U := modePotential k
  have hcont := (modePotential_differentiable k).continuous
  obtain ⟨v, hv, hmin⟩ := (isCompact_sphere (0 : ModeSpace k) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont.continuousOn
  have hpos : 0 < U v := by
    apply lt_of_le_of_ne (modePotential_nonneg k v)
    intro hz
    have hglobal : IsMinOn U univ v := fun x _ ↦ (hz.symm.le.trans (modePotential_nonneg k x))
    obtain rfl := (modePotential_isMinOn_iff k v).mp hglobal
    simp at hv
  have hlower (x : ModeSpace k) : U v * ‖x‖ - U v ≤ U x := by
    by_cases h : ‖x‖ ≤ 1
    · nlinarith only [mul_le_mul_of_nonneg_left h hpos.le, modePotential_nonneg k x]
    have hn : 0 < ‖x‖ := zero_lt_one.trans (lt_of_not_ge h)
    have hsmall : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_not_ge h)
    have hunit : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : ModeSpace k) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hn.ne']
    have hc := (modePotential_convex k).2 (mem_univ (0 : ModeSpace k)) (mem_univ x)
      (sub_nonneg.mpr hsmall) (inv_nonneg.mpr hn.le) (sub_add_cancel 1 _)
    simp only [smul_zero, zero_add, modePotential_zero, smul_eq_mul, mul_zero] at hc
    have hlow : U v / ‖x‖⁻¹ ≤ U x := (div_le_iff₀ (inv_pos.mpr hn)).mpr
      (by rw [mul_comm]; exact (hmin hunit).trans hc)
    rw [div_inv_eq_mul] at hlow
    linarith
  have hrad : Integrable (fun x : ModeSpace k ↦ Real.exp (-U v * ‖x‖)) volume := by
    apply (integrable_fun_norm_addHaar (volume : Measure (ModeSpace k))
      (f := fun r ↦ Real.exp (-U v * r))).mpr
    simpa only [smul_eq_mul, Real.rpow_natCast, Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow
        (s := ((Module.finrank ℝ (ModeSpace k) - 1 : ℕ) : ℝ)) (p := 1)
        (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)) zero_lt_one hpos)
  have hden : Integrable (fun x ↦ Real.exp (-U x)) volume := by
    refine (hrad.const_mul (Real.exp (U v))).mono' (hcont.neg.rexp.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hlower x])
  exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mp
    hden.hasFiniteIntegral).ne

end ULA.Convex
