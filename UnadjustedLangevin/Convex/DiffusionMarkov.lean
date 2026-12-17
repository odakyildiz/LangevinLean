import UnadjustedLangevin.Convex.Diffusion
import UnadjustedLangevin.WeakForwardAdapted
import WassersteinMixing.ConditionalMarkovClosure
import WassersteinMixing.ObservableRange
import WassersteinMixing.SemigroupPair
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Past and fresh input of the actual convex Langevin diffusion -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]

/-- The independent increment path after a deterministic cut. -/
def convexBrownianFuture (a : ℝ≥0) (ω : ConvexBrownianSpace ι) : ι → ℝ≥0 → ℝ :=
  fun i t ↦ convexBrownianCoordinate i (a + t) ω - convexBrownianCoordinate i a ω

theorem convexBrownianFuture_measurable (a : ℝ≥0) :
    Measurable (convexBrownianFuture (ι := ι) a) := by
  exact measurable_pi_iff.mpr (fun i ↦ measurable_pi_iff.mpr (fun t ↦
    ((CanonicalBrownian.process_measurable _).comp ((measurable_pi_apply i).comp measurable_snd)).sub
    ((CanonicalBrownian.process_measurable _).comp ((measurable_pi_apply i).comp measurable_snd))))

theorem convexBrownianFuture_law_eq (U : EuclideanSpace ℝ ι → ℝ)
    [IsProbabilityMeasure (gibbsMeasure U)] (a b : ℝ≥0) :
    (convexBrownianProbability U).map (convexBrownianFuture a) =
      (convexBrownianProbability U).map (convexBrownianFuture b) := by
  let Q := CanonicalBrownian.vectorProbability ι
  let F : ℝ≥0 → CanonicalBrownian.VectorSample ι → ι → ℝ≥0 → ℝ := fun c ω i t ↦
    CanonicalBrownian.coordinate i (c + t) ω - CanonicalBrownian.coordinate i c ω
  have hm (c : ℝ≥0) (i : ι) (t : ℝ≥0) :
      Measurable (fun ω ↦ F c ω i t) := by
    exact ((CanonicalBrownian.process_measurable _).comp (measurable_pi_apply i)).sub
      ((CanonicalBrownian.process_measurable _).comp (measurable_pi_apply i))
  have hF (c : ℝ≥0) : Measurable (F c) :=
    measurable_pi_iff.mpr (fun i ↦ measurable_pi_iff.mpr (hm c i))
  have hind (c : ℝ≥0) : iIndepFun (fun i ω ↦ F c ω i) Q :=
    (CanonicalBrownian.coordinate_paths_independent ι).comp
      (fun _ p t ↦ p (c + t) - p c) (by intro i; fun_prop)
  have hmap (c : ℝ≥0) : Q.map (F c) =
      Measure.infinitePi (fun i ↦ Q.map (fun ω ↦ F c ω i)) :=
    (hind c).map_fun_eq_infinitePi_map (fun i ↦ measurable_pi_iff.mpr (hm c i))
  have he : Q.map (F a) = Q.map (F b) := by
    rw [hmap a, hmap b]
    congr 1
    funext i
    apply (map_eq_iff_forall_finset_map_restrict_eq
      (measurable_pi_iff.mpr (hm a i)).aemeasurable
      (measurable_pi_iff.mpr (hm b i)).aemeasurable).mpr
    intro s
    exact ((CanonicalBrownian.coordinate_isPreBrownian i).shift a).hasLaw s |>.map_eq.trans
      (((CanonicalBrownian.coordinate_isPreBrownian i).shift b).hasLaw s).map_eq.symm
  have hp (c : ℝ≥0) :
      (convexBrownianProbability U).map (convexBrownianFuture c) = Q.map (F c) := by
    let := (convexDiagonalGibbs U).isProbabilityMeasure
    change ((convexDiagonalGibbs U).joint.prod Q).map ((F c) ∘ Prod.snd) = _
    rw [← Measure.map_map (hF c) measurable_snd, Measure.map_snd_prod]
    simp only [measure_univ, one_smul]
  rw [hp a, hp b, he]

section Actual

variable (U : EuclideanSpace ℝ ι → ℝ) [IsProbabilityMeasure (gibbsMeasure U)]
  [IsProbabilityMeasure (convexBrownianProbability U)]

local notation "P" => convexBrownianProbability U
local notation "B" => convexBrownianCoordinate (ι := ι)
local notation "hB" => convexBrownianCoordinate_isPreBrownian U

/-- The actual additive noise measured from time zero. -/
def convexBrownianNoise (t : ℝ) : Lp (EuclideanSpace ℝ ι) 2 P :=
  brownianLangevinNoise P B hB 0 t

theorem convexBrownianNoise_coe (t : ℝ) (ht : 0 ≤ t) :
    convexBrownianNoise U t =ᵐ[P]
      fun ω ↦ Real.sqrt 2 • brownianCoordinates B ⟨t, ht⟩ ω := by
  simp only [convexBrownianNoise, brownianLangevinNoise, zero_add,
    brownianCoordinatesRealLp_zero, sub_zero]
  have he := brownianCoordinatesLp_coe P B hB ⟨t, ht⟩
  have ht' : t.toNNReal = (⟨t, ht⟩ : ℝ≥0) := Real.toNNReal_of_nonneg ht
  simp only [brownianCoordinatesRealLp, ht']
  exact (Lp.coeFn_smul (Real.sqrt 2) _).trans (he.fun_comp (fun z ↦ Real.sqrt 2 • z))

theorem convexBrownianFuture_independent_past
    (X : Lp (EuclideanSpace ℝ ι) 2 P) (hX : X =ᵐ[P] fun ω ↦ ω.1.2) (a : ℝ≥0) :
    Indep ((inferInstance : MeasurableSpace (ι → ℝ≥0 → ℝ)).comap (convexBrownianFuture a))
      (lpLangevinPast P X (convexBrownianNoise U) (a : ℝ)) P := by
  let J := Option (Icc (0 : ℝ) (a : ℝ))
  let Φ : ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × (ι → ℝ≥0 → ℝ)) →
      J → EuclideanSpace ℝ ι := fun p j ↦ match j with
    | none => p.1.2
    | some t => Real.sqrt 2 • WithLp.toLp 2 (fun i ↦ p.2 i ⟨t, t.property.1⟩)
  have hΦ : Measurable Φ := by
    apply measurable_pi_iff.mpr
    intro j
    cases j with
    | none => exact measurable_snd.comp measurable_fst
    | some t =>
      have hm : Measurable (fun p : ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ×
          (ι → ℝ≥0 → ℝ)) ↦ fun i ↦ p.2 i (⟨(t : ℝ), t.property.1⟩ : ℝ≥0)) := by
        fun_prop
      exact (((WithLp.measurable_toLp 2 _).comp hm).const_smul (Real.sqrt 2))
  let Q := CanonicalBrownian.vectorProbability ι
  let F (ω : CanonicalBrownian.VectorSample ι) (i : ι) (t : ℝ≥0) :=
    CanonicalBrownian.coordinate i (a + t) ω - CanonicalBrownian.coordinate i a ω
  let G (ω : CanonicalBrownian.VectorSample ι) (i : ι) (t : ℝ≥0) :=
    CanonicalBrownian.coordinate i (min t a) ω
  have hF : Measurable F := measurable_pi_iff.mpr (fun i ↦ measurable_pi_iff.mpr (fun t ↦
    ((CanonicalBrownian.process_measurable _).comp (measurable_pi_apply i)).sub
    ((CanonicalBrownian.process_measurable _).comp (measurable_pi_apply i))))
  have hG : Measurable G := measurable_pi_iff.mpr (fun i ↦ measurable_pi_iff.mpr (fun t ↦
    (CanonicalBrownian.process_measurable _).comp (measurable_pi_apply i)))
  let := (convexDiagonalGibbs U).isProbabilityMeasure
  have hIndep := WassersteinMixing.indepFun_future_initial_past
    (convexDiagonalGibbs U).joint Q F G hF hG
    (WassersteinMixing.canonicalBrownian_future_past_independent _ a)
  have hind := hIndep.comp (φ := id) (ψ := Φ) measurable_id hΦ
  let Y : J → ConvexBrownianSpace ι → EuclideanSpace ℝ ι := fun j ↦ match j with
    | none => X
    | some t => convexBrownianNoise U t
  have he : ∀ j : J,
      (fun ω : ConvexBrownianSpace ι ↦ Φ (ω.1, G ω.2) j) =ᵐ[P] Y j := by
    intro j
    cases j with
    | none => exact hX.symm
    | some t =>
      have ht : min (⟨(t : ℝ), t.property.1⟩ : ℝ≥0) a = ⟨(t : ℝ), t.property.1⟩ :=
        min_eq_left (by exact_mod_cast t.property.2)
      simpa only [Φ, Y, G, ht, convexBrownianCoordinate, brownianCoordinates] using
        (convexBrownianNoise_coe U t t.property.1).symm
  have hactual := hind.process_congr_right he
  change Indep ((inferInstance : MeasurableSpace (ι → ℝ≥0 → ℝ)).comap (convexBrownianFuture a))
    ((inferInstance : MeasurableSpace (J → EuclideanSpace ℝ ι)).comap (fun ω j ↦ Y j ω)) P at hactual
  change Indep _ ((⨆ j : J, (inferInstance : MeasurableSpace (EuclideanSpace ℝ ι)).comap
      (fun f : J → EuclideanSpace ℝ ι ↦ f j)).comap (fun ω j ↦ Y j ω)) _ at hactual
  rw [MeasurableSpace.comap_iSup, iSup_option] at hactual
  simp only [MeasurableSpace.comap_comp, Function.comp_def, Y] at hactual
  exact hactual

theorem convexBrownianNoise_shift_coe (a : ℝ≥0) (s : ℝ) (hs : 0 ≤ s) :
    brownianLangevinNoise P B hB a s =ᵐ[P]
      fun ω ↦ Real.sqrt 2 • WithLp.toLp 2 (fun i ↦ convexBrownianFuture a ω i s.toNNReal) := by
  have htime : ((a : ℝ) + s).toNNReal = a + s.toNNReal := by
    ext
    simp only [Real.coe_toNNReal _ (add_nonneg a.coe_nonneg hs), NNReal.coe_add,
      Real.coe_toNNReal _ hs]
  unfold brownianLangevinNoise brownianCoordinatesRealLp
  rw [htime, Real.toNNReal_coe]
  filter_upwards [Lp.coeFn_smul (Real.sqrt 2)
      (brownianCoordinatesLp P B hB (a + s.toNNReal) - brownianCoordinatesLp P B hB a),
    Lp.coeFn_sub (brownianCoordinatesLp P B hB (a + s.toNNReal)) (brownianCoordinatesLp P B hB a),
    brownianCoordinatesLp_coe P B hB (a + s.toNNReal), brownianCoordinatesLp_coe P B hB a]
    with ω hsm hsub h1 h0
  simp only [Pi.smul_apply, Pi.sub_apply] at hsm hsub
  rw [hsm, hsub, h1, h0]
  congr 1

variable (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
  (X : Lp (EuclideanSpace ℝ ι) 2 (convexBrownianProbability U))
  (Y : ℝ → Lp (EuclideanSpace ℝ ι) 2 (convexBrownianProbability U))

/-- The deterministic Euler endpoint as a function of its state and raw input. -/
def convexEulerMap (h : ℝ) (n : ℕ)
    (p : EuclideanSpace ℝ ι × (ι → ℝ≥0 → ℝ)) : EuclideanSpace ℝ ι :=
  additiveEulerChain (gradient U) h p.1
    (fun s ↦ Real.sqrt 2 • WithLp.toLp 2 (fun i ↦ p.2 i s.toNNReal)) n

include hLip in
theorem convexEulerMap_measurable (h : ℝ) (n : ℕ) : Measurable (convexEulerMap U h n) := by
  have hn (s : ℝ) : Measurable (fun p : EuclideanSpace ℝ ι × (ι → ℝ≥0 → ℝ) ↦
      Real.sqrt 2 • WithLp.toLp 2 (fun i ↦ p.2 i s.toNNReal)) := by
    have hm : Measurable (fun p : EuclideanSpace ℝ ι × (ι → ℝ≥0 → ℝ) ↦
        fun i ↦ p.2 i s.toNNReal) := by fun_prop
    exact ((WithLp.measurable_toLp 2 _).comp hm).const_smul (Real.sqrt 2)
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    change Measurable (fun p ↦ convexEulerMap U h n p -
      h • gradient U (convexEulerMap U h n p) + _)
    exact (ih.sub ((hLip.continuous.measurable.comp ih).const_smul h)).add ((hn _).sub (hn _))

set_option maxHeartbeats 800000 in
/-- Actual restarted Euler approximations on the canonical probability space. -/
def convexShiftedEuler (a : ℝ≥0) (h : ℝ) (n : ℕ) : Lp (EuclideanSpace ℝ ι) 2 P :=
  additiveEulerChain (lpDrift P (gradient U) hLip) h (Y (a : ℝ)) (brownianLangevinNoise P B hB a) n

theorem convexShiftedEuler_coe (a : ℝ≥0) (h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    convexShiftedEuler U L hLip Y a h n =ᵐ[P]
      fun ω ↦ convexEulerMap U h n (Y a ω, convexBrownianFuture a ω) := by
  let Z := convexShiftedEuler U L hLip Y a h
  let D := lpDrift P (gradient U) hLip
  let N := brownianLangevinNoise P B hB a
  induction n with
  | zero => exact EventuallyEq.rfl
  | succ n ih =>
    have hnext := convexBrownianNoise_shift_coe U a (((n + 1 : ℕ) : ℝ) * h)
      (mul_nonneg (by positivity) hh)
    have hprev := convexBrownianNoise_shift_coe U a ((n : ℝ) * h)
      (mul_nonneg (by positivity) hh)
    have hstep : Z (n + 1) = Z n - h • D (Z n) +
        (N (((n + 1 : ℕ) : ℝ) * h) - N ((n : ℝ) * h)) := rfl
    change Z (n + 1) =ᵐ[P] _
    rw [hstep]
    filter_upwards [ih, lpDrift_coe P (gradient U) hLip (Z n), hnext, hprev,
      Lp.coeFn_add (Z n - h • D (Z n)) (N (((n + 1 : ℕ) : ℝ) * h) - N ((n : ℝ) * h)),
      Lp.coeFn_sub (Z n) (h • D (Z n)), Lp.coeFn_smul h (D (Z n)),
      Lp.coeFn_sub (N (((n + 1 : ℕ) : ℝ) * h)) (N ((n : ℝ) * h))]
      with ω hi hd hnext hprev hadd hsub hsm hnoise
    change Z n ω = _ at hi
    change (D (Z n)) ω = _ at hd
    change (N (((n + 1 : ℕ) : ℝ) * h)) ω = _ at hnext
    change (N ((n : ℝ) * h)) ω = _ at hprev
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at hadd hsub hsm hnoise
    rw [hadd, hsub, hsm, hnoise, hnext, hprev, hd, hi]
    rfl

variable {T : ℝ} (hY : Continuous Y)
variable (hEq : ∀ t ∈ Icc 0 T, Y t - X =
    -(∫ s in 0..t, lpDrift (convexBrownianProbability U) (gradient U) hLip (Y s)) +
      convexBrownianNoise U t)

include hY hEq in
theorem convexShiftedEuler_tendsto (a : ℝ≥0) (t : ℝ) (ht : 0 ≤ t) (hat : (a : ℝ) + t ≤ T) :
    Tendsto (fun j : ℕ ↦ convexShiftedEuler U L hLip Y a
      (t / ((j + 1 : ℕ) : ℝ)) (j + 1)) atTop (𝓝 (Y ((a : ℝ) + t))) := by
  apply lp_langevin_integral_euler_tendsto P U L hLip (Y a) _ _
    (brownianLangevinNoise_zero _ _ _ a) (hY.comp (continuous_const.add continuous_id)) t ht
  exact lp_brownian_integral_shift P U L hLip X B hB Y hY T hEq a t a.coe_nonneg ht hat

include hY hEq in
theorem convexDiffusion_adapted {a r : ℝ} (hr : 0 ≤ r) (hra : r ≤ a) (ha : a ≤ T) :
    AEStronglyMeasurable[lpLangevinPast P X (convexBrownianNoise U) a] (Y r) P :=
  lp_langevin_integral_naturalPast P U L hLip X (convexBrownianNoise U) Y
    (brownianLangevinNoise_continuous _ _ _ _) (brownianLangevinNoise_zero _ _ _ _)
    hY a (hr.trans hra) (fun t ht ↦ hEq t ⟨ht.1, ht.2.trans ha⟩) r ⟨hr, hra⟩

set_option maxHeartbeats 800000 in
/-- The state and the remaining Brownian increments generate the future. -/
@[instance_reducible] def convexStateFuture (a : ℝ≥0) : MeasurableSpace (ConvexBrownianSpace ι) :=
  (inferInstance : MeasurableSpace (EuclideanSpace ℝ ι)).comap (Y a) ⊔
  (inferInstance : MeasurableSpace (ι → ℝ≥0 → ℝ)).comap (convexBrownianFuture a)

theorem convexStateFuture_le (a : ℝ≥0) :
    convexStateFuture U Y a ≤ (inferInstance : MeasurableSpace (ConvexBrownianSpace ι)) :=
  sup_le (Lp.stronglyMeasurable (Y a)).measurable.comap_le (convexBrownianFuture_measurable a).comap_le

include hY hEq in
theorem convexDiffusion_future_measurable (a : ℝ≥0) (t : ℝ) (ht : 0 ≤ t)
    (hat : (a : ℝ) + t ≤ T) :
    AEStronglyMeasurable[convexStateFuture U Y a] (Y ((a : ℝ) + t)) P := by
  let m := convexStateFuture U Y a
  have hs : Measurable[m] (Y a : ConvexBrownianSpace ι → EuclideanSpace ℝ ι) :=
    measurable_iff_comap_le.mpr le_sup_left
  have hf : Measurable[m] (convexBrownianFuture (ι := ι) a) :=
    measurable_iff_comap_le.mpr le_sup_right
  apply (isClosed_aestronglyMeasurable (convexStateFuture_le U Y a)).mem_of_tendsto
    (convexShiftedEuler_tendsto U L hLip X Y hY hEq a t ht hat)
  refine Eventually.of_forall fun j ↦ ?_
  let h := t / ((j + 1 : ℕ) : ℝ)
  have hmeas := (convexEulerMap_measurable U L hLip h (j + 1)).comp (hs.prodMk hf)
  exact hmeas.stronglyMeasurable.aestronglyMeasurable.congr
    (convexShiftedEuler_coe U L hLip Y a h (div_nonneg ht (by positivity)) (j + 1)).symm

variable (hX : X =ᵐ[convexBrownianProbability U] fun ω ↦ ω.1.2)
  (hLaw : ∀ t ∈ Icc 0 T, (convexBrownianProbability U).map (Y t) = gibbsMeasure U)

include hY hEq hX hLaw in
/-- Each stationary cut state and its raw future have the same product law. -/
theorem convexState_future_joint (a : ℝ≥0) (ha : (a : ℝ) ≤ T) :
    (P).map (fun ω ↦ (Y a ω, convexBrownianFuture a ω)) =
      (gibbsMeasure U).prod ((P).map (convexBrownianFuture a)) := by
  have hAdapt := convexDiffusion_adapted U L hLip X Y hY hEq a.coe_nonneg le_rfl ha
  have hIndep := convexBrownianFuture_independent_past U X hX a
  have hs : (inferInstance : MeasurableSpace (EuclideanSpace ℝ ι)).comap
      (hAdapt.mk (Y a)) ≤ lpLangevinPast P X (convexBrownianNoise U) a :=
    hAdapt.stronglyMeasurable_mk.measurable.comap_le
  have hi : IndepFun (convexBrownianFuture a) (hAdapt.mk (Y a)) P :=
    indep_of_indep_of_le_right hIndep hs
  have hi' := hi.symm.congr hAdapt.ae_eq_mk.symm (EventuallyEq.rfl)
  rw [hi'.map_prod_eq_prod_map_map (Lp.aestronglyMeasurable _).aemeasurable
    (convexBrownianFuture_measurable a).aemeasurable, hLaw a ⟨a.coe_nonneg, ha⟩]

include hY hEq hX hLaw in
/-- Exact two-time laws of the constructed diffusion are homogeneous. -/
theorem convexDiffusion_pair_law (a b : ℝ≥0) (t : ℝ) (ht : 0 ≤ t)
    (hat : (a : ℝ) + t ≤ T) (hbt : (b : ℝ) + t ≤ T) :
    (P).map (fun ω ↦ (Y a ω, Y ((a : ℝ) + t) ω)) =
      (P).map (fun ω ↦ (Y b ω, Y ((b : ℝ) + t) ω)) := by
  let r : ℕ → ℝ := fun n ↦ t / ((n + 1 : ℕ) : ℝ)
  let A (c : ℝ≥0) (n : ℕ) (ω : ConvexBrownianSpace ι) :=
    (Y c ω, convexShiftedEuler U L hLip Y c (r n) (n + 1) ω)
  let Z (c : ℝ≥0) (ω : ConvexBrownianSpace ι) := (Y c ω, Y ((c : ℝ) + t) ω)
  have hm (c : ℝ≥0) (n : ℕ) : AEMeasurable (A c n) P :=
    (Lp.aestronglyMeasurable _).aemeasurable.prodMk (Lp.aestronglyMeasurable _).aemeasurable
  have hlim (c : ℝ≥0) (hc : (c : ℝ) + t ≤ T) : TendstoInMeasure P (A c) atTop (Z c) := by
    have he := tendstoInMeasure_of_tendsto_Lp
      (convexShiftedEuler_tendsto U L hLip X Y hY hEq c t ht hc)
    intro ε hε
    simpa only [A, Z, r, Prod.edist_eq, edist_self, zero_max] using he ε hε
  have hLawE (c : ℝ≥0) (hc : (c : ℝ) ≤ T) (n : ℕ) :
      (P).map (A c n) = ((gibbsMeasure U).prod ((P).map (convexBrownianFuture c))).map
        (fun p : EuclideanSpace ℝ ι × (ι → ℝ≥0 → ℝ) ↦
          (p.1, convexEulerMap U (r n) (n + 1) p)) := by
    rw [← convexState_future_joint U L hLip X Y hY hEq hX hLaw c hc,
      Measure.map_map (measurable_fst.prodMk (convexEulerMap_measurable U L hLip (r n) (n + 1)))
        ((Lp.stronglyMeasurable _).measurable.prodMk (convexBrownianFuture_measurable _))]
    apply Measure.map_congr
    filter_upwards [convexShiftedEuler_coe U L hLip Y c (r n)
      (by dsimp [r]; positivity) (n + 1)] with ω hw
    exact Prod.ext rfl hw
  have heq (n : ℕ) : (P).map (A a n) = (P).map (A b n) := by
    rw [hLawE a (by linarith) n, hLawE b (by linarith) n, convexBrownianFuture_law_eq U a b]
  have hda := (hlim a hat).tendstoInDistribution (hm a)
  have hdb := (hlim b hbt).tendstoInDistribution (hm b)
  have hdb' : TendstoInDistribution (A a) atTop (Z b) (fun _ ↦ P) P := by
    refine ⟨hm a, hdb.aemeasurable_limit, ?_⟩
    exact hdb.tendsto.congr' (Eventually.of_forall fun n ↦ Subtype.ext (heq n).symm)
  exact tendstoInDistribution_unique (A a) hda hdb'

include hY hEq hX in
theorem convexGradient_conditional_state_measurable (a : ℝ≥0) (t : ℝ) (ht : 0 ≤ t)
    (hat : (a : ℝ) + t ≤ T) :
    AEStronglyMeasurable[(inferInstance : MeasurableSpace (EuclideanSpace ℝ ι)).comap (Y a)]
      (condExpL2 (EuclideanSpace ℝ ι) ℝ
        (lpLangevinPast_le P X (convexBrownianNoise U) (a : ℝ))
        (lpDrift P (gradient U) hLip (Y ((a : ℝ) + t))) :
          Lp (EuclideanSpace ℝ ι) 2 P) P := by
  let m := lpLangevinPast P X (convexBrownianNoise U) (a : ℝ)
  letI : MeasurableSpace (ConvexBrownianSpace ι) := Prod.instMeasurableSpace
  have hm := lpLangevinPast_le P X (convexBrownianNoise U) (a : ℝ)
  let Z (n : ℕ) := convexShiftedEuler U L hLip Y a (t / ((n + 1 : ℕ) : ℝ)) (n + 1)
  have hZ := convexShiftedEuler_tendsto U L hLip X Y hY hEq a t ht hat
  have hlim := ((lpDrift_lipschitz P (gradient U) hLip).continuous.tendsto _).comp hZ
  apply WassersteinMixing.condExpL2_state_measurable_of_tendsto m P hm (Y a)
    ((Lp.stronglyMeasurable _).measurable)
    (fun n ↦ lpDrift P (gradient U) hLip (Z n)) _ hlim
  intro n
  let s := t / ((n + 1 : ℕ) : ℝ)
  let F : EuclideanSpace ℝ ι × (ι → ℝ≥0 → ℝ) → EuclideanSpace ℝ ι :=
    gradient U ∘ convexEulerMap U s (n + 1)
  have hF : StronglyMeasurable F :=
    (hLip.continuous.measurable.comp (convexEulerMap_measurable U L hLip s (n + 1))).stronglyMeasurable
  apply WassersteinMixing.condExpL2_independent_input_state_measurable m P hm
    (Y a) (convexBrownianFuture a)
    (convexDiffusion_adapted U L hLip X Y hY hEq a.coe_nonneg le_rfl (by linarith))
    (convexBrownianFuture_measurable a) (convexBrownianFuture_independent_past U X hX a) _ F hF
  refine (lpDrift_coe P (gradient U) hLip (Z n)).trans ?_
  filter_upwards [convexShiftedEuler_coe U L hLip Y a s (div_nonneg ht (by positivity)) (n + 1)]
    with ω hω
  exact congrArg (gradient U) hω

end Actual

end ULA.Convex
