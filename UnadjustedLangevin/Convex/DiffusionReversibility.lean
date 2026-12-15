import UnadjustedLangevin.GibbsStationarity
import WassersteinMixing.SemigroupAnchoredMALALaw
import Mathlib.MeasureTheory.Measure.Portmanteau

set_option linter.style.header false

/-! # Reversible limits on the stationary Brownian source -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology unitInterval

namespace ULA.Convex

variable {Ω H : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Reversibility of anchored laws is preserved by a first-moment limit
of their second coordinates on the same probability space. -/
theorem map_anchored_swap_eq_of_expected_distance_tendsto
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → H) (M : ℕ → Ω → H)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hM : ∀ j, AEMeasurable (M j) P)
    (hIntegrable : ∀ j, Integrable (fun ω ↦ ‖M j ω - Y ω‖) P)
    (hLimit : Tendsto (fun j ↦ ∫ ω, ‖M j ω - Y ω‖ ∂P) atTop (𝓝 0))
    (hSwap : ∀ j, (P.map (fun ω ↦ (X ω, M j ω))).map Prod.swap =
      P.map (fun ω ↦ (X ω, M j ω))) :
    (P.map (fun ω ↦ (X ω, Y ω))).map Prod.swap = P.map (fun ω ↦ (X ω, Y ω)) := by
  let μ (j : ℕ) : ProbabilityMeasure (H × H) :=
    ⟨P.map (fun ω ↦ (X ω, M j ω)),
      (Measure.isProbabilityMeasure_map_iff (hX.prodMk (hM j))).mpr inferInstance⟩
  let ν : ProbabilityMeasure (H × H) :=
    ⟨P.map (fun ω ↦ (X ω, Y ω)),
      (Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance⟩
  have hμ : Tendsto μ atTop (𝓝 ν) := by
    apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    rintro f ⟨C, hC⟩ ⟨L, hL⟩
    have hMeas : AEStronglyMeasurable f (P.map (fun ω ↦ (X ω, Y ω))) :=
      hL.continuous.measurable.aestronglyMeasurable
    have hBound (p : H × H) : ‖f p‖ ≤ C + ‖f (0, 0)‖ := calc
      _ = ‖f p - f (0, 0) + f (0, 0)‖ := by rw [sub_add_cancel]
      _ ≤ ‖f p - f (0, 0)‖ + ‖f (0, 0)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (by simpa only [dist_eq_norm] using hC p (0, 0)) le_rfl
    have hLeft (j : ℕ) : Integrable (fun ω ↦ f (X ω, M j ω)) P :=
      Integrable.of_bound
        (hL.continuous.measurable.aemeasurable.comp_aemeasurable (hX.prodMk (hM j))
          ).aestronglyMeasurable _ (Eventually.of_forall fun ω ↦ hBound _)
    have hRight : Integrable (fun ω ↦ f (X ω, Y ω)) P :=
      Integrable.of_bound
        (hL.continuous.measurable.aemeasurable.comp_aemeasurable (hX.prodMk hY)
          ).aestronglyMeasurable _ (Eventually.of_forall fun ω ↦ hBound _)
    have hDiff (j : ℕ) :
        ‖(∫ p, f p ∂(μ j : Measure (H × H))) - (∫ p, f p ∂(ν : Measure (H × H)))‖ ≤
          (L : ℝ) * ∫ ω, ‖M j ω - Y ω‖ ∂P := by
      change ‖(∫ p, f p ∂P.map (fun ω ↦ (X ω, M j ω))) -
        (∫ p, f p ∂P.map (fun ω ↦ (X ω, Y ω)))‖ ≤ _
      rw [integral_map (hX.prodMk (hM j)) hL.continuous.measurable.aestronglyMeasurable,
        integral_map (hX.prodMk hY) hMeas, ← integral_sub (hLeft j) hRight]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      apply integral_mono ((hLeft j).sub hRight).norm ((hIntegrable j).const_mul (L : ℝ))
      intro ω
      have hDist : dist (X ω, M j ω) (X ω, Y ω) = ‖M j ω - Y ω‖ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
      simpa only [hDist, dist_eq_norm, Pi.sub_apply] using hL.dist_le_mul (X ω, M j ω) (X ω, Y ω)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ ↦ norm_nonneg _) hDiff
    simpa only [mul_zero] using hLimit.const_mul (L : ℝ)
  let swap : ProbabilityMeasure (H × H) → ProbabilityMeasure (H × H) :=
    fun μ ↦ μ.map Prod.swap
  have hFixed (j : ℕ) : swap (μ j) = μ j := by
    apply ProbabilityMeasure.toMeasure_injective
    exact hSwap j
  have hContinuous : Continuous swap := ProbabilityMeasure.continuous_map continuous_swap
  have hTendsto : Tendsto μ atTop (𝓝 (swap ν)) := by
    exact (hContinuous.continuousAt.tendsto.comp hμ).congr (fun j ↦ hFixed j)
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hTendsto hμ)

open ULA.Hilbert WassersteinMixing in
/-- The initial/endpoint law of a Gibbs-started integral solution is symmetric.
The actual Brownian Euler grid and exactly reversible MALA powers share the
same Gaussian innovations on the independent uniform extension. -/
theorem lp_langevin_gibbs_pair_swap_of_nonexpansive {ι : Type*} [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : EuclideanSpace ℝ ι → ℝ) (L : ℝ≥0) [IsProbabilityMeasure (gibbsMeasure U)]
    (hU : Differentiable ℝ U) (hLip : LipschitzWith L (gradient U))
    (hCube : Integrable
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ malaAmplitude U p.1 p.2 ^ 3)
      (malaPairMeasure U))
    (δ : ℝ) (hδ : 0 < δ)
    (hProposal : ∀ h : ℝ, 0 ≤ h → h ≤ δ → ∀ x y ξ,
      ‖malaProposal U h x ξ - malaProposal U h y ξ‖ ≤ ‖x-y‖)
    (X : Lp (EuclideanSpace ℝ ι) 2 P) (hX : P.map X = gibbsMeasure U)
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hScalar : ∀ h : ℝ, 0 < h → iIndepFun (fun p : ℕ × ι ↦
      fun ω ↦ brownianEulerNoise P B hB h p.1 ω p.2) P)
    (hIndep : ∀ h : ℝ, 0 < h → IndepFun X
      (fun ω n ↦ brownianEulerNoise P B hB h n ω) P)
    (Y : ℝ → Lp (EuclideanSpace ℝ ι) 2 P) (hY : Continuous Y)
    (T : ℝ) (hT : 0 < T)
    (hYe : ∀ t ∈ Icc 0 T, Y t - X =
      -(∫ s in 0..t, lpDrift P (gradient U) hLip (Y s)) +
        brownianLangevinNoise P B hB 0 t) :
    (P.map (fun ω ↦ (X ω, Y T ω))).map Prod.swap = P.map (fun ω ↦ (X ω, Y T ω)) := by
  let E := EuclideanSpace ℝ ι
  let _ : MeasurableSub₂ E := inferInstanceAs (MeasurableSub₂ (EuclideanSpace ℝ ι))
  let V := Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure I))
  let A := P.prod V
  let hs : MeasurePreserving (Prod.fst : Ω × (ℕ → I) → Ω) A P :=
    measurePreserving_fst
  let r (j : ℕ) : ℝ := T / ((j + 1 : ℕ) : ℝ)
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hMesh : Tendsto r atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_div_atTop_nhds_zero_nat T)
  let G (j : ℕ) := brownianEulerNoise P B hB (r j)
  let input (j : ℕ) (p : Ω × (ℕ → I)) : E × (ℕ → E × I) :=
    (X p.1, fun n ↦ (G j n p.1, p.2 n))
  have hXm : AEMeasurable X P := (Lp.aestronglyMeasurable X).aemeasurable
  have hG (j n : ℕ) : AEMeasurable (G j n) P := (Lp.aestronglyMeasurable _).aemeasurable
  have hInput (j : ℕ) : AEMeasurable (input j) A :=
    hXm.comp_fst.prodMk (aemeasurable_pi_iff.mpr fun n ↦
      (hG j n).comp_fst.prodMk (by fun_prop))
  have hInputLaw (j : ℕ) : A.map (input j) = (gibbsMeasure U).prod
      (Measure.infinitePi fun _ : ℕ ↦ (RandomMALA.innovationLaw (E := E))) := by
    have hCoord := fun n i ↦ sourceEulerNoise_coordinateLaw P B hB (r j) (hr j) n i
    have hNoise := gaussianInnovations_pathLaw P (fun n ω ↦ G j n ω)
      (hG j) hCoord (hScalar (r j) (hr j))
    have hj := (hIndep (r j) (hr j)).map_prod_eq_prod_map_map hXm
      (aemeasurable_pi_iff.mpr (hG j))
    rw [hX, hNoise] at hj
    exact augment_initial_noise_law P (gibbsMeasure U) (stdGaussian E) volume
      X (fun ω n ↦ G j n ω) hXm (aemeasurable_pi_iff.mpr (hG j)) hj
  let state (j : ℕ) (p : Ω × (ℕ → I)) : E × E :=
    noiseDrivenChain (RandomMALA.update U (r j)) ((input j p).1, (input j p).1)
      (input j p).2 (j + 1)
  have hMap (j : ℕ) (F : E × E → E × I → E × E)
      (hF : Measurable (Function.uncurry F)) (i : E → E × E) (hi : Measurable i) :
      A.map (fun p ↦ noiseDrivenChain F (i (input j p).1) (input j p).2 (j + 1)) =
        chainLaw F ((gibbsMeasure U).map i)
          (Measure.infinitePi fun _ : ℕ ↦ RandomMALA.innovationLaw) (j + 1) := by
    let f (p : E × (ℕ → E × I)) := noiseDrivenChain F (i p.1) p.2 (j + 1)
    have hf : Measurable f := (noiseDrivenChain_measurable F hF (j + 1)).comp
      ((hi.comp measurable_fst).prodMk measurable_snd)
    change A.map (f ∘ input j) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (hInput j), hInputLaw]
    unfold chainLaw
    have hprod := Measure.map_prod_map (gibbsMeasure U)
      (Measure.infinitePi (fun _ : ℕ ↦ RandomMALA.innovationLaw (E := E))) hi measurable_id
    simp only [Measure.map_id] at hprod
    rw [hprod, Measure.map_map (noiseDrivenChain_measurable F hF _) (by fun_prop)]
    rfl
  have hState (j : ℕ) : AEMeasurable (state j) A :=
    ((noiseDrivenChain_measurable _ (RandomMALA.update_measurable U (r j) L hU hLip) (j + 1)).comp
      ((measurable_fst.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
        |>.comp_aemeasurable (hInput j)
  have hLaw (j : ℕ) : A.map (state j) = malaCoupledChain U (r j) (gibbsMeasure U) (j + 1) := by
    exact (hMap j _ (RandomMALA.update_measurable U (r j) L hU hLip)
      (fun x ↦ (x, x)) (by fun_prop)).trans
      (RandomMALA.chainLaw_eq_coupledChain U (r j) L hU hLip _ _)
  have hAnchor (j : ℕ) : A.map (fun p ↦ (X p.1, (state j p).2)) =
      MALAStationaryPair.explicitPowerJointLaw U (r j) (j + 1) := by
    have ha := hMap j _ (RandomMALA.anchoredUpdate_measurable U (r j) L hU hLip)
      (fun x ↦ (x, x)) (by fun_prop)
    rw [RandomMALA.anchored_chainLaw U (r j) L hU hLip] at ha
    exact (Measure.map_congr (Eventually.of_forall fun p ↦
      (RandomMALA.anchored_chain_eq U (r j) (X p.1) (input j p).2 (j + 1)).symm)).trans ha
  let W (j : ℕ) := lpChain P U (r j) hLip X (G j) (j + 1)
  have hEuler (j : ℕ) :
      (fun p ↦ (state j p).1) =ᵐ[A] fun p ↦ W j p.1 := by
    have he := hilbert_lpChain_coe P U (r j) L hLip X (G j) (j + 1)
    filter_upwards [hs.quasiMeasurePreserving.ae_eq_comp he] with p hp
    exact (RandomMALA.chain_fst U (r j) (X p.1, X p.1) (input j p).2 (j + 1)).trans hp.symm
  have hW : Tendsto W atTop (𝓝 (Y T)) := by
    have he := lp_langevin_integral_euler_tendsto P U L hLip X
      (brownianLangevinNoise P B hB 0) Y (brownianLangevinNoise_zero P B hB 0) hY T hT.le hYe
    exact he.congr (fun j ↦ brownian_additiveEulerChain_eq_lpChain P U (r j) L hLip X B hB
      (hr j) (j + 1))
  have hDistance (j : ℕ) (h1 : r j ≤ 1) (hStable : r j ≤ δ) :
      Integrable (fun p ↦ ‖(state j p).1 - (state j p).2‖) A ∧
        (∫ p, ‖(state j p).1 - (state j p).2‖ ∂A) ≤
          T * malaRejectionConstant U L * Real.sqrt (r j) := by
    obtain ⟨hi, hb⟩ := malaCoupledChain_distance_of_nonexpansive U (r j) L
      (hr j) h1 hU hLip hCube (hProposal _ (hr j).le hStable)
      (malaOneStep_gibbs_invariant U (r j) L (hr j) hU hLip) (j + 1)
    rw [← hLaw j] at hi hb
    refine ⟨hi.comp_aemeasurable (hState j), ?_⟩
    rw [integral_map (hState j) (by fun_prop)] at hb
    convert hb using 1
    dsimp [r]
    push_cast
    field_simp
  have hSmall : 0 < min (1 : ℝ) δ := lt_min (by norm_num) hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hMesh.eventually (gt_mem_nhds hSmall))
  let M (j : ℕ) (p : Ω × (ℕ → I)) := (state (j + N) p).2
  have hD (j : ℕ) := hDistance (j + N) ((hN _ (by omega)).le.trans (min_le_left _ _))
    ((hN _ (by omega)).le.trans (min_le_right _ _))
  have hWD (j : ℕ) :
      Integrable (fun p : Ω × (ℕ → I) ↦ ‖W (j + N) p.1 - Y T p.1‖) A ∧
      (∫ p : Ω × (ℕ → I), ‖W (j + N) p.1 - Y T p.1‖ ∂A) ≤ ‖W (j + N) - Y T‖ := by
    let Z := W (j + N) - Y T
    have he : (fun p : Ω × (ℕ → I) ↦ ‖W (j + N) p.1 - Y T p.1‖) =ᵐ[A]
        fun p ↦ ‖Z p.1‖ :=
      (hs.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub _ _).symm).fun_comp norm
    have hIZ := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.memLp Z)
    have hMapped : Integrable (fun ω ↦ ‖Z ω‖) (A.map Prod.fst) := by
      rw [hs.map_eq]
      exact hIZ.norm
    refine ⟨(hMapped.comp_aemeasurable measurable_fst.aemeasurable).congr he.symm, ?_⟩
    rw [integral_congr_ae he, ← integral_map measurable_fst.aemeasurable
      hMapped.aestronglyMeasurable, hs.map_eq]
    have h := ENNReal.toReal_mono (Lp.eLpNorm_ne_top Z)
      (eLpNorm_le_eLpNorm_of_exponent_le (μ := P) (f := Z) (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    rw [eLpNorm_one_eq_lintegral_enorm hIZ.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hIZ,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ← Lp.norm_def] at h
    exact h
  have hME (j : ℕ) : Integrable (fun p ↦ ‖M j p - Y T p.1‖) A ∧
      (∫ p, ‖M j p - Y T p.1‖ ∂A) ≤
        T * malaRejectionConstant U L * Real.sqrt (r (j + N)) + ‖W (j + N) - Y T‖ := by
    have hb : ∀ᵐ p ∂A, ‖M j p - Y T p.1‖ ≤
        ‖(state (j + N) p).1 - (state (j + N) p).2‖ + ‖W (j + N) p.1 - Y T p.1‖ := by
      filter_upwards [hEuler (j + N)] with p hp
      rw [← hp, norm_sub_rev (state (j + N) p).1]
      calc
        ‖M j p - Y T p.1‖ =
            ‖(M j p - (state (j + N) p).1) + ((state (j + N) p).1 - Y T p.1)‖ := by
          rw [sub_add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    have hi := (hD j).1.add (hWD j).1
    have hm := ((hState (j + N)).snd.sub
      (Lp.aestronglyMeasurable (Y T)).aemeasurable.comp_fst).norm.aestronglyMeasurable
    have hm' : Integrable (fun p ↦ ‖M j p - Y T p.1‖) A := hi.mono' hm (by
      filter_upwards [hb] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ‖M j p - Y T p.1‖ from norm_nonneg _)]
      exact hp)
    refine ⟨hm', (integral_mono_ae hm' hi hb).trans ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add (hD j).1 (hWD j).1]
    exact add_le_add (hD j).2 (hWD j).2
  have hCost : Tendsto (fun j ↦ ∫ p, ‖M j p - Y T p.1‖ ∂A) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun j ↦ (hME j).2)
    have hR := (Real.continuous_sqrt.tendsto 0).comp (hMesh.comp (tendsto_add_atTop_nat N))
    have hE := (tendsto_iff_norm_sub_tendsto_zero.mp (hW.comp (tendsto_add_atTop_nat N)))
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero, add_zero] using
      (hR.const_mul (T * malaRejectionConstant U L)).add hE
  have hSym := map_anchored_swap_eq_of_expected_distance_tendsto A
    (fun p ↦ X p.1) (fun p ↦ Y T p.1) M hXm.comp_fst
    (Lp.aestronglyMeasurable (Y T)).aemeasurable.comp_fst (fun j ↦ (hState (j + N)).snd)
    (fun j ↦ (hME j).1) hCost (fun j ↦ by
      rw [hAnchor (j + N)]
      exact MALAStationaryPair.explicitPowerJointLaw_swap U (r (j + N)) L
        (hr (j + N)) hU hLip (j + N + 1))
  rw [show A.map (fun p ↦ (X p.1, Y T p.1)) = P.map (fun ω ↦ (X ω, Y T ω)) by
    change A.map ((fun ω ↦ (X ω, Y T ω)) ∘ Prod.fst) = _
    have hp : AEMeasurable (fun ω ↦ (X ω, Y T ω)) (A.map Prod.fst) := by
      rw [hs.map_eq]
      exact hXm.prodMk (Lp.aestronglyMeasurable _).aemeasurable
    rw [← AEMeasurable.map_map_of_aemeasurable hp measurable_fst.aemeasurable, hs.map_eq]] at hSym
  exact hSym

end ULA.Convex
