import UnadjustedLangevin.Convex.BlockMinorization
import UnadjustedLangevin.Convex.Invariant
import UnadjustedLangevin.Convex.WeightedContraction
import UnadjustedLangevin.MarkovLaw
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

set_option linter.style.header false

/-! # The synchronous Gaussian Euler recursion and its tangent -/

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ULA.Convex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- The canonical infinite sequence of independent standard Gaussian innovations. -/
def synchronousGaussian : Measure (ℕ → H) :=
  Measure.infinitePi (fun _ : ℕ ↦ stdGaussian H)

instance synchronousGaussian_isProbability : IsProbabilityMeasure (synchronousGaussian (H := H)) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

/-- The position recursion evaluated with the given common Gaussian innovations. -/
def synchronousPosition (U : H → ℝ) (h : ℝ) (x : H) (w : ℕ → H) (n : ℕ) : H :=
  noiseDrivenChain (malaProposal U h) x w n

theorem synchronousPosition_measurable (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (h : ℝ) (n : ℕ) :
    Measurable (fun p : H × (ℕ → H) ↦ synchronousPosition U h p.1 p.2 n) :=
  noiseDrivenChain_measurable _ (malaProposal_measurable U h L hLip) n

/-- The common-noise endpoint map realizes the original ULA law for every initial law. -/
theorem synchronousPosition_map (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (h : ℝ) (n : ℕ)
    (μ : Measure H) [IsProbabilityMeasure μ] :
    (μ.prod synchronousGaussian).map (fun p ↦ synchronousPosition U h p.1 p.2 n) =
      (ulaLawStep U h)^[n] μ := by
  change chainLaw (malaProposal U h) μ synchronousGaussian n = _
  rw [synchronousGaussian, chainLaw_eq_markovLaws _ (malaProposal_measurable U h L hLip)]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [markovLaws, Function.iterate_succ_apply', ih]
    rfl

/-- The fixed-start version of the canonical law identity. -/
theorem synchronousPosition_map_dirac (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (h : ℝ) (n : ℕ) (x : H) :
    synchronousGaussian.map (fun w ↦ synchronousPosition U h x w n) =
      (ulaLawStep U h)^[n] (Measure.dirac x) := by
  rw [← synchronousPosition_map U L hLip h n (Measure.dirac x)]
  have hm : Measurable (Prod.mk x : (ℕ → H) → H × (ℕ → H)) :=
    measurable_const.prodMk measurable_id
  rw [Measure.dirac_prod, Measure.map_map (synchronousPosition_measurable U L hLip h n) hm]
  rfl

/-- At every strictly positive step the position law is absolutely continuous. -/
theorem ulaLawStep_absolutelyContinuous (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h) (μ : Measure H) :
    ulaLawStep U h μ ≪ (volume : Measure H) := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hsnull
  rw [ulaLawStep, Measure.map_apply (malaProposal_measurable U h L hLip) hs,
    Measure.prod_apply ((malaProposal_measurable U h L hLip) hs)]
  have hzero (x : H) :
      (stdGaussian H) ((Prod.mk x) ⁻¹' ((fun p : H × H ↦ malaProposal U h p.1 p.2) ⁻¹' s)) = 0 := by
    change (stdGaussian H) ((malaProposal U h x) ⁻¹' s) = 0
    rw [← Measure.map_apply (show Measurable (malaProposal U h x) by
      exact (malaProposal_measurable U h L hLip).comp (measurable_const.prodMk measurable_id)) hs]
    exact (by
      change ((stdGaussian H).map (fun ξ ↦ x - h • gradient U x + Real.sqrt (2 * h) • ξ)) s = 0
      rw [ula_proposal_radial_density U h hh x]
      exact (withDensity_absolutelyContinuous _ _) hsnull)
  simp_rw [hzero]
  simp

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
/-- For a fixed noise path the position recursion is nonexpansive in its start. -/
theorem synchronousPosition_nonexpansive (U : H → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (h : ℝ) (hh : 0 ≤ h) (hhL : (L : ℝ) * h ≤ 2)
    (w : ℕ → H) (n : ℕ) :
    LipschitzWith 1 (fun x ↦ synchronousPosition U h x w n) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact (convex_proposal_nonexpansive U L hconv hU hLip hh hhL
      (synchronousPosition U h x w n) (synchronousPosition U h y w n) (w n)).trans ih

/-- The tangent paired with the actual position uses the derivative of its drift. -/
def synchronousTangentStep (U : H → ℝ) (h : ℝ) (p : H × H) (ξ : H) : H × H :=
  (malaProposal U h p.1 ξ, p.2 - h • fderiv ℝ (gradient U) p.1 p.2)

theorem synchronousTangentStep_measurable (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (h : ℝ) :
    Measurable (Function.uncurry (synchronousTangentStep U h)) := by
  have hΦ := malaProposal_measurable U h L hLip
  have hF := (measurable_fderiv (𝕜 := ℝ) (f := gradient U)).comp
    (measurable_fst.fst : Measurable (fun p : (H × H) × H ↦ p.1.1))
  change Measurable (fun p : (H × H) × H ↦
    (malaProposal U h p.1.1 p.2, p.1.2 - h • fderiv ℝ (gradient U) p.1.1 p.1.2))
  have heval : Measurable (fun p : (H →L[ℝ] H) × H ↦ p.1 p.2) :=
    (continuous_fst.clm_apply continuous_snd).measurable
  exact (hΦ.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
    (measurable_fst.snd.sub ((heval.comp (hF.prodMk measurable_fst.snd)).const_smul h))

/-- The tangent recursion is evaluated alongside the same noisy position path. -/
def synchronousTangent (U : H → ℝ) (h : ℝ) (x u : H) (w : ℕ → H) (n : ℕ) : H :=
  (noiseDrivenChain (synchronousTangentStep U h) (x, u) w n).2

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
theorem synchronousTangent_fst (U : H → ℝ) (h : ℝ) (x u : H) (w : ℕ → H) (n : ℕ) :
    (noiseDrivenChain (synchronousTangentStep U h) (x, u) w n).1 =
      synchronousPosition U h x w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change malaProposal U h _ _ = malaProposal U h _ _
    rw [ih]
    rfl

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
@[simp] theorem synchronousTangent_zero (U : H → ℝ) (h : ℝ) (x u : H) (w : ℕ → H) :
    synchronousTangent U h x u w 0 = u := rfl

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
@[simp] theorem synchronousTangent_succ (U : H → ℝ) (h : ℝ) (x u : H) (w : ℕ → H) (n : ℕ) :
    synchronousTangent U h x u w (n + 1) =
      synchronousTangent U h x u w n -
        h • fderiv ℝ (gradient U) (synchronousPosition U h x w n) (synchronousTangent U h x u w n) := by
  change _ - h • fderiv ℝ (gradient U) _ _ = _
  rw [synchronousTangent_fst]
  rfl

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
/-- Differentiating the initial position along a line gives the realized tangent. -/
theorem synchronousPosition_line_hasDerivAt (U : H → ℝ) (h : ℝ) (x u : H)
    (w : ℕ → H) (t : ℝ) (n : ℕ)
    (hdiff : ∀ i < n, DifferentiableAt ℝ (gradient U)
      (synchronousPosition U h (x + t • u) w i)) :
    HasDerivAt (fun s : ℝ ↦ synchronousPosition U h (x + s • u) w n)
      (synchronousTangent U h (x + t • u) u w n) t := by
  induction n with
  | zero =>
    simpa [synchronousPosition] using ((hasDerivAt_id t).smul_const u).const_add x
  | succ n ih =>
    have hpos := ih (fun i hi ↦ hdiff i (Nat.lt_succ_of_lt hi))
    have hgrad := ((hdiff n (Nat.lt_succ_self n)).hasFDerivAt).comp_hasDerivAt t hpos
    simpa [synchronousPosition, malaProposal, synchronousTangent_succ] using
      (hpos.sub (hgrad.const_smul h)).add_const (Real.sqrt (2 * h) • w n)

/-- Every positive-time position is almost surely a differentiability point of the gradient. -/
theorem synchronousPosition_ae_gradient_diff (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h) (x : H) (n : ℕ) :
    ∀ᵐ w ∂synchronousGaussian, DifferentiableAt ℝ (gradient U)
      (synchronousPosition U h x w (n + 1)) := by
  have hmap := synchronousPosition_map_dirac U L hLip h (n + 1) x
  have habs : (synchronousGaussian.map (fun w ↦ synchronousPosition U h x w (n + 1))) ≪
      (volume : Measure H) := by
    rw [hmap, Function.iterate_succ_apply']
    exact ulaLawStep_absolutelyContinuous U L hLip hh _
  have hm : Measurable (fun w ↦ synchronousPosition U h x w (n + 1)) :=
    (synchronousPosition_measurable U L hLip h (n + 1)).comp
      (measurable_const.prodMk measurable_id)
  exact ae_of_ae_map hm.aemeasurable (habs.ae_le hLip.ae_differentiableAt)

theorem synchronousTangent_measurable (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (h : ℝ) (n : ℕ) :
    Measurable (fun p : (H × H) × (ℕ → H) ↦ synchronousTangent U h p.1.1 p.1.2 p.2 n) :=
  measurable_snd.comp
    (noiseDrivenChain_measurable _ (synchronousTangentStep_measurable U L hLip h) n)

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
/-- A positive time step within the smoothness limit cannot expand the tangent. -/
theorem synchronousTangent_norm_sq_le (U : H → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (h : ℝ) (hh : 0 ≤ h) (hhL : h * (L : ℝ) ≤ 1)
    (x u : H) (w : ℕ → H) (n : ℕ) :
    ‖synchronousTangent U h x u w n‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let z := synchronousPosition U h x w n
    let v := synchronousTangent U h x u w n
    let A := fderiv ℝ (gradient U) z
    have hp := convex_gradient_fderiv_inner_nonneg U L hL hconv hU hLip z v
    have hc := convex_gradient_fderiv_cocoercive U L hconv hU hLip z v
    have hdis := tangent_euler_step_dissipation A.toLinearMap v hh hhL hp hc
    rw [synchronousTangent_succ]
    change h * ⟪v, A v⟫ ≤ ‖v‖ ^ 2 - ‖v - h • A v‖ ^ 2 at hdis
    exact (sub_nonneg.mp ((mul_nonneg hh (show 0 ≤ ⟪v, A v⟫ from hp)).trans hdis)).trans ih

/-- The squared-distance loss supplied by integrated curvature and a block density lower bound. -/
def convexULABlockLoss (L η κ : ℝ) : ℝ := min (1 / 2) (κ * η / (3 * (2 + 8 * L ^ 2)))

/-- The common Gaussian path realizes the weighted block tangent estimate.
Only the compact law minorization and radial drift estimates enter this step. -/
theorem synchronousTangent_weighted_block_explicit (U : H → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (V : H → ℝ) (hV₀ : 0 ≤ V)
    (c : H) (R η κ γ B S : ℝ) (hη : 0 < η) (hκ : 0 < κ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hB : 0 ≤ B) (hS : 0 < S)
    (hSlarge : B < (1 - γ) * S)
    (hcurv : ∀ u : H, η * ‖u‖ ^ 2 ≤ ∫ x in closedBall c R,
      ⟪u, fderiv ℝ (gradient U) x u⟫) :
    let δ := convexULABlockLoss L η κ
    let β := convexTangentWeight γ B S δ
    let q := convexTangentRate γ B S δ
    0 < β ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ (h : ℝ) (_hh : 0 ≤ h) (_hhL : h * (L : ℝ) ≤ 1) (m : ℕ)
        (_hmTime : (m : ℝ) * h ≤ 2) (I : Finset ℕ) (_hI : I ⊆ Finset.range m)
        (_hITime : (1 : ℝ) / 3 ≤ h * I.card)
        (x u : H),
        (V x ≤ S → ∀ i ∈ I, ENNReal.ofReal κ • volume.restrict (closedBall c R) ≤
          (ulaLawStep U h)^[i] (Measure.dirac x)) →
        Integrable (fun w ↦ V (synchronousPosition U h x w m)) synchronousGaussian →
        (∫ w, V (synchronousPosition U h x w m) ∂synchronousGaussian) ≤ γ * V x + B →
        (∫ w, (1 + β * V (synchronousPosition U h x w m)) *
          ‖synchronousTangent U h x u w m‖ ^ 2 ∂synchronousGaussian) ≤
          q * (1 + β * V x) * ‖u‖ ^ 2 := by
  let δ := convexULABlockLoss L η κ
  have hdpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hdle : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨hβ, hq, hq₁, hcontract⟩ := convex_tangent_lyapunov_weight_contract_explicit
    (Ω := ℕ → H) (H := H) hγ₀ hγ₁ hB hS hSlarge hdpos hdle
  refine ⟨hβ, hq, hq₁, ?_⟩
  intro h hh hhL m hmTime I hI hITime x u hlower hInt hDrift
  let X (i : ℕ) (w : ℕ → H) := synchronousPosition U h x w i
  let v (i : ℕ) (w : ℕ → H) := synchronousTangent U h x u w i
  have hX (i : ℕ) : Measurable (X i) :=
    (synchronousPosition_measurable U L hLip h i).comp (measurable_const.prodMk measurable_id)
  have hin : Measurable (fun w : ℕ → H ↦ ((x, u), w)) :=
    measurable_const.prodMk measurable_id
  have hv : Measurable (v m) :=
    (synchronousTangent_measurable U L hLip h m).comp hin
  have hpath : ∀ᵐ w ∂synchronousGaussian, ‖v m w‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    Eventually.of_forall fun w ↦ synchronousTangent_norm_sq_le U L hL hconv hU hLip h hh hhL x u w m
  have hcompact : V x ≤ S →
      (∫ w, ‖v m w‖ ^ 2 ∂synchronousGaussian) ≤ (1 - δ) * ‖u‖ ^ 2 := by
    intro hx
    have hDen (i : ℕ) (hi : i ∈ I) :
        ENNReal.ofReal κ • volume.restrict (closedBall c R) ≤ synchronousGaussian.map (X i) := by
      rw [show synchronousGaussian.map (X i) = (ulaLawStep U h)^[i] (Measure.dirac x) from
        synchronousPosition_map_dirac U L hLip h i x]
      exact hlower hx i hi
    have hb := (convex_tangent_euler_mean_sq_contract synchronousGaussian U L hL hconv hU hLip hh
      hhL m hmTime I hI hITime X v hX hv u c R η κ hη.le hκ.le (hcurv u) hDen
      (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun w i _ ↦ synchronousTangent_succ U h x u w i)).2
    have hd := min_le_right (1 / 2) (κ * η / (3 * (2 + 8 * (L : ℝ) ^ 2)))
    exact hb.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hd 1) (sq_nonneg _))
  exact hcontract synchronousGaussian V x u (X m) (v m) hV₀ hv hInt hpath hcompact hDrift

/-- The common Gaussian path realizes the weighted block tangent estimate.
Only the compact law minorization and radial drift estimates enter this step. -/
theorem synchronousTangent_weighted_block (U : H → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (V : H → ℝ) (hV₀ : 0 ≤ V)
    (c : H) (R η κ γ B S : ℝ) (hη : 0 < η) (hκ : 0 < κ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hB : 0 ≤ B) (hS : 0 < S)
    (hSlarge : B < (1 - γ) * S)
    (hcurv : ∀ u : H, η * ‖u‖ ^ 2 ≤ ∫ x in closedBall c R,
      ⟪u, fderiv ℝ (gradient U) x u⟫) :
    ∃ β q : ℝ, 0 < β ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ (h : ℝ) (_hh : 0 ≤ h) (_hhL : h * (L : ℝ) ≤ 1) (m : ℕ)
        (_hmTime : (m : ℝ) * h ≤ 2) (I : Finset ℕ) (_hI : I ⊆ Finset.range m)
        (_hITime : (1 : ℝ) / 3 ≤ h * I.card)
        (x u : H),
        (V x ≤ S → ∀ i ∈ I, ENNReal.ofReal κ • volume.restrict (closedBall c R) ≤
          (ulaLawStep U h)^[i] (Measure.dirac x)) →
        Integrable (fun w ↦ V (synchronousPosition U h x w m)) synchronousGaussian →
        (∫ w, V (synchronousPosition U h x w m) ∂synchronousGaussian) ≤ γ * V x + B →
        (∫ w, (1 + β * V (synchronousPosition U h x w m)) *
          ‖synchronousTangent U h x u w m‖ ^ 2 ∂synchronousGaussian) ≤
          q * (1 + β * V x) * ‖u‖ ^ 2 := by
  let δ := convexULABlockLoss L η κ
  exact ⟨convexTangentWeight γ B S δ, convexTangentRate γ B S δ,
    synchronousTangent_weighted_block_explicit U L hL hconv hU hLip V hV₀ c R η κ γ B S
      hη hκ hγ₀ hγ₁ hB hS hSlarge hcurv⟩

/-- For almost every translated line, the realized path avoids all
nondifferentiability points at almost every parameter on that line. -/
theorem synchronousPosition_ae_gradient_diff_lines (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h) (u : H) :
    ∀ᵐ x ∂(volume : Measure H), ∀ᵐ w ∂synchronousGaussian, ∀ᵐ t ∂(volume : Measure ℝ),
      ∀ i : ℕ, DifferentiableAt ℝ (gradient U) (synchronousPosition U h (x + t • u) w i) := by
  have hg := measurableSet_of_differentiableAt ℝ (gradient U)
  have hline : ∀ᵐ x ∂(volume : Measure H), ∀ᵐ t ∂(volume : Measure ℝ),
      DifferentiableAt ℝ (gradient U) (x + t • u) :=
    (ae_ae_add_linearMap_mem_iff (LinearMap.toSpanSingleton ℝ H u) volume volume hg).2
      hLip.ae_differentiableAt
  filter_upwards [hline] with x hx
  have hal (i : ℕ) : ∀ᵐ w ∂synchronousGaussian, ∀ᵐ t ∂(volume : Measure ℝ),
      DifferentiableAt ℝ (gradient U) (synchronousPosition U h (x + t • u) w i) := by
    cases i with
    | zero => exact Eventually.of_forall fun _ ↦ hx
    | succ n =>
      have hin : Measurable (fun p : ℝ × (ℕ → H) ↦ (x + p.1 • u, p.2)) :=
        ((measurable_fst.smul_const u).const_add x).prodMk measurable_snd
      have hm : Measurable (fun p : ℝ × (ℕ → H) ↦
          synchronousPosition U h (x + p.1 • u) p.2 (n + 1)) :=
        (synchronousPosition_measurable U L hLip h (n + 1)).comp hin
      apply (Measure.ae_ae_comm (p := fun t : ℝ ↦ fun w : ℕ → H ↦
        DifferentiableAt ℝ (gradient U) (synchronousPosition U h (x + t • u) w (n + 1)))
        (hg.preimage hm)).mp
      exact Eventually.of_forall fun t ↦ synchronousPosition_ae_gradient_diff U L hLip hh (x + t • u) n
  exact (ae_all_iff.mpr hal).mono fun w hw ↦ ae_all_iff.mpr hw

/-- The deterministic square of a terminal secant is bounded by the mean
square tangent along the initial segment. -/
private theorem synchronousPosition_sq_le_segment_integral (U : H → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (h : ℝ) (hh : 0 ≤ h) (hhL : h * (L : ℝ) ≤ 1)
    (x u : H) (w : ℕ → H) (n : ℕ)
    (hd : ∀ᵐ t ∂(volume : Measure ℝ), ∀ i, DifferentiableAt ℝ (gradient U)
      (synchronousPosition U h (x + t • u) w i)) :
    ‖synchronousPosition U h (x + u) w n - synchronousPosition U h x w n‖ ^ 2 ≤
      ∫ t in Ioc (0 : ℝ) 1, ‖synchronousTangent U h (x + t • u) u w n‖ ^ 2 := by
  let Iμ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have : IsProbabilityMeasure Iμ := ⟨by simp [Iμ, Real.volume_Ioc]⟩
  let F (t : ℝ) := synchronousPosition U h (x + t • u) w n
  let D := F 1 - F 0
  let V (t : ℝ) := synchronousTangent U h (x + t • u) u w n
  have hin : Measurable (fun t : ℝ ↦ ((x + t • u, u), w)) :=
    (((measurable_id.smul_const u).const_add x).prodMk measurable_const).prodMk measurable_const
  have hv : Measurable V :=
    (synchronousTangent_measurable U L hLip h n).comp hin
  have hvnorm (t : ℝ) : ‖V t‖ ≤ ‖u‖ :=
    le_of_sq_le_sq (synchronousTangent_norm_sq_le U L hL hconv hU hLip h hh hhL
      (x + t • u) u w n) (norm_nonneg _)
  have hF₁ : F 1 = synchronousPosition U h (x + u) w n := by simp [F]
  have hF₀ : F 0 = synchronousPosition U h x w n := by simp [F]
  rw [← hF₁, ← hF₀]
  change ‖D‖ ^ 2 ≤ ∫ t, ‖V t‖ ^ 2 ∂Iμ
  by_cases hD : D = 0
  · simpa only [hD, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      integral_nonneg (μ := Iμ) (fun t ↦ sq_nonneg ‖V t‖)
  let e : H := ‖D‖⁻¹ • D
  have hnormD : 0 < ‖D‖ := norm_pos_iff.mpr hD
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnormD), inv_mul_cancel₀ hnormD.ne']
  let f (t : ℝ) : ℝ := ⟪e, F t⟫
  have hlipF := (synchronousPosition_nonexpansive U L hconv hU hLip h hh
    (by rw [mul_comm]; linarith only [hhL]) w n).comp
      ((LipschitzWith.const x).add (ContinuousLinearMap.toSpanSingleton ℝ u).lipschitzWith)
  have hlipf := (innerSL ℝ e).lipschitzWith.comp hlipF
  have hAc : AbsolutelyContinuousOnInterval f 0 1 := hlipf.lipschitzOnWith.absolutelyContinuousOnInterval
  have hfFTC := hAc.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le zero_le_one] at hfFTC
  have hfD : f 1 - f 0 = ‖D‖ := by
    change ⟪e, F 1⟫ - ⟪e, F 0⟫ = _
    rw [← inner_sub_right]
    change ⟪‖D‖⁻¹ • D, D⟫ = _
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hder : ∀ᵐ t ∂Iμ, deriv f t = ⟪e, V t⟫ := by
    filter_upwards [ae_restrict_of_ae (s := Ioc (0 : ℝ) 1) hd] with t ht
    have hFt := synchronousPosition_line_hasDerivAt U h x u w t n (fun i _ ↦ ht i)
    exact ((innerSL ℝ e).hasFDerivAt.comp_hasDerivAt t hFt).deriv
  have hvint : Integrable (fun t ↦ ‖V t‖) Iμ :=
    Integrable.of_bound hv.norm.aestronglyMeasurable ‖u‖ (Eventually.of_forall fun t ↦
      by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hvnorm t)
  have hv2int : Integrable (fun t ↦ ‖V t‖ ^ 2) Iμ :=
    Integrable.of_bound (hv.norm.pow_const 2).aestronglyMeasurable (‖u‖ ^ 2)
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖V t‖)]
        exact synchronousTangent_norm_sq_le U L hL hconv hU hLip h hh hhL (x + t • u) u w n)
  have hintInner : Integrable (fun t ↦ ⟪e, V t⟫) Iμ :=
    ((innerSL ℝ e).integrable_comp (φ := V) (by
      exact integrable_norm_iff hv.aestronglyMeasurable |>.1 hvint))
  have hle : ‖D‖ ≤ ∫ t, ‖V t‖ ∂Iμ := by
    calc
      _ = ∫ t, deriv f t ∂Iμ := by rw [← hfD]; exact hfFTC.symm
      _ = ∫ t, ⟪e, V t⟫ ∂Iμ := integral_congr_ae hder
      _ ≤ _ := integral_mono hintInner hvint (fun t ↦ by simpa [he] using real_inner_le_norm e (V t))
  have hsn := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le
    (continuous_pow 2).continuousOn isClosed_Ici (Eventually.of_forall fun t ↦ norm_nonneg (V t))
    hvint hv2int
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans hsn

omit [CompleteSpace H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
/-- Convex weights have segment averages below their endpoint mean. -/
private theorem convex_segment_integral_le (W : H → ℝ) (hcW : Continuous W)
    (hW : ConvexOn ℝ univ W) (x u : H) :
    (∫ t in Ioc (0 : ℝ) 1, W (x + t • u)) ≤ (W x + W (x + u)) / 2 := by
  have hEq (t : ℝ) : (1 - t) • x + t • (x + u) = x + t • u := by
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
  have hpoint (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      W (x + t • u) ≤ (1 - t) * W x + t * W (x + u) := by
    have h := hW.2 (mem_univ x) (mem_univ (x + u))
      (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
    rw [hEq] at h
    exact h
  let f (t : ℝ) := W (x + t • u)
  let g (t : ℝ) := (1 - t) * W x + t * W (x + u)
  have hf : Continuous f := hcW.comp (show Continuous (fun t : ℝ ↦ x + t • u) by fun_prop)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hfi := hf.intervalIntegrable (μ := volume) (0 : ℝ) 1
  have hgi := hg.intervalIntegrable (μ := volume) (0 : ℝ) 1
  have hmono := setIntegral_mono_on hfi.1 hgi.1 measurableSet_Ioc hpoint
  refine hmono.trans_eq ?_
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hg' : g = fun t ↦ W x + t * (W (x + u) - W x) := by
    funext t
    dsimp [g]
    ring
  rw [hg', intervalIntegral.integral_add (f := fun _ ↦ W x)
    (g := fun t ↦ t * (W (x + u) - W x)) intervalIntegrable_const
    ((show Continuous (fun t : ℝ ↦ t * (W (x + u) - W x)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id]
  simp only [sub_zero, one_smul, one_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  ring

/-- A uniform weighted mean-square tangent estimate implies the corresponding
synchronous terminal secant bound from every pair of starting points. -/
theorem synchronousPosition_secant_of_tangent_bound (U : H → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h) (hhL : h * (L : ℝ) ≤ 1)
    (n : ℕ) (W : H → ℝ) (hcW : Continuous W) (hW : ConvexOn ℝ univ W) (r : ℝ) (hr : 0 ≤ r)
    (hT : ∀ x u, (∫ w, ‖synchronousTangent U h x u w n‖ ^ 2 ∂synchronousGaussian) ≤
      r * W x * ‖u‖ ^ 2) (x y : H) :
    (∫⁻ w, ENNReal.ofReal (‖synchronousPosition U h x w n -
      synchronousPosition U h y w n‖ ^ 2) ∂synchronousGaussian) ≤
      ENNReal.ofReal (r * (‖x - y‖ ^ 2 * ((W x + W y) / 2))) := by
  let u := y - x
  let F (z : H) (w : ℕ → H) :=
    ‖synchronousPosition U h (z + u) w n - synchronousPosition U h z w n‖ ^ 2
  have hFY (z : H) : Measurable (F z) := by
    have hm (z' : H) : Measurable (fun w ↦ synchronousPosition U h z' w n) :=
      (synchronousPosition_measurable U L hLip h n).comp
        (show Measurable (fun w ↦ (z', w)) from measurable_const.prodMk measurable_id)
    exact ((hm (z + u)).sub (hm z)).norm.pow_const 2
  have hhL' : (L : ℝ) * h ≤ 2 := by linarith only [hhL, mul_comm h (L : ℝ)]
  have hFbound (z : H) (w : ℕ → H) : F z w ≤ ‖u‖ ^ 2 := by
    have hLipPos := synchronousPosition_nonexpansive U L hconv hU hLip h hh.le hhL' w n
    have hp := hLipPos.dist_le_mul (z + u) z
    simp only [dist_eq_norm, NNReal.coe_one, one_mul, add_sub_cancel_left] at hp
    exact pow_le_pow_left₀ (norm_nonneg _) hp 2
  have hF₀ (z : H) (w : ℕ → H) : 0 ≤ F z w := sq_nonneg _
  have hFint (z : H) : Integrable (F z) synchronousGaussian :=
    Integrable.of_bound (hFY z).aestronglyMeasurable (‖u‖ ^ 2)
      (Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hF₀ z w)]
        exact hFbound z w)
  have hcF : Continuous (fun z ↦ ∫ w, F z w ∂synchronousGaussian) := by
    apply continuous_of_dominated (bound := fun _ ↦ ‖u‖ ^ 2) (fun z ↦ (hFY z).aestronglyMeasurable)
    · exact fun z ↦ Eventually.of_forall fun w ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hF₀ z w)] using hFbound z w
    · exact integrable_const _
    · refine Eventually.of_forall fun w ↦ ?_
      have hpos := (synchronousPosition_nonexpansive U L hconv hU hLip h hh.le hhL' w n).continuous
      exact ((hpos.comp (continuous_id.add_const u)).sub hpos).norm.pow 2
  let G (z : H) := r * ((W z + W (z + u)) / 2) * ‖u‖ ^ 2
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hsec (z : H) : (∫ w, F z w ∂synchronousGaussian) ≤ G z := by
    apply (Measure.dense_of_ae (synchronousPosition_ae_gradient_diff_lines U L hLip hh u)).induction
      (P := fun z ↦ (∫ w, F z w ∂synchronousGaussian) ≤ G z) _ (isClosed_le hcF hG) z
    intro z hz
    have hz' : ∀ᵐ w ∂synchronousGaussian, ∀ᵐ t ∂(volume : Measure ℝ),
        ∀ i : ℕ, DifferentiableAt ℝ (gradient U) (synchronousPosition U h (z + t • u) w i) := hz
    let Iμ := (volume : Measure ℝ).restrict (Ioc 0 1)
    have : IsProbabilityMeasure Iμ := ⟨by simp [Iμ, Real.volume_Ioc]⟩
    let K (w : ℕ → H) (t : ℝ) := ‖synchronousTangent U h (z + t • u) u w n‖ ^ 2
    have hKin : Measurable (fun p : (ℕ → H) × ℝ ↦ ((z + p.2 • u, u), p.1)) :=
      (((measurable_snd.smul_const u).const_add z).prodMk measurable_const).prodMk measurable_fst
    have hKm : Measurable (Function.uncurry K) :=
      ((synchronousTangent_measurable U L hLip h n).comp hKin).norm.pow_const 2
    have hKbound (w : ℕ → H) (t : ℝ) : K w t ≤ ‖u‖ ^ 2 :=
      synchronousTangent_norm_sq_le U L hL hconv hU hLip h hh.le hhL (z + t • u) u w n
    have hKint : Integrable (Function.uncurry K) (synchronousGaussian.prod Iμ) :=
      Integrable.of_bound hKm.aestronglyMeasurable (‖u‖ ^ 2) (Eventually.of_forall fun p ↦ by
        change ‖K p.1 p.2‖ ≤ ‖u‖ ^ 2
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ K p.1 p.2 from sq_nonneg _)]
        exact hKbound p.1 p.2)
    have hKin' : Measurable (fun p : ℝ × (ℕ → H) ↦ ((z + p.1 • u, u), p.2)) :=
      (((measurable_fst.smul_const u).const_add z).prodMk measurable_const).prodMk measurable_snd
    have hKm' : Measurable (fun p : ℝ × (ℕ → H) ↦ K p.2 p.1) :=
      ((synchronousTangent_measurable U L hLip h n).comp hKin').norm.pow_const 2
    have hKint' : Integrable (fun p : ℝ × (ℕ → H) ↦ K p.2 p.1) (Iμ.prod synchronousGaussian) :=
      Integrable.of_bound hKm'.aestronglyMeasurable (‖u‖ ^ 2) (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ K p.2 p.1 from sq_nonneg _)]
        exact hKbound p.2 p.1)
    have hWint : Integrable (fun t : ℝ ↦ W (z + t • u)) Iμ :=
      ((hcW.comp (by fun_prop : Continuous fun t : ℝ ↦ z + t • u)).intervalIntegrable
        (μ := volume) (0 : ℝ) 1).1
    calc
      _ ≤ ∫ w, ∫ t, K w t ∂Iμ ∂synchronousGaussian :=
        integral_mono_ae (hFint z) hKint.integral_prod_left
          (hz'.mono fun w hw ↦ synchronousPosition_sq_le_segment_integral U L hL hconv hU
            hLip h hh.le hhL z u w n hw)
      _ = ∫ t, ∫ w, K w t ∂synchronousGaussian ∂Iμ := integral_integral_swap hKint
      _ ≤ ∫ t, r * W (z + t • u) * ‖u‖ ^ 2 ∂Iμ :=
        integral_mono hKint'.integral_prod_left ((hWint.const_mul r).mul_const _)
          (fun t ↦ hT (z + t • u) u)
      _ ≤ G z := by
        rw [integral_mul_const, integral_const_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (convex_segment_integral_le W hcW hW z u) hr) (sq_nonneg _)
  have hu : x + u = y := by dsimp [u]; abel
  have hreal := hsec x
  have huNorm : ‖u‖ = ‖x - y‖ := norm_sub_rev y x
  have hRealBound : (∫ w, F x w ∂synchronousGaussian) ≤
      r * (‖x - y‖ ^ 2 * ((W x + W y) / 2)) := by
    change _ ≤ r * ((W x + W (x + u)) / 2) * ‖u‖ ^ 2 at hreal
    rw [hu, huNorm] at hreal
    exact hreal.trans_eq (by ring)
  have hOfReal := ofReal_integral_eq_lintegral_ofReal (hFint x) (Eventually.of_forall (hF₀ x))
  have hfxy (w : ℕ → H) : F x w = ‖synchronousPosition U h x w n -
      synchronousPosition U h y w n‖ ^ 2 := by
    dsimp only [F]
    rw [hu, norm_sub_rev]
  have hLin :
      (∫⁻ w, ENNReal.ofReal (F x w) ∂synchronousGaussian) ≤
        ENNReal.ofReal (r * (‖x - y‖ ^ 2 * ((W x + W y) / 2))) := by
    rw [← hOfReal]
    exact ENNReal.ofReal_le_ofReal hRealBound
  simpa only [hfxy] using hLin

/-- Iterating the weighted block estimate uses fresh Gaussian vectors in the
original tangent-position law. -/
theorem synchronousTangent_weighted_iterate (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (h : ℝ) (m j : ℕ)
    (W : H → ℝ) (hWm : Measurable W) (q : ℝ≥0∞)
    (hBlock : ∀ x u, (∫⁻ w, ENNReal.ofReal (W (synchronousPosition U h x w m) *
      ‖synchronousTangent U h x u w m‖ ^ 2) ∂synchronousGaussian) ≤
      q * ENNReal.ofReal (W x * ‖u‖ ^ 2)) (x u : H) :
    (∫⁻ w, ENNReal.ofReal (W (synchronousPosition U h x w (m * j)) *
      ‖synchronousTangent U h x u w (m * j)‖ ^ 2) ∂synchronousGaussian) ≤
      q ^ j * ENNReal.ofReal (W x * ‖u‖ ^ 2) := by
  let step := synchronousTangentStep U h
  let P := markovStep step (stdGaussian H)
  let cost (p : H × H) := ENNReal.ofReal (W p.1 * ‖p.2‖ ^ 2)
  let T (n : ℕ) (p : (H × H) × (ℕ → H)) := noiseDrivenChain step p.1 p.2 n
  have hstep := synchronousTangentStep_measurable U L hLip h
  have hTm (n : ℕ) : Measurable (T n) := noiseDrivenChain_measurable _ hstep n
  have hcm : Measurable cost :=
    ((hWm.comp measurable_fst).mul (measurable_snd.norm.pow_const 2)).ennreal_ofReal
  have hcost (n : ℕ) (z : H × H) (w : ℕ → H) :
      cost (T n (z, w)) =
        ENNReal.ofReal (W (synchronousPosition U h z.1 w n) *
          ‖synchronousTangent U h z.1 z.2 w n‖ ^ 2) := by
    rcases z with ⟨x, u⟩
    unfold cost T
    rw [synchronousTangent_fst]
    rfl
  have hIter (μ : Measure (H × H)) [IsProbabilityMeasure μ] (n : ℕ) :
      (μ.prod synchronousGaussian).map (T n) = P^[n] μ := by
    change chainLaw step μ synchronousGaussian n = _
    rw [synchronousGaussian, chainLaw_eq_markovLaws _ hstep]
    induction n with
    | zero => rfl
    | succ n ih => rw [markovLaws, Function.iterate_succ_apply', ih]
  have hProb (n : ℕ) : IsProbabilityMeasure (P^[n] (Measure.dirac (x, u))) := by
    rw [← hIter]
    constructor
    rw [Measure.map_apply (hTm n) MeasurableSet.univ, preimage_univ, measure_univ]
  have hStepBound (μ : Measure (H × H)) [IsProbabilityMeasure μ] :
      (∫⁻ z, cost z ∂P^[m] μ) ≤ q * (∫⁻ z, cost z ∂μ) := by
    rw [← hIter, lintegral_map hcm (hTm m)]
    have hC : Measurable (fun p ↦ cost (T m p)) := hcm.comp (hTm m)
    rw [lintegral_prod (fun p ↦ cost (T m p)) hC.aemeasurable]
    exact (lintegral_mono fun z ↦ by
      simp_rw [hcost]
      exact hBlock z.1 z.2).trans_eq (lintegral_const_mul q hcm)
  have hbound (i : ℕ) :
      (∫⁻ z, cost z ∂P^[m * i] (Measure.dirac (x, u))) ≤
        q ^ i * ENNReal.ofReal (W x * ‖u‖ ^ 2) := by
    induction i with
    | zero => simp [cost, lintegral_dirac]
    | succ i ih =>
      have := hProb (m * i)
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
      refine (hStepBound (P^[m * i] (Measure.dirac (x, u)))).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_right ih q
  have hp := hbound j
  rw [← hIter, lintegral_map hcm (hTm _), Measure.dirac_prod] at hp
  have hin : Measurable (Prod.mk (x, u) : (ℕ → H) → (H × H) × (ℕ → H)) :=
    measurable_const.prodMk measurable_id
  have hcostm : Measurable (fun p ↦ cost (T (m * j) p)) := hcm.comp (hTm _)
  rw [lintegral_map hcostm hin] at hp
  simpa only [hcost] using hp

/-- The upper half of a canonical block supplies enough time for the compact lower bound. -/
private theorem synchronous_block_curvature_indices {h : ℝ} (hh : 0 < h) (hhalf : h ≤ 1 / 2) :
    ∃ I : Finset ℕ, I ⊆ Finset.range (convexUlaBlockLength h) ∧
      (1 : ℝ) / 3 ≤ h * I.card ∧
      ∀ i ∈ I, (1 : ℝ) / 2 ≤ (i : ℝ) * h ∧ (i : ℝ) * h ≤ 2 := by
  let m := convexUlaBlockLength h
  have ⟨mPos, mLower, mUpper⟩ := convex_ula_block_length_bounds hh (by linarith)
  change 1 ≤ (m : ℝ) * h at mLower
  change (m : ℝ) * h ≤ 2 at mUpper
  have hm2 : 2 ≤ m := by
    by_contra hbad
    have hmm : m ≤ 1 := by omega
    have hbnd : (m : ℝ) * h ≤ 1 * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hmm) hh.le
    linarith
  let k := (m + 1) / 2
  let I := Finset.Ico k m
  have hmk : m ≤ 2 * k := by dsimp [k]; omega
  have hmc : m ≤ 3 * (m - k) := by dsimp [k]; omega
  refine ⟨I, fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2, ?_, ?_⟩
  · rw [show I.card = m - k from Nat.card_Ico k m]
    have hbnd := mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ 3 * ((m - k : ℕ) : ℝ) by
      exact_mod_cast hmc) hh.le
    nlinarith only [mLower, hbnd]
  · intro i hi
    have hki : (k : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.mp hi).1
    have him : (i : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ico.mp hi).2.le
    have hmk' : (m : ℝ) ≤ 2 * k := by exact_mod_cast hmk
    have h₁ := mul_le_mul_of_nonneg_right (hmk'.trans (mul_le_mul_of_nonneg_left
      hki (by norm_num))) hh.le
    exact ⟨by nlinarith only [mLower, h₁], (mul_le_mul_of_nonneg_right him hh.le).trans mUpper⟩

omit [CompleteSpace H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
/-- The Gaussian radial Lyapunov weight, plus a nonnegative constant, is convex. -/
theorem harris_weight_convex (a β : ℝ) (ha : 0 ≤ a) (hβ : 0 ≤ β) (c : H) :
    ConvexOn ℝ univ (fun x : H ↦ 1 + β * harrisLyapunov a (x - c)) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  let E (x : H) : WithLp 2 (ℝ × H) := WithLp.toLp 2 (1, x - c)
  have hR (x : H) : harrisRadius (x - c) = ‖E x‖ := by
    rw [WithLp.prod_norm_eq_of_L2]
    simp [E, harrisRadius]
  have hE : E (s • x + t • y) = s • E x + t • E y := by
    apply WithLp.ofLp_injective
    change (1, s • x + t • y - c) = (s * 1 + t * 1, s • (x - c) + t • (y - c))
    refine Prod.ext ?_ ?_
    · simp [hst]
    · simp only [smul_sub]
      rw [show s • x - s • c + (t • y - t • c) = s • x + t • y - (s • c + t • c) by abel,
        ← add_smul, hst, one_smul]
  have hrad : harrisRadius (s • x + t • y - c) ≤
      s * harrisRadius (x - c) + t * harrisRadius (y - c) := by
    simp only [hR]
    rw [hE]
    exact (norm_add_le _ _).trans_eq (by simp [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs, abs_of_nonneg ht])
  have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrad ha)
  have hExpConv := convexOn_exp.2 (mem_univ (a * harrisRadius (x - c)))
    (mem_univ (a * harrisRadius (y - c))) hs ht hst
  have hExp' : Real.exp (a * harrisRadius (s • x + t • y - c)) ≤
      Real.exp (s * (a * harrisRadius (x - c)) + t * (a * harrisRadius (y - c))) := by
    convert hExp using 2; ring
  have hfull := mul_le_mul_of_nonneg_left (hExp'.trans hExpConv) hβ
  dsimp [harrisLyapunov, smul_eq_mul] at *
  nlinarith only [hfull, hst]

/-- The Lyapunov sublevel with positive drift margin. -/
def convexULABlockSublevel (γ B : ℝ) : ℝ := B / (1 - γ) + 1

/-- A ball enclosing both the curvature ball and the Lyapunov sublevel. -/
def convexULASecantRadius (c x₀ : H) (L ρ b a γ B : ℝ) : ℝ :=
  convexCurvatureRadius L ρ b + dist x₀ c + convexULABlockSublevel γ B / a

/-- The squared-distance loss on the explicit ULA sublevel. -/
def convexULASecantLoss (c x₀ : H) (L ρ b a γ B : ℝ) : ℝ :=
  convexULABlockLoss L (convexCurvatureMass c L ρ b)
    (convexULABlockDensityLower H L (convexULASecantRadius c x₀ L ρ b a γ B))

/-- The Lyapunov weight coefficient in the synchronous ULA secant bound. -/
def convexULASecantBeta (c x₀ : H) (L ρ b a γ B : ℝ) : ℝ :=
  convexTangentWeight γ B (convexULABlockSublevel γ B) (convexULASecantLoss c x₀ L ρ b a γ B)

/-- The uniform squared-distance contraction factor per physical-time block. -/
def convexULASecantRate (c x₀ : H) (L ρ b a γ B : ℝ) : ℝ :=
  convexTangentRate γ B (convexULABlockSublevel γ B) (convexULASecantLoss c x₀ L ρ b a γ B)

/-- A centered linear potential bound and block drift give explicit synchronous contraction. -/
theorem convex_ula_weighted_secant_explicit (U : H → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (c : H) (hcrit : gradient U c = 0)
    (ρ b : ℝ) (hρ : 0 < ρ) (hlinear : ∀ x, ρ * ‖x - c‖ - b ≤ U x - U c)
    (x₀ : H) (a γ B hmax : ℝ) (ha : 0 < a)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hB : 0 ≤ B)
    (hhmax : hmax ≤ 1 / 2) (hhmaxL : hmax * (L : ℝ) ≤ 1)
    (hDrift : ∀ h, 0 < h → h ≤ hmax → ∀ x,
      (∫⁻ z, ENNReal.ofReal (harrisLyapunov a (z - x₀))
        ∂((ulaLawStep U h)^[convexUlaBlockLength h] (Measure.dirac x))) ≤
        ENNReal.ofReal (γ * harrisLyapunov a (x - x₀) + B)) :
    let β := convexULASecantBeta c x₀ L ρ b a γ B
    let q := convexULASecantRate c x₀ L ρ b a γ B
    0 < β ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ h, 0 < h → h ≤ hmax → ∀ (j : ℕ) (x y : H),
        (∫⁻ w, ENNReal.ofReal (‖synchronousPosition U h x w (convexUlaBlockLength h * j) -
          synchronousPosition U h y w (convexUlaBlockLength h * j)‖ ^ 2)
            ∂synchronousGaussian) ≤
          ENNReal.ofReal (q ^ j * (‖x - y‖ ^ 2 *
            (((1 + β * harrisLyapunov a (x - x₀)) + (1 + β * harrisLyapunov a (y - x₀))) / 2))) := by
  have hb : 0 ≤ b := by simpa using hlinear c
  obtain ⟨hR₀, hη, hcurv₀⟩ :=
    convex_averaged_curvature_explicit U L hL hconv hU hLip c hcrit ρ b hρ hb hlinear
  let R₀ := convexCurvatureRadius L ρ b
  let η := convexCurvatureMass c L ρ b
  let S := convexULABlockSublevel γ B
  have hS : 0 < S := by dsimp [S, convexULABlockSublevel]; positivity
  have hSB : B < (1 - γ) * S := by
    have hiden : (1 - γ) * S = B + (1 - γ) := by
      dsimp [S, convexULABlockSublevel]
      field_simp [ne_of_gt (sub_pos.mpr hγ₁)]
    linarith only [hiden, hγ₁]
  let R := convexULASecantRadius c x₀ L ρ b a γ B
  have hR : R₀ ≤ R := by
    change R₀ ≤ R₀ + dist x₀ c + S / a
    linarith only [dist_nonneg (x := x₀) (y := c), div_nonneg hS.le ha.le]
  have hcurv (u : H) : η * ‖u‖ ^ 2 ≤
      ∫ x in closedBall c R, ⟪u, fderiv ℝ (gradient U) x u⟫ := by
    let D (x : H) := ⟪u, fderiv ℝ (gradient U) x u⟫
    have hDm : Measurable D := (innerSL ℝ u).continuous.measurable.comp
      (measurable_fderiv_apply_const ℝ (gradient U) u)
    have hD₀ (x : H) : 0 ≤ D x :=
      convex_gradient_fderiv_inner_nonneg U L hL hconv hU hLip x u
    have : IsFiniteMeasure (volume.restrict (closedBall c R)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (isCompact_closedBall c R).measure_lt_top⟩
    have hDint : IntegrableOn D (closedBall c R) volume :=
      Integrable.of_bound hDm.aestronglyMeasurable ((L : ℝ) * ‖u‖ ^ 2)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hD₀ x)]
          exact convex_gradient_fderiv_inner_le U L hLip x u)
    exact (hcurv₀ u).trans (setIntegral_mono_set hDint (Eventually.of_forall hD₀)
      (Eventually.of_forall (closedBall_subset_closedBall hR)))
  let κ := convexULABlockDensityLower H L R
  obtain ⟨hκ, hden⟩ := convex_ula_iterate_compact_lower_explicit U L hconv hU hLip c hcrit R
  let V (x : H) := harrisLyapunov a (x - x₀)
  have hV₀ : 0 ≤ V := fun _ ↦ Real.exp_nonneg _
  have hVc : Continuous V := by dsimp [V, harrisLyapunov, harrisRadius]; fun_prop
  have hVball (x : H) (hx : V x ≤ S) : x ∈ closedBall c R := by
    have hVnorm : a * ‖x - x₀‖ ≤ V x := by
      calc
        _ ≤ a * harrisRadius (x - x₀) :=
          mul_le_mul_of_nonneg_left (norm_le_harrisRadius _) ha.le
        _ ≤ _ := by dsimp [V, harrisLyapunov]; linarith [Real.add_one_le_exp (a * harrisRadius (x - x₀))]
    have hSize : dist x x₀ ≤ S / a := by
      rw [dist_eq_norm]
      exact (le_div_iff₀ ha).2 (by simpa only [mul_comm] using hVnorm.trans hx)
    apply mem_closedBall.mpr ((dist_triangle x x₀ c).trans ?_)
    change dist x x₀ + dist x₀ c ≤ R₀ + dist x₀ c + S / a
    linarith only [hSize, hR₀]
  obtain ⟨hβ, hq_nonneg, hq₁, hwBlock⟩ :=
    synchronousTangent_weighted_block_explicit U L hL hconv hU hLip V hV₀ c R η κ γ B S
      hη hκ hγ₀ hγ₁ hB hS hSB hcurv
  let β := convexULASecantBeta c x₀ L ρ b a γ B
  let q := convexULASecantRate c x₀ L ρ b a γ B
  have hq₀ : 0 ≤ q := hq_nonneg
  refine ⟨hβ, hq₀, hq₁, ?_⟩
  intro h hh hhle j x y
  have hhalf : h ≤ 1 / 2 := hhle.trans hhmax
  have hhL : h * (L : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_right hhle L.coe_nonneg).trans hhmaxL
  let m := convexUlaBlockLength h
  have hmTime : (m : ℝ) * h ≤ 2 :=
    ((convex_ula_block_length_bounds hh (by linarith)).2.2)
  obtain ⟨I, hI, hITime, hiTime⟩ := synchronous_block_curvature_indices hh hhalf
  let W (x : H) := 1 + β * V x
  have hWc : Continuous W := by dsimp [W]; fun_prop
  have hWconv : ConvexOn ℝ univ W := harris_weight_convex a β ha.le hβ.le x₀
  have hWone (x : H) : 1 ≤ W x := le_add_of_nonneg_right (mul_nonneg hβ.le (hV₀ x))
  have hW₀ (x : H) : 0 ≤ W x := zero_le_one.trans (hWone x)
  have hPos (x : H) (k : ℕ) : Measurable (fun w ↦ synchronousPosition U h x w k) :=
    (synchronousPosition_measurable U L hLip h k).comp
      (show Measurable (fun w ↦ (x, w)) from measurable_const.prodMk measurable_id)
  have hTan (x u : H) (k : ℕ) : Measurable (fun w ↦ synchronousTangent U h x u w k) :=
    (synchronousTangent_measurable U L hLip h k).comp
      (show Measurable (fun w ↦ ((x, u), w)) from measurable_const.prodMk measurable_id)
  have hBlock (x u : H) : (∫⁻ w, ENNReal.ofReal (W (synchronousPosition U h x w m) *
        ‖synchronousTangent U h x u w m‖ ^ 2) ∂synchronousGaussian) ≤
      ENNReal.ofReal q * ENNReal.ofReal (W x * ‖u‖ ^ 2) := by
    let X (w : ℕ → H) := synchronousPosition U h x w m
    let v (w : ℕ → H) := synchronousTangent U h x u w m
    have hv : Measurable v := hTan x u m
    have hD : (∫⁻ w, ENNReal.ofReal (V (X w)) ∂synchronousGaussian) ≤
        ENNReal.ofReal (γ * V x + B) := by
      have hvmeas : Measurable (fun z ↦ ENNReal.ofReal (V z)) := hVc.measurable.ennreal_ofReal
      rw [← lintegral_map hvmeas (hPos x m), synchronousPosition_map_dirac U L hLip h m x]
      exact hDrift h hh hhle x
    have hInt : Integrable (fun w ↦ V (X w)) synchronousGaussian :=
      ⟨(hVc.measurable.comp (hPos x m)).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w ↦ hV₀ (X w))).2
          (hD.trans_lt ENNReal.ofReal_lt_top)⟩
    have hDreal : (∫ w, V (X w) ∂synchronousGaussian) ≤ γ * V x + B := by
      have hd := ENNReal.toReal_mono ENNReal.ofReal_ne_top hD
      rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun w ↦ hV₀ (X w)),
        ENNReal.toReal_ofReal (integral_nonneg fun w ↦ hV₀ (X w)),
        ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hγ₀ (hV₀ x)) hB)] at hd
      exact hd
    have hLo : V x ≤ S → ∀ i ∈ I,
        ENNReal.ofReal κ • volume.restrict (closedBall c R) ≤ (ulaLawStep U h)^[i] (Measure.dirac x) :=
      fun hx i hi ↦ hden h i hh (hiTime i hi).1 (hiTime i hi).2 x (hVball x hx)
    have hw := hwBlock h hh.le hhL m hmTime I hI hITime x u hLo hInt hDreal
    have hWInt : Integrable (fun w ↦ W (X w)) synchronousGaussian :=
      (integrable_const (1 : ℝ)).add (hInt.const_mul β)
    have hWVInt : Integrable (fun w ↦ W (X w) * ‖v w‖ ^ 2) synchronousGaussian :=
      (hWInt.mul_const (‖u‖ ^ 2)).mono'
        ((hWc.measurable.comp (hPos x m)).mul (hv.norm.pow_const 2)).aestronglyMeasurable
        (Eventually.of_forall fun w ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW₀ _) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_left
            (synchronousTangent_norm_sq_le U L hL hconv hU hLip h hh.le hhL x u w m) (hW₀ _))
    rw [← ofReal_integral_eq_lintegral_ofReal hWVInt
      (Eventually.of_forall fun w ↦ mul_nonneg (hW₀ (X w)) (sq_nonneg ‖v w‖)),
      ← ENNReal.ofReal_mul hq₀]
    exact ENNReal.ofReal_le_ofReal (hw.trans_eq (mul_assoc _ _ _))
  have hT (x u : H) : (∫ w, ‖synchronousTangent U h x u w (m * j)‖ ^ 2 ∂synchronousGaussian) ≤
      q ^ j * W x * ‖u‖ ^ 2 := by
    let v (w : ℕ → H) := synchronousTangent U h x u w (m * j)
    have hv₂ : Integrable (fun w ↦ ‖v w‖ ^ 2) synchronousGaussian :=
      Integrable.of_bound ((hTan x u _).norm.pow_const 2).aestronglyMeasurable _ <|
        Eventually.of_forall fun w ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v w‖)]
          exact synchronousTangent_norm_sq_le U L hL hconv hU hLip h hh.le hhL x u w _
    have hge (w : ℕ → H) : ENNReal.ofReal (‖v w‖ ^ 2) ≤
        ENNReal.ofReal (W (synchronousPosition U h x w (m * j)) * ‖v w‖ ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right
        (hWone (synchronousPosition U h x w (m * j))) (sq_nonneg ‖v w‖))
    have ht := (lintegral_mono hge).trans
      (synchronousTangent_weighted_iterate U L hLip h m j W hWc.measurable
        (ENNReal.ofReal q) hBlock x u)
    rw [← ofReal_integral_eq_lintegral_ofReal hv₂ (Eventually.of_forall fun w ↦ sq_nonneg ‖v w‖),
      ← ENNReal.ofReal_pow hq₀, ← ENNReal.ofReal_mul (pow_nonneg hq₀ j)] at ht
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    simpa only [ENNReal.toReal_ofReal (integral_nonneg fun w ↦ sq_nonneg ‖v w‖),
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hq₀ j)
        (mul_nonneg (hW₀ x) (sq_nonneg _))), mul_assoc] using hreal
  exact synchronousPosition_secant_of_tangent_bound U L hL hconv hU hLip hh hhL (m * j)
    W hWc hWconv (q ^ j) (pow_nonneg hq₀ j) hT x y

/-- A radial drift for the original Gaussian block kernel, together with the
convex Gibbs hypotheses, gives geometric propagation of the weighted
synchronous squared distance for every sufficiently small step size. -/
theorem convex_gibbs_ula_weighted_secant (U : H → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (x₀ : H) (a γ B hmax : ℝ) (ha : 0 < a)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hB : 0 ≤ B)
    (hhmax : hmax ≤ 1 / 2) (hhmaxL : hmax * (L : ℝ) ≤ 1)
    (hDrift : ∀ h, 0 < h → h ≤ hmax → ∀ x,
      (∫⁻ z, ENNReal.ofReal (harrisLyapunov a (z - x₀))
        ∂((ulaLawStep U h)^[convexUlaBlockLength h] (Measure.dirac x))) ≤
        ENNReal.ofReal (γ * harrisLyapunov a (x - x₀) + B)) :
    ∃ β q : ℝ, 0 < β ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ h, 0 < h → h ≤ hmax → ∀ (j : ℕ) (x y : H),
        (∫⁻ w, ENNReal.ofReal (‖synchronousPosition U h x w (convexUlaBlockLength h * j) -
          synchronousPosition U h y w (convexUlaBlockLength h * j)‖ ^ 2)
            ∂synchronousGaussian) ≤
          ENNReal.ofReal (q ^ j * (‖x - y‖ ^ 2 *
            (((1 + β * harrisLyapunov a (x - x₀)) + (1 + β * harrisLyapunov a (y - x₀))) / 2))) := by
  obtain ⟨c, hcmin, ρ, hρ, b, _, hlinear⟩ :=
    convex_gibbs_exists_minimizer_coercivity U hU.continuous hconv hZ
  have hcLocal : IsLocalMin U c := Eventually.of_forall hcmin
  have hcrit : gradient U c = 0 := by rw [gradient, hcLocal.fderiv_eq_zero, map_zero]
  exact ⟨convexULASecantBeta c x₀ L ρ b a γ B, convexULASecantRate c x₀ L ρ b a γ B,
    convex_ula_weighted_secant_explicit U L hL hconv hU hLip c hcrit ρ b hρ hlinear x₀ a γ B hmax
      ha hγ₀ hγ₁ hB hhmax hhmaxL hDrift⟩

end ULA.Convex
