import UnadjustedLangevin.Convex.ColdA1
import UnadjustedLangevin.Convex.ColdOrbit
import UnadjustedLangevin.LSI.GaussianDrift

set_option linter.style.header false

/-! # Sensitivity of the cold ULA law to its step

At each update a common independent Gaussian is used at both step sizes.
The drift perturbations may accumulate linearly in the number of steps.
The centered noise perturbations contribute only a square root of that number.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace ULA.Convex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private lemma step_rms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → E} (hf : MemLp f 2 P) :
    eLpNorm f 2 P = ENNReal.ofReal (Real.sqrt (∫ z, ‖f z‖ ^ 2 ∂P)) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div] using
    hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)

private lemma step_add_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (f : Ω → E) (hf : Measurable f) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (a : ℝ) (h : eLpNorm f 2 P ≤ ENNReal.ofReal r)
    (hle : r ^ 2 + a ^ 2 * d ≤ s ^ 2) :
    eLpNorm (fun p : Ω × E ↦ f p.1 + a • p.2) 2 (P.prod (stdGaussian E)) ≤
      ENNReal.ofReal s := by
  let μ := P.map f
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hm : eLpNorm id 2 μ ≤ ENNReal.ofReal r := by
    rw [show μ = P.map f from rfl, eLpNorm_map_measure measurable_id.aestronglyMeasurable
      hf.aemeasurable]
    exact h
  have hμ : MemLp id 2 μ :=
    hm.trans_lt ENNReal.ofReal_lt_top
  rw [step_rms hμ, ENNReal.ofReal_le_ofReal_iff hr] at hm
  have hi := (Real.sqrt_le_iff.mp hm).2
  let F (p : E × E) := (1 : ℝ) • id p.1 + a • p.2
  have hz : MemLp id 2 (stdGaussian E) := IsGaussian.memLp_two_id
  have hF : MemLp F 2 (μ.prod (stdGaussian E)) :=
    ((hμ.comp_fst _).const_smul (1 : ℝ)).add ((hz.comp_snd _).const_smul a)
  have he : eLpNorm F 2 (μ.prod (stdGaussian E)) =
      eLpNorm (fun p : Ω × E ↦ f p.1 + a • p.2) 2 (P.prod (stdGaussian E)) := by
    have heq : μ.prod (stdGaussian E) =
        (P.prod (stdGaussian E)).map (Prod.map f id) := by
      rw [← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
    rw [heq, eLpNorm_map_measure (by unfold F; fun_prop) (hf.prodMap measurable_id).aemeasurable]
    simp only [F, one_smul, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]
  rw [← he, step_rms hF, ENNReal.ofReal_le_ofReal_iff hs, Real.sqrt_le_iff]
  refine ⟨hs, ?_⟩
  unfold F
  rw [ULA.LSI.integral_norm_sq_affine_stdGaussian μ id hμ, one_pow, one_mul,
    finrank_euclideanSpace_fin]
  exact (add_le_add_left hi _).trans hle

private lemma step_orbit_gradient (U : E → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (c : E) (hm : IsMinOn U univ c)
    (x : E) {h M : ℝ} (hM : 0 ≤ M)
    (hn : ∀ n : ℕ, (∫ z, ‖z - c‖ ^ 2 ∂((ulaLawStep U h)^[n] (Measure.dirac x))) ≤ M ^ 2)
    (n : ℕ) : eLpNorm (gradient U) 2 ((ulaLawStep U h)^[n] (Measure.dirac x)) ≤
      ENNReal.ofReal ((L : ℝ) * M) := by
  have hp (k : ℕ) := ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac x) k
  have hi (k : ℕ) : MemLp (fun z ↦ z) 2 ((ulaLawStep U h)^[k] (Measure.dirac x)) := by
    induction k with
    | zero =>
      apply MemLp.of_bound measurable_id.aestronglyMeasurable ‖x‖
      simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ulaLawStep_memLp_two U L hLip h _ ih
  let μ := (ulaLawStep U h)^[n] (Measure.dirac x)
  have hμ : MemLp (fun z ↦ z - c) 2 μ := (hi n).sub (memLp_const c)
  have hg : gradient U c = 0 := by
    rw [gradient, hm.isLocalMin Filter.univ_mem |>.fderiv_eq_zero, map_zero]
  have hl : eLpNorm (gradient U) 2 μ ≤ eLpNorm ((L : ℝ) • (fun z ↦ z - c)) 2 μ := by
    apply eLpNorm_mono hLip.continuous.aestronglyMeasurable
    intro z
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg L.coe_nonneg]
    simpa only [dist_eq_norm, hg, sub_zero] using hLip.dist_le_mul z c
  apply hl.trans
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg L.coe_nonneg,
    ENNReal.ofReal_mul L.coe_nonneg, step_rms hμ]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨hM, hn n⟩)) _

private lemma step_drift (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U))
    {μ ν : Measure E} (c : Coupling μ ν) {h g r M : ℝ}
    (hg : 0 ≤ g) (hstep : (L : ℝ) * g ≤ 2) (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hc : couplingCost c.joint ≤ ENNReal.ofReal r)
    (hgrad : eLpNorm (gradient U) 2 μ ≤ ENNReal.ofReal M) :
    eLpNorm (fun p : E × E ↦ (p.1 - h • gradient U p.1) -
      (p.2 - g • gradient U p.2)) 2 c.joint ≤ ENNReal.ofReal (r + |h - g| * M) := by
  let A (p : E × E) := (p.1 - g • gradient U p.1) - (p.2 - g • gradient U p.2)
  let B (p : E × E) := gradient U p.1
  have hcont := hLip.continuous
  have ha : eLpNorm A 2 c.joint ≤ ENNReal.ofReal r := by
    apply le_trans _ hc
    unfold couplingCost
    apply eLpNorm_mono (by unfold A; fun_prop)
    intro p
    simpa only [A, malaProposal, add_sub_add_right_eq_sub] using
      convex_proposal_nonexpansive U L hconv hU hLip hg hstep p.1 p.2 0
  have hb : eLpNorm B 2 c.joint ≤ ENNReal.ofReal M := by
    rw [← c.fst, eLpNorm_map_measure hcont.aestronglyMeasurable
      measurable_fst.aemeasurable] at hgrad
    exact hgrad
  have he : (fun p : E × E ↦ (p.1 - h • gradient U p.1) -
      (p.2 - g • gradient U p.2)) = A - (h - g) • B := by
    funext p
    simp only [A, B, Pi.sub_apply, Pi.smul_apply, sub_smul]
    abel
  rw [he, ENNReal.ofReal_add hr (by positivity), ENNReal.ofReal_mul (abs_nonneg _)]
  apply (eLpNorm_sub_le (by norm_num)).trans
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs]
  exact add_le_add ha (mul_le_mul_right hb _)

private lemma step_coupling (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U))
    {μ ν : Measure E} [IsProbabilityMeasure μ] (c : Coupling μ ν) {h g r s M : ℝ}
    (hg : 0 ≤ g) (hstep : (L : ℝ) * g ≤ 2) (hr : 0 ≤ r) (hs : 0 ≤ s) (hM : 0 ≤ M)
    (hc : couplingCost c.joint ≤ ENNReal.ofReal r)
    (hgrad : eLpNorm (gradient U) 2 μ ≤ ENNReal.ofReal M)
    (hle : (r + |h - g| * M) ^ 2 + (Real.sqrt (2 * h) - Real.sqrt (2 * g)) ^ 2 * d ≤ s ^ 2) :
    ∃ c' : Coupling (ulaLawStep U h μ) (ulaLawStep U g ν),
      couplingCost c'.joint ≤ ENNReal.ofReal s := by
  let Q := stdGaussian E
  let f (p : E × E) := malaProposal U h p.1 p.2
  let j (p : E × E) := malaProposal U g p.1 p.2
  have hf : Measurable f := malaProposal_measurable U h L hLip
  have hj : Measurable j := malaProposal_measurable U g L hLip
  have := c.isProbabilityMeasure
  let F (p : (E × E) × E) := (f (p.1.1, p.2), j (p.1.2, p.2))
  have hF : Measurable F := (hf.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
    (hj.comp (measurable_fst.snd.prodMk measurable_snd))
  let c' : Coupling (ulaLawStep U h μ) (ulaLawStep U g ν) := {
    joint := (initialExtension c Q).map F
    fst := by
      rw [Measure.map_map measurable_fst hF]
      exact initialExtension_map c Q f hf
    snd := by
      rw [Measure.map_map measurable_snd hF]
      have hMeas : Measurable (fun p : (E × E) × E ↦ (p.1.2, p.2)) :=
        measurable_fst.snd.prodMk measurable_snd
      change (initialExtension c Q).map (j ∘ fun p ↦ (p.1.2, p.2)) = _
      rw [← Measure.map_map hj hMeas]
      unfold initialExtension ulaLawStep
      change ((c.joint.prod Q).map (Prod.map Prod.snd id)).map j = _
      rw [← Measure.map_prod_map _ _ measurable_snd measurable_id, c.snd, Measure.map_id] }
  refine ⟨c', ?_⟩
  change couplingCost ((initialExtension c Q).map F) ≤ _
  let D (p : E × E) := (p.1 - h • gradient U p.1) - (p.2 - g • gradient U p.2)
  have hcont := hLip.continuous
  have hd : Measurable D := by unfold D; fun_prop
  have he : (fun p : E × E ↦ p.1 - p.2) ∘ F =
      fun p ↦ D p.1 + (Real.sqrt (2 * h) - Real.sqrt (2 * g)) • p.2 := by
    funext p
    simp only [Function.comp_def, F, f, j, malaProposal, D, sub_smul]
    abel
  rw [couplingCost, eLpNorm_map_measure (by fun_prop) hF.aemeasurable, he]
  exact step_add_noise D hd (by positivity) hs _
    (step_drift U L hconv hU hLip c hg hstep hr hM hc hgrad) hle

private lemma step_recursion {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a * n + b * Real.sqrt n + a) ^ 2 + b ^ 2 ≤
      (a * ((n + 1 : ℕ) : ℝ) + b * Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 2 := by
  push_cast
  have hle := Real.sqrt_le_sqrt (show (n : ℝ) ≤ n + 1 by linarith)
  have hs := mul_le_mul_of_nonneg_left hle
    (show 0 ≤ 2 * a * ((n : ℝ) + 1) * b by positivity)
  have h₁ := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
  have h₂ := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
  linarith only [hs, congrArg (fun z : ℝ ↦ b ^ 2 * z) h₁,
    congrArg (fun z : ℝ ↦ b ^ 2 * z) h₂]

/-- The deterministic gradient perturbation costs order n and the centered
Gaussian perturbation costs order √n. The gradient bound is needed only along
the first trajectory. -/
theorem convex_ula_step_coupling (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (x : E)
    {h g M : ℝ} (hg : 0 ≤ g) (hstep : (L : ℝ) * g ≤ 2) (hM : 0 ≤ M)
    (hgrad : ∀ n : ℕ, eLpNorm (gradient U) 2 ((ulaLawStep U h)^[n] (Measure.dirac x)) ≤
      ENNReal.ofReal M) (n : ℕ) :
    wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x))
      ((ulaLawStep U g)^[n] (Measure.dirac x)) ≤
      ENNReal.ofReal (|h - g| * M * n + |Real.sqrt (2 * h) - Real.sqrt (2 * g)| *
        Real.sqrt d * Real.sqrt n) := by
  let a := |h - g| * M
  let b := |Real.sqrt (2 * h) - Real.sqrt (2 * g)| * Real.sqrt d
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  let r (k : ℕ) := a * k + b * Real.sqrt k
  have hr (k : ℕ) : 0 ≤ r k := by unfold r; positivity
  have hex (k : ℕ) : ∃ c : Coupling ((ulaLawStep U h)^[k] (Measure.dirac x))
      ((ulaLawStep U g)^[k] (Measure.dirac x)), couplingCost c.joint ≤ ENNReal.ofReal (r k) := by
    induction k with
    | zero =>
      let c : Coupling (Measure.dirac x) (Measure.dirac x) := {
        joint := Measure.dirac (x, x)
        fst := by simp
        snd := by simp }
      refine ⟨c, ?_⟩
      change couplingCost (Measure.dirac (x, x)) ≤ _
      have he : (fun p : E × E ↦ p.1 - p.2) =ᵐ[Measure.dirac (x, x)] (0 : E × E → E) :=
        by simp [Filter.EventuallyEq]
      simp [couplingCost, eLpNorm_congr_ae he, r]
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      have := ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac x) k
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hsq : b ^ 2 = (Real.sqrt (2 * h) - Real.sqrt (2 * g)) ^ 2 * d := by
        unfold b
        rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
      refine step_coupling U L hconv hU hLip c hg hstep (hr k) (hr (k + 1)) hM hc (hgrad k) ?_
      rw [← hsq]
      exact step_recursion ha hb k
  obtain ⟨c, hc⟩ := hex n
  exact (wasserstein2_le_couplingCost c).trans hc

variable [NeZero d]

/-- A1 gives a common gradient bound over all cold iterates and sufficiently
small steps. The step ceiling and gradient bound are independent of n. -/
theorem A1.ula_step_stability_exact {U : E → ℝ} (hu : A1 U) (x : E) :
    ∃ M H : ℝ, 0 < M ∧ 0 < H ∧ H ≤ 1 ∧ ∀ h g : ℝ, 0 < h → h ≤ H → 0 < g → g ≤ H →
      ∀ n : ℕ, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x))
        ((ulaLawStep U g)^[n] (Measure.dirac x)) ≤
        ENNReal.ofReal (|h - g| * M * n + |Real.sqrt (2 * h) - Real.sqrt (2 * g)| *
          Real.sqrt d * Real.sqrt n) := by
  obtain ⟨hconv, hU, ⟨L, hL, hLip⟩, hZ⟩ := hu
  obtain ⟨c, hmin⟩ := convex_gibbs_exists_minimizer U hU.continuous hconv hZ
  have hm : IsMinOn U univ c := fun z _ ↦ hmin z
  obtain ⟨hR, ht⟩ := convex_ula_root_radius U hconv hU hZ c hm 1 zero_lt_one
  let η := 1 / rootSublevelRadius U c 1
  have hη : 0 < η := one_div_pos.mpr hR
  let M := coldOrbitRadius (rootA d L η 1) c x
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one
    (le_max_of_le_right (one_le_harrisRadius _))
  have hH : 0 < rootMaxStep L η := by unfold rootMaxStep rootExponent; positivity
  refine ⟨L * M, rootMaxStep L η, mul_pos hL hM, hH,
    (min_le_left _ _).trans (by norm_num), ?_⟩
  intro h g hh hle hg hge n
  have hcap : g ≤ 1 / (4 * (L : ℝ)) :=
    hge.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hstep : (L : ℝ) * g ≤ 2 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 4 * (L : ℝ))).mp hcap]
  exact convex_ula_step_coupling U L hconv hU hLip x hg.le hstep (mul_pos hL hM).le
    (step_orbit_gradient U L hLip c hm x hM.le
      (convex_ula_cold_orbit U L hconv hU hLip c hm η 1 hη zero_le_one ht x hh hle)) n

private lemma step_sqrt_bounds {h g : ℝ} (hh : 0 < h) (hg : 0 < g) :
    |Real.sqrt h - Real.sqrt g| ≤ |h - g| / Real.sqrt h ∧
    |Real.sqrt h - Real.sqrt g| ≤ Real.sqrt |h - g| := by
  have hs : |Real.sqrt h - Real.sqrt g| * (Real.sqrt h + Real.sqrt g) = |h - g| := by
    rw [← abs_of_nonneg (show 0 ≤ Real.sqrt h + Real.sqrt g by positivity),
      ← abs_mul, sub_mul, mul_add, mul_add]
    congr 1
    linarith only [Real.sq_sqrt hh.le, Real.sq_sqrt hg.le]
  constructor
  · rw [le_div_iff₀ (by positivity : 0 < Real.sqrt h)]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg g))
      (abs_nonneg _)).trans_eq hs
  · apply Real.le_sqrt (abs_nonneg _) (abs_nonneg _) |>.mpr
    rw [pow_two, ← hs]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr
      ⟨by linarith [Real.sqrt_nonneg g], by linarith [Real.sqrt_nonneg h]⟩) (abs_nonneg _)

private lemma step_cost (d n : ℕ) {h g M v : ℝ}
    (hv : |Real.sqrt h - Real.sqrt g| ≤ v) :
    |h - g| * M * n + |Real.sqrt (2 * h) - Real.sqrt (2 * g)| *
        Real.sqrt d * Real.sqrt n ≤
      M * (n * |h - g|) + Real.sqrt 2 * Real.sqrt d * (Real.sqrt n * v) := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply add_le_add (le_of_eq (by ring))
  rw [show Real.sqrt 2 * |Real.sqrt h - Real.sqrt g| * Real.sqrt d * Real.sqrt n =
    Real.sqrt 2 * Real.sqrt d * (Real.sqrt n * |Real.sqrt h - Real.sqrt g|) by ring]
  gcongr

private lemma step_cost_simple (d n : ℕ) {h g M v : ℝ} (hM : 0 < M)
    (hu : |h - g| ≤ v) (hv : |Real.sqrt h - Real.sqrt g| ≤ v) :
    |h - g| * M * n + |Real.sqrt (2 * h) - Real.sqrt (2 * g)| *
        Real.sqrt d * Real.sqrt n ≤
      (M + Real.sqrt 2 * Real.sqrt d) * n * v := by
  have hv' : 0 ≤ v := (abs_nonneg _).trans hv
  have hn : Real.sqrt n ≤ (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with en | hp
    · simp [en]
    have hp' : (1 : ℝ) ≤ n := by exact_mod_cast hp
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  refine (step_cost d n (M := M) hv).trans ?_
  rw [mul_assoc (M + _), add_mul]
  gcongr

/-- A uniform square-root modulus at zero for the step parameter. -/
theorem A1.ula_step_stability {U : E → ℝ} (hu : A1 U) (x : E) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ h g : ℝ, 0 < h → h ≤ H → 0 < g → g ≤ H →
      ∀ n : ℕ, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x))
        ((ulaLawStep U g)^[n] (Measure.dirac x)) ≤
        ENNReal.ofReal (C * n * Real.sqrt |h - g|) := by
  obtain ⟨M, H, hM, hH, hH₁, hcost⟩ := hu.ula_step_stability_exact x
  refine ⟨M + Real.sqrt 2 * Real.sqrt d, H, by positivity, hH, ?_⟩
  intro h g hh h₁ hg h₂ n
  have hle : |h - g| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have he : |h - g| ≤ Real.sqrt |h - g| :=
    (Real.le_sqrt (abs_nonneg _) (abs_nonneg _)).mpr
      (by rw [pow_two]; exact mul_le_of_le_one_right (abs_nonneg _) hle)
  exact (hcost h g hh h₁ hg h₂ n).trans
    (ENNReal.ofReal_le_ofReal (step_cost_simple d n hM he (step_sqrt_bounds hh hg).2))

/-- Away from zero the comparison is Lipschitz, with an explicit step dependence. -/
theorem A1.ula_step_stability_lip {U : E → ℝ} (hu : A1 U) (x : E) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ h g : ℝ, 0 < h → h ≤ H → 0 < g → g ≤ H →
      ∀ n : ℕ, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x))
        ((ulaLawStep U g)^[n] (Measure.dirac x)) ≤
        ENNReal.ofReal (C * n * (|h - g| / Real.sqrt h)) := by
  obtain ⟨M, H, hM, hH, hH₁, hcost⟩ := hu.ula_step_stability_exact x
  refine ⟨M + Real.sqrt 2 * Real.sqrt d, H, by positivity, hH, ?_⟩
  intro h g hh h₁ hg h₂ n
  have he : |h - g| ≤ |h - g| / Real.sqrt h := by
    rw [le_div_iff₀ (by positivity : 0 < Real.sqrt h)]
    apply mul_le_of_le_one_right (abs_nonneg _)
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (h₁.trans hH₁)
  exact (hcost h g hh h₁ hg h₂ n).trans
    (ENNReal.ofReal_le_ofReal (step_cost_simple d n hM he (step_sqrt_bounds hh hg).1))

/-- Keeping the square-root dependence of Gaussian accumulation yields a
smaller perturbation bound when the number of steps is large. -/
theorem A1.ula_step_stability_sharp {U : E → ℝ} (hu : A1 U) (x : E) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ h g : ℝ, 0 < h → h ≤ H → 0 < g → g ≤ H →
      ∀ n : ℕ, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x))
        ((ulaLawStep U g)^[n] (Measure.dirac x)) ≤
        ENNReal.ofReal (C * (n * |h - g| + Real.sqrt n * (|h - g| / Real.sqrt h))) := by
  obtain ⟨M, H, hM, hH, _, hcost⟩ := hu.ula_step_stability_exact x
  let C := max M (Real.sqrt 2 * Real.sqrt d)
  refine ⟨C, H, hM.trans_le (le_max_left _ _), hH, ?_⟩
  intro h g hh h₁ hg h₂ n
  refine (hcost h g hh h₁ hg h₂ n).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (step_cost d n (M := M) (step_sqrt_bounds hh hg).1).trans ?_
  rw [mul_add C]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end ULA.Convex
