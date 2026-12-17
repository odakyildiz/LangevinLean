import UnadjustedLangevin.Convex.StationaryQuadrature
import UnadjustedLangevin.GibbsStationarity

set_option linter.style.header false

/-! # Uniform last-iterate bound for convex Gaussian ULA

Synchronous Gaussian steps are nonexpansive. An order-step defect for an
iterate of the target and exponential mixing to a fixed law imply a logarithmic
bias bound, uniformly in the number of algorithm iterations.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ULA.Convex

/-- The canonical number of ULA steps in a block of physical length at least one. -/
def convexUlaBlockLength (h : ℝ) : ℕ := ⌈1 / h⌉₊

/-- At step sizes at most one, the canonical block takes between one and two units of time. -/
theorem convex_ula_block_length_bounds {h : ℝ} (hh : 0 < h) (hOne : h ≤ 1) :
    0 < convexUlaBlockLength h ∧
      1 ≤ (convexUlaBlockLength h : ℝ) * h ∧ (convexUlaBlockLength h : ℝ) * h ≤ 2 := by
  have hReciprocal : 0 < 1 / h := one_div_pos.mpr hh
  have hLower := mul_le_mul_of_nonneg_right (Nat.le_ceil (1 / h)) hh.le
  have hUpper := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hReciprocal.le).le hh.le
  rw [div_mul_cancel₀ 1 hh.ne'] at hLower
  rw [add_mul, div_mul_cancel₀ 1 hh.ne', one_mul] at hUpper
  exact ⟨Nat.ceil_pos.mpr hReciprocal, hLower, hUpper.trans (by linarith)⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
/-- Shared noise cancels and the ordinary convex gradient step is
nonexpansive on the full stable step range. -/
theorem convex_proposal_nonexpansive (U : H → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 ≤ h)
    (hStep : (L : ℝ) * h ≤ 2) (x y ξ : H) :
    ‖malaProposal U h x ξ - malaProposal U h y ξ‖ ≤ ‖x - y‖ := by
  simp only [malaProposal, add_sub_add_right_eq_sub]
  have hFactor : (0 : ℝ) ≤ 1 - h * ((L : ℝ) / 2) := by nlinarith
  have hc := ULA.gradient_step_centered_contract x y (gradient U x) (gradient U y)
    0 (L : ℝ) h L.coe_nonneg hh
    (by simpa using convex_gradient_cocoercive U L hconv hU hLip x y)
  simp only [zero_add, sub_zero, abs_of_nonneg hFactor] at hc
  convert hc using 1
  ring

/-- The canonical Gaussian ULA transition is nonexpansive in quadratic
transport by extending every coupling with the same independent innovation. -/
theorem convex_ulaLawStep_wasserstein2_le (U : H → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 ≤ h)
    (hStep : (L : ℝ) * h ≤ 2) (μ ν : Measure H) [IsProbabilityMeasure μ] :
    wasserstein2 (ulaLawStep U h μ) (ulaLawStep U h ν) ≤ wasserstein2 μ ν := by
  let Q := stdGaussian H
  let f : H × H → H := fun p ↦ malaProposal U h p.1 p.2
  have hf : Measurable f := malaProposal_measurable U h L hLip
  apply le_iInf
  intro c
  have := c.isProbabilityMeasure
  let F : (H × H) × H → H × H :=
    fun p ↦ (f (p.1.1, p.2), f (p.1.2, p.2))
  have hF : Measurable F := (hf.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
    (hf.comp (measurable_fst.snd.prodMk measurable_snd))
  let c' : Coupling (ulaLawStep U h μ) (ulaLawStep U h ν) := {
    joint := (initialExtension c Q).map F
    fst := by
      rw [Measure.map_map measurable_fst hF]
      exact initialExtension_map c Q f hf
    snd := by
      rw [Measure.map_map measurable_snd hF]
      have hMeas : Measurable (fun p : (H × H) × H ↦ (p.1.2, p.2)) :=
        measurable_fst.snd.prodMk measurable_snd
      change (initialExtension c Q).map (f ∘ fun p ↦ (p.1.2, p.2)) = _
      rw [← Measure.map_map hf hMeas]
      unfold initialExtension ulaLawStep
      change ((c.joint.prod Q).map (Prod.map Prod.snd id)).map f = _
      rw [← Measure.map_prod_map _ _ measurable_snd measurable_id, c.snd, Measure.map_id] }
  apply (wasserstein2_le_couplingCost c').trans
  change couplingCost ((initialExtension c Q).map F) ≤ couplingCost c.joint
  rw [couplingCost, eLpNorm_map_measure (by fun_prop) hF.aemeasurable,
    ← initialExtension_cost c Q]
  apply eLpNorm_mono_ae (by fun_prop)
  exact Filter.Eventually.of_forall fun p ↦
    convex_proposal_nonexpansive U L hconv hU hLip hh hStep p.1.1 p.1.2 p.2

/-- A Gaussian Euler step preserves the finite second moment of its input law. -/
theorem ulaLawStep_memLp_two (U : H → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
    (h : ℝ) (μ : Measure H) [IsProbabilityMeasure μ] (hμ : MemLp (fun x : H ↦ x) 2 μ) :
    MemLp (fun x : H ↦ x) 2 (ulaLawStep U h μ) := by
  have hCentered : MemLp (fun x ↦ gradient U x - gradient U 0) 2 μ :=
    (ULA.centered_lipschitz hLip).comp_memLp (by simp) hμ
  have hg : MemLp (gradient U) 2 μ := by
    simpa only [Pi.add_def, sub_add_cancel] using hCentered.add (memLp_const (gradient U 0))
  have hz : MemLp (fun z : H ↦ z) 2 (stdGaussian H) :=
    IsGaussian.memLp_id (stdGaussian H) 2 (by norm_num)
  have hProposal : MemLp (fun p : H × H ↦ malaProposal U h p.1 p.2) 2 (μ.prod (stdGaussian H)) := by
    have hState := (hμ.comp_fst (stdGaussian H)).sub ((hg.comp_fst (stdGaussian H)).const_smul h)
    simpa only [malaProposal, Pi.add_apply, Pi.sub_apply, Pi.smul_apply] using!
      hState.add ((hz.comp_snd μ).const_smul (Real.sqrt (2 * h)))
  rw [ulaLawStep]
  exact (memLp_map_measure_iff (by fun_prop) (malaProposal_measurable U h L hLip).aemeasurable).2
    hProposal

/-- Probability is preserved along every iterate of the Gaussian law step. -/
theorem ulaLawStep_iterate_isProbability (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (h : ℝ) (μ : Measure H)
    [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure ((ulaLawStep U h)^[n] μ) := by
  induction n with
  | zero => exact ‹IsProbabilityMeasure μ›
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := ih
    constructor
    rw [ulaLawStep, Measure.map_apply (malaProposal_measurable U h L hLip)
      MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- The same nonexpansivity holds over any deterministic block of iterations. -/
theorem convex_ulaLawStep_iterate_wasserstein2_le (U : H → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 ≤ h)
    (hStep : (L : ℝ) * h ≤ 2) (μ ν : Measure H) [IsProbabilityMeasure μ] (n : ℕ) :
    wasserstein2 ((ulaLawStep U h)^[n] μ) ((ulaLawStep U h)^[n] ν) ≤ wasserstein2 μ ν := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have := ulaLawStep_iterate_isProbability U L hLip h μ n
    exact (convex_ulaLawStep_wasserstein2_le U L hconv hU hLip hh hStep _ _).trans ih

/-- Iterate a finite block defect using nonexpansivity and the extended
Wasserstein triangle inequality. This also supplies finiteness at every block. -/
theorem convex_ula_block_defect (U : H → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 ≤ h)
    (hStep : (L : ℝ) * h ≤ 2) (π : Measure H) [IsProbabilityMeasure π]
    (m N : ℕ) (B : ℝ≥0∞)
    (hBlock : wasserstein2 ((ulaLawStep U h)^[m] π) π ≤ B) :
    wasserstein2 ((ulaLawStep U h)^[m * N] π) π ≤ N * B := by
  induction N with
  | zero =>
    simp only [Nat.mul_zero, Function.iterate_zero_apply, Nat.cast_zero, zero_mul]
    let c : Coupling π π := {
      joint := π.map (fun x ↦ (x, x))
      fst := by rw [Measure.map_map measurable_fst (by fun_prop)]; exact Measure.map_id
      snd := by rw [Measure.map_map measurable_snd (by fun_prop)]; exact Measure.map_id }
    apply (wasserstein2_le_couplingCost c).trans
    change couplingCost (π.map (fun x ↦ (x, x))) ≤ 0
    rw [couplingCost, eLpNorm_map_measure (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  | succ N ih =>
    rw [Nat.mul_succ, add_comm (m * N) m, Function.iterate_add_apply]
    have := ulaLawStep_iterate_isProbability U L hLip h π (m * N)
    have := ulaLawStep_iterate_isProbability U L hLip h π m
    have := ulaLawStep_iterate_isProbability U L hLip h ((ulaLawStep U h)^[m * N] π) m
    calc
      _ ≤ wasserstein2 ((ulaLawStep U h)^[m] ((ulaLawStep U h)^[m * N] π))
          ((ulaLawStep U h)^[m] π) + wasserstein2 ((ulaLawStep U h)^[m] π) π :=
        WassersteinMixing.wasserstein2_triangle _ _ _
      _ ≤ N * B + B := add_le_add
        ((convex_ulaLawStep_iterate_wasserstein2_le U L hconv hU hLip hh hStep _ _ m).trans ih)
        hBlock
      _ = (↑(N + 1) : ℝ≥0∞) * B := by simp [add_mul]

/-- Ceiling the logarithmic mixing time balances the exponential transient
with the linearly accumulated defect. -/
theorem logarithmic_bias_of_exponential_and_linear {h r A D b : ℝ}
    (hh : 0 < h) (hOne : h ≤ 1) (hr : 0 < r) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hError : ∀ N : ℕ, b ≤ A * Real.exp (-(r * N)) + N * (D * h)) :
    b ≤ h * (A + D + D / r * Real.log (1 / h)) := by
  have hLog : 0 ≤ Real.log (1 / h) := Real.log_nonneg ((le_div_iff₀ hh).2 (by simpa))
  let N := ⌈Real.log (1 / h) / r⌉₊
  have hLower : Real.log (1 / h) / r ≤ (N : ℝ) := Nat.le_ceil _
  have hUpper : (N : ℝ) ≤ Real.log (1 / h) / r + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hLog hr.le)).le
  have hExp : Real.exp (-(r * N)) ≤ h := by
    have hTime := (div_le_iff₀ hr).1 hLower
    calc
      _ ≤ Real.exp (-Real.log (1 / h)) := Real.exp_le_exp.mpr (by linarith)
      _ = h := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  calc
    _ ≤ A * Real.exp (-(r * N)) + N * (D * h) := hError N
    _ ≤ A * h + (Real.log (1 / h) / r + 1) * (D * h) :=
      add_le_add (mul_le_mul_of_nonneg_left hExp hA)
        (mul_le_mul_of_nonneg_right hUpper (mul_nonneg hD hh.le))
    _ = _ := by ring

/-- If the target-started chain mixes geometrically to a fixed probability law
on blocks and one block has order-step defect, that law has near-linear bias.
The estimates are supplied in extended transport to retain finiteness. -/
theorem convex_ula_stationary_bias (U : H → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h A D r : ℝ}
    (hh : 0 < h) (hOne : h ≤ 1) (hStep : (L : ℝ) * h ≤ 2)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hr : 0 < r)
    (π πh : Measure H) [IsProbabilityMeasure π] [IsProbabilityMeasure πh] (m : ℕ)
    (hBlock : wasserstein2 ((ulaLawStep U h)^[m] π) π ≤ ENNReal.ofReal (D * h))
    (hMix : ∀ N : ℕ, wasserstein2 ((ulaLawStep U h)^[m * N] π) πh ≤
      ENNReal.ofReal (A * Real.exp (-(r * N)))) :
    wasserstein2 πh π ≤ ENNReal.ofReal (h * (A + D + D / r * Real.log (1 / h))) := by
  have hError (N : ℕ) : wasserstein2 πh π ≤
      ENNReal.ofReal (A * Real.exp (-(r * N)) + N * (D * h)) := by
    have := ulaLawStep_iterate_isProbability U L hLip h π (m * N)
    have hDefect := convex_ula_block_defect U L hconv hU hLip hh.le hStep π m N _ hBlock
    calc
      _ ≤ wasserstein2 πh ((ulaLawStep U h)^[m * N] π) +
          wasserstein2 ((ulaLawStep U h)^[m * N] π) π :=
        WassersteinMixing.wasserstein2_triangle _ _ _
      _ ≤ ENNReal.ofReal (A * Real.exp (-(r * N))) + N * ENNReal.ofReal (D * h) :=
        add_le_add ((WassersteinMixing.wasserstein2_symm _ _).le.trans (hMix N)) hDefect
      _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
        simp
  have hFinite : wasserstein2 πh π ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hError 0)
  have hReal (N : ℕ) : wasserstein2Real πh π ≤ A * Real.exp (-(r * N)) + N * (D * h) := by
    simpa [wasserstein2Real, ENNReal.toReal_ofReal (by positivity : 0 ≤
      A * Real.exp (-(r * N)) + N * (D * h))] using ENNReal.toReal_mono
        ENNReal.ofReal_ne_top (hError N)
  have hBias := logarithmic_bias_of_exponential_and_linear hh hOne hr hA hD hReal
  rw [← ENNReal.ofReal_toReal hFinite]
  exact ENNReal.ofReal_le_ofReal hBias

/-- Last-iterate bound for the canonical convex ULA law. The two analytic
inputs are block mixing and the stationary one-block comparison. -/
theorem convex_ula_uniform_wasserstein2_le (U : H → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h A D r : ℝ}
    (hh : 0 < h) (hOne : h ≤ 1) (hStep : (L : ℝ) * h ≤ 2)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hr : 0 < r)
    (μ π πh : Measure H) [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    [IsProbabilityMeasure πh] (m n : ℕ) {transient : ℝ} (hTransient : 0 ≤ transient)
    (hBlock : wasserstein2 ((ulaLawStep U h)^[m] π) π ≤ ENNReal.ofReal (D * h))
    (hMix : ∀ N : ℕ, wasserstein2 ((ulaLawStep U h)^[m * N] π) πh ≤
      ENNReal.ofReal (A * Real.exp (-(r * N))))
    (hStart : wasserstein2 ((ulaLawStep U h)^[n] μ) πh ≤ ENNReal.ofReal transient) :
    wasserstein2 ((ulaLawStep U h)^[n] μ) π ≤
      ENNReal.ofReal (transient + h * (A + D + D / r * Real.log (1 / h))) := by
  have := ulaLawStep_iterate_isProbability U L hLip h μ n
  have hLog : 0 ≤ Real.log (1 / h) := Real.log_nonneg ((le_div_iff₀ hh).2 (by simpa))
  rw [ENNReal.ofReal_add hTransient (by positivity)]
  exact (WassersteinMixing.wasserstein2_triangle _ πh π).trans
    (add_le_add hStart (convex_ula_stationary_bias U L hconv hU hLip hh hOne hStep
      hA hD hr π πh m hBlock hMix))

/-- Translate the exponential estimate at block boundaries to a geometric
transient at every Gaussian ULA iterate using nonexpansive remainder steps. -/
theorem convex_ula_geometric_of_block_mixing (U : H → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h A r : ℝ} (hh : 0 < h)
    (hStep : (L : ℝ) * h ≤ 2) (hA : 0 ≤ A) (hr : 0 < r)
    (μ πh : Measure H) [IsProbabilityMeasure μ] (hInvariant : ulaLawStep U h πh = πh)
    (m n : ℕ) (hm : 0 < m) (hTime : (m : ℝ) * h ≤ 2)
    (hMix : ∀ j : ℕ, wasserstein2 ((ulaLawStep U h)^[m * j] μ) πh ≤
      ENNReal.ofReal (A * Real.exp (-(r * j)))) :
    wasserstein2 ((ulaLawStep U h)^[n] μ) πh ≤
      ENNReal.ofReal ((A * Real.exp r) * Real.exp (-(r / 2) * n * h)) := by
  let j := n / m
  let k := n % m
  have hDiv : k + m * j = n := Nat.mod_add_div _ _
  have hLt : n < m * (j + 1) := by
    rw [← hDiv, Nat.mul_succ]
    have hk : k < m := Nat.mod_lt _ hm
    omega
  have hPhysical : (n : ℝ) * h ≤ 2 * ((j : ℝ) + 1) := by
    have hCast : (n : ℝ) ≤ (m : ℝ) * ((j : ℝ) + 1) := by exact_mod_cast hLt.le
    calc
      _ ≤ ((m : ℝ) * ((j : ℝ) + 1)) * h := mul_le_mul_of_nonneg_right hCast hh.le
      _ = ((m : ℝ) * h) * ((j : ℝ) + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hTime (by positivity)
  have hExponent : -(r * (j : ℝ)) ≤ r + (-(r / 2) * n * h) := by
    nlinarith [mul_le_mul_of_nonneg_left hPhysical (half_pos hr).le]
  have hExp : A * Real.exp (-(r * (j : ℝ))) ≤
      (A * Real.exp r) * Real.exp (-(r / 2) * n * h) := by
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExponent) hA
  have := ulaLawStep_iterate_isProbability U L hLip h μ (m * j)
  calc
    _ = wasserstein2 ((ulaLawStep U h)^[k] ((ulaLawStep U h)^[m * j] μ))
        ((ulaLawStep U h)^[k] πh) := by
      rw [Function.iterate_fixed hInvariant, ← Function.iterate_add_apply, hDiv]
    _ ≤ wasserstein2 ((ulaLawStep U h)^[m * j] μ) πh :=
      convex_ulaLawStep_iterate_wasserstein2_le U L hconv hU hLip hh.le hStep _ _ k
    _ ≤ _ := (hMix j).trans (ENNReal.ofReal_le_ofReal hExp)

/-- Real-valued end-to-end bound in the iteration count and step size, given
the two geometric block estimates and the order-step stationary defect. -/
theorem convex_ula_uniform_geometric_wasserstein2Real_le (U : H → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h A A₀ D r : ℝ}
    (hh : 0 < h) (hOne : h ≤ 1) (hStep : (L : ℝ) * h ≤ 2)
    (hA : 0 ≤ A) (hA₀ : 0 ≤ A₀) (hD : 0 ≤ D) (hr : 0 < r)
    (μ π πh : Measure H) [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    [IsProbabilityMeasure πh] (hInvariant : ulaLawStep U h πh = πh)
    (m n : ℕ) (hm : 0 < m) (hTime : (m : ℝ) * h ≤ 2)
    (hBlock : wasserstein2 ((ulaLawStep U h)^[m] π) π ≤ ENNReal.ofReal (D * h))
    (hMix : ∀ j : ℕ, wasserstein2 ((ulaLawStep U h)^[m * j] π) πh ≤
      ENNReal.ofReal (A * Real.exp (-(r * j))))
    (hMixStart : ∀ j : ℕ, wasserstein2 ((ulaLawStep U h)^[m * j] μ) πh ≤
      ENNReal.ofReal (A₀ * Real.exp (-(r * j)))) :
    wasserstein2Real ((ulaLawStep U h)^[n] μ) π ≤
      (A₀ * Real.exp r) * Real.exp (-(r / 2) * n * h) +
        h * (A + D + D / r * Real.log (1 / h)) := by
  have hStart := convex_ula_geometric_of_block_mixing U L hconv hU hLip hh hStep hA₀ hr
    μ πh hInvariant m n hm hTime hMixStart
  have hBound := convex_ula_uniform_wasserstein2_le U L hconv hU hLip hh hOne hStep
    hA hD hr μ π πh m n (by positivity) hBlock hMix hStart
  have hLog : 0 ≤ Real.log (1 / h) := Real.log_nonneg ((le_div_iff₀ hh).2 (by simpa))
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hBound

/-- Specialization to the canonical physical-time block and the
`h log(e / h)` form of the last-iterate bias. The invariant law, the two
block mixing bounds, and the one-block defect remain explicit inputs. -/
theorem convex_ula_uniform_geometric_canonical_wasserstein2Real_le
    (U : H → ℝ) (L : ℝ≥0) (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h A A₀ D r : ℝ}
    (hh : 0 < h) (hOne : h ≤ 1) (hStep : (L : ℝ) * h ≤ 2)
    (hA : 0 ≤ A) (hA₀ : 0 ≤ A₀) (hD : 0 ≤ D) (hr : 0 < r)
    (μ π πh : Measure H) [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    [IsProbabilityMeasure πh] (hInvariant : ulaLawStep U h πh = πh) (n : ℕ)
    (hBlock : wasserstein2 ((ulaLawStep U h)^[convexUlaBlockLength h] π) π ≤
      ENNReal.ofReal (D * h))
    (hMix : ∀ j : ℕ, wasserstein2 ((ulaLawStep U h)^[convexUlaBlockLength h * j] π) πh ≤
      ENNReal.ofReal (A * Real.exp (-(r * j))))
    (hMixStart : ∀ j : ℕ, wasserstein2 ((ulaLawStep U h)^[convexUlaBlockLength h * j] μ) πh ≤
      ENNReal.ofReal (A₀ * Real.exp (-(r * j)))) :
    wasserstein2Real ((ulaLawStep U h)^[n] μ) π ≤
      (A₀ * Real.exp r) * Real.exp (-(r / 2) * n * h) +
        (A + D + D / r) * (h * Real.log (Real.exp 1 / h)) := by
  obtain ⟨hm, _, hTime⟩ := convex_ula_block_length_bounds hh hOne
  refine (convex_ula_uniform_geometric_wasserstein2Real_le U L hconv hU hLip hh hOne hStep
    hA hA₀ hD hr μ π πh hInvariant (convexUlaBlockLength h) n hm hTime
    hBlock hMix hMixStart).trans (add_le_add le_rfl ?_)
  have hLog : 0 ≤ Real.log (1 / h) := Real.log_nonneg ((le_div_iff₀ hh).2 (by simpa))
  have hLogEq : Real.log (Real.exp 1 / h) = 1 + Real.log (1 / h) := by
    rw [div_eq_mul_one_div, Real.log_mul (Real.exp_ne_zero _) (one_div_ne_zero hh.ne'),
      Real.log_exp]
  have hBias : A + D + D / r * Real.log (1 / h) ≤
      (A + D + D / r) * (1 + Real.log (1 / h)) := by
    nlinarith [mul_nonneg (add_nonneg hA hD) hLog, div_nonneg hD hr.le]
  rw [hLogEq]
  calc
    _ ≤ h * ((A + D + D / r) * (1 + Real.log (1 / h))) :=
      mul_le_mul_of_nonneg_left hBias hh.le
    _ = _ := by ring

/-- Reversible quadrature for a stationary diffusion block gives an order-step
defect for the actual Gaussian ULA law. Independence identifies the recursion
with the canonical law; the endpoint coupling also proves finiteness. -/
theorem convex_ula_block_defect_of_reversible_quadrature
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : H → ℝ) (L : ℝ≥0) (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U))
    (Y : ℕ → ℝ → Lp H 2 P) (W : ℕ → Lp H 2 P) (m : ℕ)
    {h varianceRate : ℝ} (hh : 0 ≤ h) (hVariance : 0 ≤ varianceRate)
    (hStep : (L : ℝ) * h ≤ 2) (hTime : (m : ℝ) * h ≤ 2)
    (hYContinuous : ∀ j < m, Continuous (Y j))
    (hDiffusion : ∀ j < m, Y (j + 1) 0 = Y j 0 -
      (∫ s in 0..h, lpDrift P (gradient U) hLip (Y j s)) + Real.sqrt (2 * h) • W j)
    (data : ReversibleQuadrature (fun j ↦ ∫ s in 0..h,
      lpDrift P (gradient U) hLip (Y j s) - lpDrift P (gradient U) hLip (Y j 0)) h varianceRate m)
    (hIndependent : IndepFun (Y 0 0) (fun ω j ↦ W j ω) P)
    (hInnovations : iIndepFun (fun j ω ↦ W j ω) P)
    (hGaussian : ∀ j, P.map (W j) = stdGaussian H)
    (π : Measure H) (hInitial : P.map (Y 0 0) = π) (hStationary : P.map (Y m 0) = π) :
    wasserstein2 ((ulaLawStep U h)^[m] π) π ≤
      ENNReal.ofReal (((1 + 2 * (L : ℝ)) * Real.sqrt (varianceRate * 2 / 3)) * h) := by
  let X := Hilbert.lpChain P U h hLip (Y 0 0) W
  have hLaw : P.map (X m) = (ulaLawStep U h)^[m] π := by
    rw [hilbert_lpChain_law_eq_ulaLawStep P U h L hLip (Y 0 0) W hIndependent
      hInnovations hGaussian, hInitial]
  rw [← hLaw, ← hStationary]
  apply (wasserstein2_le_Lp_cost P (X m) (Y m 0)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hEndpoint := lp_convex_stationary_quadrature_euler_le P U L hconv hU hLip
    X Y (fun j ↦ Real.sqrt (2 * h) • W j) m hh hVariance hStep (by rfl) hYContinuous
    (fun j _ ↦ rfl) hDiffusion data
  refine hEndpoint.trans ?_
  calc
    _ ≤ (1 + 2 * (L : ℝ)) * (h * Real.sqrt (varianceRate * 2 / 3)) := by
      have hFactors : 1 + (L : ℝ) * ((m : ℝ) * h) ≤ 1 + 2 * (L : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hTime L.coe_nonneg]
      have hRoot : Real.sqrt (varianceRate * ((m : ℝ) * h) / 3) ≤
          Real.sqrt (varianceRate * 2 / 3) := by
        apply Real.sqrt_le_sqrt
        linarith [mul_le_mul_of_nonneg_left hTime hVariance]
      exact mul_le_mul hFactors (mul_le_mul_of_nonneg_left hRoot hh)
        (by positivity) (by positivity)
    _ = _ := by ring

end ULA.Convex
