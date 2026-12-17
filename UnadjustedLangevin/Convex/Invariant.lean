import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import UnadjustedLangevin.Convex.FirstOrder
import UnadjustedLangevin.Convex.Harris

set_option linter.style.header false

/-! # Limits of convex ULA iterates in quadratic Wasserstein distance -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ULA.Convex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- A tight sequence of probability measures has a weakly convergent subsequence. -/
private theorem exists_weak_subsequence {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
    (μ : ℕ → ProbabilityMeasure E)
    (hμ : IsTightMeasureSet (range fun n ↦ (μ n : Measure E))) :
    ∃ (ν : ProbabilityMeasure E) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  have hcompact : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    refine hμ.subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact mem_range_self n
  obtain ⟨ν, -, φ, hφ, hlim⟩ := hcompact.isSeqCompact.subseq_of_frequently_in
    (x := μ) (Eventually.of_forall (fun n ↦ subset_closure (mem_range_self n))).frequently
  exact ⟨ν, φ, hφ, hlim⟩

private theorem weak_limit_tight {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hμ : Tendsto μ atTop (𝓝 ν)) :
    IsTightMeasureSet (range fun n ↦ (μ n : Measure E)) := by
  have hcompact : IsCompact (closure (insert ν (range μ))) :=
    hμ.isCompact_insert_range.closure
  refine (isTightMeasureSet_of_isCompact_closure hcompact).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨μ n, mem_insert_of_mem _ (mem_range_self n), rfl⟩

omit [CompleteSpace H] in
private theorem couplingCost_eq_squared_lintegral (γ : Measure (H × H)) :
    couplingCost γ =
      (∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂γ) ^ (1 / 2 : ℝ) := by
  rw [couplingCost, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
    (by fun_prop)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ofReal_norm,
    ENNReal.ofReal_pow (norm_nonneg _)]

/-- Weakly converging pairs of laws admit a limit coupling when their costs are
eventually bounded above by every number above the proposed limit cost. -/
theorem exists_weak_limit_coupling (μs νs : ℕ → ProbabilityMeasure H)
    (μ ν : ProbabilityMeasure H) (hμ : Tendsto μs atTop (𝓝 μ))
    (hν : Tendsto νs atTop (𝓝 ν))
    (cs : ∀ n, Coupling (μs n : Measure H) (νs n : Measure H))
    (C : ℝ≥0∞)
    (hcost : ∀ b > C, ∀ᶠ n in atTop, couplingCost (cs n).joint ≤ b) :
    ∃ c : Coupling (μ : Measure H) (ν : Measure H), couplingCost c.joint ≤ C := by
  let γs : ℕ → ProbabilityMeasure (H × H) :=
    fun n ↦ ⟨(cs n).joint, (cs n).isProbabilityMeasure⟩
  have htight : IsTightMeasureSet (range fun n ↦ (γs n : Measure (H × H))) := by
    apply IsTightMeasureSet.prodMk
    · refine (weak_limit_tight hμ).subset ?_
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (cs n).fst.symm⟩
    · refine (weak_limit_tight hν).subset ?_
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (cs n).snd.symm⟩
  obtain ⟨γ, φ, hφ, hlim⟩ := exists_weak_subsequence γs htight
  have hfst (n : ℕ) : (γs n).map Prod.fst = μs n := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map _]
    exact (cs n).fst
  have hsnd (n : ℕ) : (γs n).map Prod.snd = νs n := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map _]
    exact (cs n).snd
  have hγfst : γ.map Prod.fst = μ := by
    apply tendsto_nhds_unique _ (hμ.comp hφ.tendsto_atTop)
    have ht := ((ProbabilityMeasure.continuous_map continuous_fst).tendsto γ).comp hlim
    change Tendsto (fun n ↦ (γs (φ n)).map Prod.fst) atTop (𝓝 _) at ht
    change Tendsto (fun n ↦ μs (φ n)) atTop (𝓝 _)
    simpa only [hfst] using ht
  have hγsnd : γ.map Prod.snd = ν := by
    apply tendsto_nhds_unique _ (hν.comp hφ.tendsto_atTop)
    have ht := ((ProbabilityMeasure.continuous_map continuous_snd).tendsto γ).comp hlim
    change Tendsto (fun n ↦ (γs (φ n)).map Prod.snd) atTop (𝓝 _) at ht
    change Tendsto (fun n ↦ νs (φ n)) atTop (𝓝 _)
    simpa only [hsnd] using ht
  let c : Coupling (μ : Measure H) (ν : Measure H) := {
    joint := γ
    fst := by rw [← ProbabilityMeasure.toMeasure_map _, hγfst]
    snd := by rw [← ProbabilityMeasure.toMeasure_map _, hγsnd] }
  refine ⟨c, le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_⟩
  have hliminf := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (f := fun z : H × H ↦ ‖z.1 - z.2‖ ^ 2) (by fun_prop) (fun z ↦ sq_nonneg _)
    (fun G hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG)
  have hintegral (κ : Measure (H × H)) :
      (∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂κ) = couplingCost κ ^ 2 := by
    rw [couplingCost_eq_squared_lintegral, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  simp_rw [hintegral] at hliminf
  have hliminf' : couplingCost c.joint ^ 2 ≤ b ^ 2 := by
    refine hliminf.trans (liminf_le_of_frequently_le ?_)
    have hb' := hφ.tendsto_atTop.eventually (hcost b hb)
    exact (hb'.mono fun n hn ↦ pow_le_pow_left' hn 2).frequently
  have hroot := ENNReal.rpow_le_rpow hliminf' (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_two, ← ENNReal.rpow_mul] at hroot
  norm_num at hroot
  exact hroot

/-- An eventual bound on quadratic Wasserstein distances survives weak limits of both laws. -/
theorem wasserstein2_le_of_weak_limits (μs νs : ℕ → ProbabilityMeasure H)
    (μ ν : ProbabilityMeasure H) (hμ : Tendsto μs atTop (𝓝 μ))
    (hν : Tendsto νs atTop (𝓝 ν)) (C : ℝ≥0∞)
    (hcost : ∀ᶠ n in atTop, wasserstein2 (μs n : Measure H) (νs n : Measure H) ≤ C) :
    wasserstein2 (μ : Measure H) (ν : Measure H) ≤ C := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  obtain ⟨N, hN⟩ := eventually_atTop.1 hcost
  let μt : ℕ → ProbabilityMeasure H := fun n ↦ μs (n + N)
  let νt : ℕ → ProbabilityMeasure H := fun n ↦ νs (n + N)
  have hcut : Tendsto (fun n : ℕ ↦ n + N) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right n N) tendsto_id
  have hexists (n : ℕ) : ∃ c : Coupling (μt n : Measure H) (νt n : Measure H),
      couplingCost c.joint < b :=
    iInf_lt_iff.1 ((hN (n + N) (Nat.le_add_left N n)).trans_lt hb)
  choose c hc using hexists
  obtain ⟨limit, hlimit⟩ := exists_weak_limit_coupling μt νt μ ν (hμ.comp hcut)
    (hν.comp hcut) c b (fun b' hb' ↦ Eventually.of_forall fun n ↦ ((hc n).trans hb').le)
  exact (wasserstein2_le_couplingCost limit).trans hlimit

/-- Quadratic Wasserstein distance separates probability measures. -/
theorem eq_of_wasserstein2_eq_zero (μ ν : ProbabilityMeasure H)
    (h : wasserstein2 (μ : Measure H) (ν : Measure H) = 0) : μ = ν := by
  have hexists (n : ℕ) : ∃ c : Coupling (μ : Measure H) (ν : Measure H),
      couplingCost c.joint < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    apply iInf_lt_iff.1
    rw [← wasserstein2, h, ENNReal.ofReal_pos]
    positivity
  choose c hc using hexists
  have hsmall : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have ht :=
        (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      change Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) at ht
      simpa only [one_div] using ht
    have ht := (ENNReal.continuous_ofReal.tendsto 0).comp hinv
    change Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal 0)) at ht
    simpa only [ENNReal.ofReal_zero] using ht
  obtain ⟨γ, hγ⟩ := exists_weak_limit_coupling (fun _ ↦ μ) (fun _ ↦ ν)
    μ ν tendsto_const_nhds tendsto_const_nhds c 0 fun b hb ↦
      (hsmall.eventually (gt_mem_nhds hb)).mono fun n hn ↦ ((hc n).trans hn).le
  have heq := (eLpNorm_eq_zero_iff (μ := γ.joint) (p := 2)
    (f := fun z : H × H ↦ z.1 - z.2) (by norm_num)).1 (le_antisymm hγ bot_le)
  have heq' : (Prod.fst : H × H → H) =ᵐ[γ.joint] Prod.snd :=
    heq.mono fun z hz ↦ sub_eq_zero.mp hz
  apply ProbabilityMeasure.toMeasure_injective
  exact γ.fst.symm.trans ((Measure.map_congr heq').trans γ.snd)

/-- A tight sequence with a vanishing tail bound has a quadratic Wasserstein limit,
with the same distance bound from each member of the sequence. -/
theorem exists_wasserstein2_limit_of_tight (μs : ℕ → ProbabilityMeasure H)
    (htight : IsTightMeasureSet (range fun n ↦ (μs n : Measure H)))
    (B : ℕ → ℝ≥0∞) (hB : Tendsto B atTop (𝓝 0))
    (hbound : ∀ n m, n ≤ m →
      wasserstein2 (μs n : Measure H) (μs m : Measure H) ≤ B n) :
    ∃ ν : ProbabilityMeasure H,
      (∀ n, wasserstein2 (μs n : Measure H) (ν : Measure H) ≤ B n) ∧
      Tendsto (fun n ↦ wasserstein2 (μs n : Measure H) (ν : Measure H)) atTop (𝓝 0) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μs ∘ φ) atTop (𝓝 ν)) := by
  obtain ⟨ν, φ, hφ, hlim⟩ := exists_weak_subsequence μs htight
  have hlimit (n : ℕ) : wasserstein2 (μs n : Measure H) (ν : Measure H) ≤ B n :=
    wasserstein2_le_of_weak_limits (fun _ ↦ μs n) (μs ∘ φ) (μs n) ν
      tendsto_const_nhds hlim (B n)
      ((hφ.tendsto_atTop.eventually (eventually_ge_atTop n)).mono
        fun m hm ↦ hbound n (φ m) hm)
  exact ⟨ν, hlimit, tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hB (fun _ ↦ bot_le) hlimit, φ, hφ, hlim⟩

/-- Summing the consecutive gaps in a quadratic Wasserstein sequence from any index. -/
private theorem wasserstein2_subsequence_tail_le (μs : ℕ → ProbabilityMeasure H)
    (A r : ℝ) (hA : 0 ≤ A) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hGap : ∀ n, wasserstein2 (μs n : Measure H) (μs (n + 1) : Measure H) ≤
      ENNReal.ofReal (A * r ^ n)) (n m : ℕ) :
    wasserstein2 (μs n : Measure H) (μs (n + m) : Measure H) ≤
      ENNReal.ofReal (A / (1 - r) * r ^ n) := by
  have hgeom (k : ℕ) : (∑ i ∈ Finset.range k, r ^ i) ≤ 1 / (1 - r) := by
    apply (le_div_iff₀ (sub_pos.mpr hr₁)).2
    rw [geom_sum_mul_neg]
    linarith [pow_nonneg hr k]
  have hsum (k : ℕ) :
      wasserstein2 (μs n : Measure H) (μs (n + k) : Measure H) ≤
        ENNReal.ofReal (A * r ^ n * ∑ i ∈ Finset.range k, r ^ i) := by
    induction k with
    | zero =>
      simp only [Nat.add_zero, Finset.range_zero, Finset.sum_empty, mul_zero, ENNReal.ofReal_zero]
      have h := wasserstein2_le_random_cost (μs n : Measure H)
        (fun x : H ↦ x) (fun x : H ↦ x) measurable_id measurable_id
      simpa [Measure.map_id] using h
    | succ k hk =>
      rw [← Nat.add_assoc, Finset.sum_range_succ, mul_add,
        ENNReal.ofReal_add (by positivity) (by positivity)]
      have hs : A * r ^ n * r ^ k = A * r ^ (n + k) := by rw [pow_add, mul_assoc]
      rw [hs]
      exact (WassersteinMixing.wasserstein2_triangle _ (μs (n + k) : Measure H) _).trans
        (add_le_add hk (hGap (n + k)))
  apply (hsum m).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (A * r ^ n) * (1 / (1 - r)) :=
      mul_le_mul_of_nonneg_left (hgeom m) (by positivity)
    _ = _ := by ring

/-- A tight sequence with geometrically summable Wasserstein gaps converges in
quadratic Wasserstein distance, with an explicit bound on its remaining tail. -/
theorem exists_wasserstein2_limit_of_geometric_gaps (μs : ℕ → ProbabilityMeasure H)
    (htight : IsTightMeasureSet (range fun n ↦ (μs n : Measure H)))
    (A r : ℝ) (hA : 0 ≤ A) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hGap : ∀ n, wasserstein2 (μs n : Measure H) (μs (n + 1) : Measure H) ≤
      ENNReal.ofReal (A * r ^ n)) :
    ∃ ν : ProbabilityMeasure H,
      (∀ n, wasserstein2 (μs n : Measure H) (ν : Measure H) ≤
        ENNReal.ofReal (A / (1 - r) * r ^ n)) ∧
      Tendsto (fun n ↦ wasserstein2 (μs n : Measure H) (ν : Measure H)) atTop (𝓝 0) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μs ∘ φ) atTop (𝓝 ν)) := by
  let B : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (A / (1 - r) * r ^ n)
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr₁).const_mul (A / (1 - r))
  have hlim := (ENNReal.continuous_ofReal.tendsto _).comp hpow
  change Tendsto B atTop (𝓝 (ENNReal.ofReal ((A / (1 - r)) * 0))) at hlim
  rw [mul_zero, ENNReal.ofReal_zero] at hlim
  refine exists_wasserstein2_limit_of_tight μs htight B hlim ?_
  intro n m hnm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  exact wasserstein2_subsequence_tail_le μs A r hA hr hr₁ hGap n k

omit [CompleteSpace H] in
/-- A uniform moment of a function growing at least linearly at infinity
gives tightness in the original topology. -/
theorem isTightMeasureSet_of_uniform_radial_moment (μs : ℕ → ProbabilityMeasure H)
    (x₀ : H) (V : H → ℝ) (hV : Continuous V) (a M : ℝ) (ha : 0 < a) (hM : 0 ≤ M)
    (hVnorm : ∀ x, a * ‖x - x₀‖ ≤ V x)
    (hMoment : ∀ n, (∫⁻ x, ENNReal.ofReal (V x) ∂(μs n : Measure H)) ≤ ENNReal.ofReal M) :
    IsTightMeasureSet (range fun n ↦ (μs n : Measure H)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hεt : ε = ⊤
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ hεt ▸ le_top⟩
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  let s := M / ε.toReal + 1
  have hs : 0 < s := by dsimp [s]; positivity
  refine ⟨Metric.closedBall x₀ (s / a), isCompact_closedBall _ _, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hsubset : (Metric.closedBall x₀ (s / a))ᶜ ⊆ {x | ENNReal.ofReal s ≤ ENNReal.ofReal (V x)} := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    apply le_trans _ (hVnorm x)
    have hd : s / a < ‖x - x₀‖ := by
      simpa only [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] using hx
    linarith [(div_lt_iff₀ ha).1 hd]
  have hmeas : Measurable (fun x ↦ ENNReal.ofReal (V x)) :=
    (ENNReal.continuous_ofReal.comp hV).measurable
  calc
    _ ≤ (μs n : Measure H) {x | ENNReal.ofReal s ≤ ENNReal.ofReal (V x)} := measure_mono hsubset
    _ ≤ (∫⁻ x, ENNReal.ofReal (V x) ∂(μs n : Measure H)) / ENNReal.ofReal s :=
      meas_ge_le_lintegral_div hmeas.aemeasurable
        ((ENNReal.ofReal_pos.mpr hs).ne') ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal M / ENNReal.ofReal s :=
      ENNReal.div_le_div_right (hMoment n) _
    _ ≤ ε := by
      rw [← ENNReal.ofReal_div_of_pos hs, ← ENNReal.ofReal_toReal hεt]
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ hs).2
      have hidentity : ε.toReal * s = M + ε.toReal := by dsimp [s]; field_simp
      linarith

/-- A Gaussian ULA drift inequality for points controls the moment under the
one-step law of every initial probability. -/
theorem ulaLawStep_radial_moment_le (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (h : ℝ)
    (V : H → ℝ) (hV : Continuous V) (hV₀ : 0 ≤ V)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hDrift : ∀ x, (∫⁻ ξ, ENNReal.ofReal (V (malaProposal U h x ξ)) ∂stdGaussian H) ≤
      ENNReal.ofReal (A * V x + B)) (μ : Measure H) [IsProbabilityMeasure μ] :
    (∫⁻ x, ENNReal.ofReal (V x) ∂ulaLawStep U h μ) ≤
      ENNReal.ofReal A * (∫⁻ x, ENNReal.ofReal (V x) ∂μ) + ENNReal.ofReal B := by
  have hmeas : Measurable (fun x ↦ ENNReal.ofReal (V x)) :=
    (ENNReal.continuous_ofReal.comp hV).measurable
  have hproposal := malaProposal_measurable U h L hLip
  rw [ulaLawStep, lintegral_map hmeas hproposal,
    lintegral_prod (fun p ↦ ENNReal.ofReal (V (malaProposal U h p.1 p.2)))
      (hmeas.comp hproposal).aemeasurable]
  refine (lintegral_mono hDrift).trans ?_
  simp_rw [ENNReal.ofReal_add (mul_nonneg hA (hV₀ _)) hB, ENNReal.ofReal_mul hA]
  rw [lintegral_add_right (μ := μ) (f := fun x ↦ ENNReal.ofReal A * ENNReal.ofReal (V x))
      (g := fun _ ↦ ENNReal.ofReal B) measurable_const,
    lintegral_const_mul _ hmeas,
    lintegral_const, measure_univ, mul_one]

/-- The Gaussian ULA moment drift gives uniform bounds along all iterates. -/
theorem ulaLawStep_iterate_radial_moment_le (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (h : ℝ)
    (V : H → ℝ) (hV : Continuous V) (hV₀ : 0 ≤ V)
    (A B M : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (hAM : A * M + B ≤ M)
    (hDrift : ∀ x, (∫⁻ ξ, ENNReal.ofReal (V (malaProposal U h x ξ)) ∂stdGaussian H) ≤
      ENNReal.ofReal (A * V x + B)) (μ : Measure H) [IsProbabilityMeasure μ]
    (hInit : (∫⁻ x, ENNReal.ofReal (V x) ∂μ) ≤ ENNReal.ofReal M) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (V x) ∂((ulaLawStep U h)^[n] μ)) ≤ ENNReal.ofReal M := by
  induction n with
  | zero => exact hInit
  | succ n hn =>
    rw [Function.iterate_succ_apply']
    have := ulaLawStep_iterate_isProbability U L hLip h μ n
    refine (ulaLawStep_radial_moment_le U L hLip h V hV hV₀ A B hA hB hDrift _).trans ?_
    grw [hn, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_add (mul_nonneg hA hM) hB, hAM]

/-- Every quadratic Wasserstein limit of a nonexpansive probability-law orbit is fixed. -/
theorem fixed_of_wasserstein2_iterate_limit (K : ProbabilityMeasure H → ProbabilityMeasure H)
    (hK : ∀ μ ν, wasserstein2 (K μ : Measure H) (K ν : Measure H) ≤
      wasserstein2 (μ : Measure H) (ν : Measure H))
    (μ ν : ProbabilityMeasure H) (hlim :
      Tendsto (fun n ↦ wasserstein2 ((K^[n] μ : ProbabilityMeasure H) : Measure H)
        (ν : Measure H)) atTop (𝓝 0)) :
    K ν = ν := by
  apply eq_of_wasserstein2_eq_zero
  apply le_antisymm _ bot_le
  have hlim' := hlim.add (hlim.comp (tendsto_add_atTop_nat 1))
  rw [add_zero] at hlim'
  apply ge_of_tendsto' hlim'
  intro n
  change _ ≤ _ + wasserstein2 ((K^[n + 1] μ : ProbabilityMeasure H) : Measure H) (ν : Measure H)
  rw [Function.iterate_succ_apply']
  exact (WassersteinMixing.wasserstein2_triangle _ (K (K^[n] μ) : Measure H) _).trans
    (add_le_add ((hK ν (K^[n] μ)).trans_eq (WassersteinMixing.wasserstein2_symm _ _)) le_rfl)

/-- The Gaussian ULA transition on the bundled type of probability measures. -/
def ulaProbabilityStep (U : H → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
    (h : ℝ) (μ : ProbabilityMeasure H) : ProbabilityMeasure H :=
  ⟨ulaLawStep U h μ, ulaLawStep_iterate_isProbability U L hLip h μ 1⟩

@[simp] theorem ulaProbabilityStep_iterate_toMeasure (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (h : ℝ) (μ : ProbabilityMeasure H) (n : ℕ) :
    ((ulaProbabilityStep U L hLip h)^[n] μ : Measure H) =
      (ulaLawStep U h)^[n] (μ : Measure H) := by
  induction n with
  | zero => rfl
  | succ n hn =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change ulaLawStep U h _ = ulaLawStep U h _
    rw [hn]

/-- Tightness and the geometric block-defect bounds construct the invariant
law of the block kernel, with quadratic Wasserstein convergence and the same
Lyapunov moment bound as the iterates. -/
theorem convex_ula_exists_block_invariant_of_moments_and_gaps
    (U : H → ℝ) (L : ℝ≥0) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 ≤ h)
    (hStep : (L : ℝ) * h ≤ 2) (π : ProbabilityMeasure H) (m : ℕ)
    (x₀ : H) (V : H → ℝ) (hV : Continuous V) (a M : ℝ) (ha : 0 < a) (hM : 0 ≤ M)
    (hVnorm : ∀ x, a * ‖x - x₀‖ ≤ V x)
    (hMoment : ∀ n, (∫⁻ x, ENNReal.ofReal (V x)
        ∂((ulaLawStep U h)^[m * n] (π : Measure H))) ≤ ENNReal.ofReal M)
    (A r : ℝ) (hA : 0 ≤ A) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hGap : ∀ n,
      wasserstein2 ((ulaLawStep U h)^[m * (n + 1)] (π : Measure H))
        ((ulaLawStep U h)^[m * n] (π : Measure H)) ≤ ENNReal.ofReal (A * r ^ n)) :
    ∃ πh : ProbabilityMeasure H,
      (ulaLawStep U h)^[m] (πh : Measure H) = (πh : Measure H) ∧
      (∫⁻ x, ENNReal.ofReal (V x) ∂(πh : Measure H)) ≤ ENNReal.ofReal M ∧
      (∀ n, wasserstein2 ((ulaLawStep U h)^[m * n] (π : Measure H)) (πh : Measure H) ≤
        ENNReal.ofReal (A / (1 - r) * r ^ n)) ∧
      Tendsto (fun n ↦ wasserstein2 ((ulaLawStep U h)^[m * n] (π : Measure H))
        (πh : Measure H)) atTop (𝓝 0) := by
  let K := (ulaProbabilityStep U L hLip h)^[m]
  let μs (n : ℕ) := K^[n] π
  have hseq (n : ℕ) : (μs n : Measure H) = (ulaLawStep U h)^[m * n] (π : Measure H) := by
    dsimp only [μs, K]
    rw [← Function.iterate_mul, ulaProbabilityStep_iterate_toMeasure]
  have hMseq (n : ℕ) :
      (∫⁻ x, ENNReal.ofReal (V x) ∂(μs n : Measure H)) ≤ ENNReal.ofReal M := by
    rw [hseq]
    exact hMoment n
  have htight :=
    isTightMeasureSet_of_uniform_radial_moment μs x₀ V hV a M ha hM hVnorm hMseq
  have hGaps (n : ℕ) : wasserstein2 (μs n : Measure H) (μs (n + 1) : Measure H) ≤
      ENNReal.ofReal (A * r ^ n) := by
    rw [hseq, hseq, WassersteinMixing.wasserstein2_symm]
    exact hGap n
  obtain ⟨ν, hBound, hLim, φ, -, hWeak⟩ :=
    exists_wasserstein2_limit_of_geometric_gaps μs htight A r hA hr hr₁ hGaps
  have hK (μ ν : ProbabilityMeasure H) :
      wasserstein2 (K μ : Measure H) (K ν : Measure H) ≤
        wasserstein2 (μ : Measure H) (ν : Measure H) := by
    simp only [K, ulaProbabilityStep_iterate_toMeasure]
    exact convex_ulaLawStep_iterate_wasserstein2_le U L hconv hU hLip hh hStep _ _ m
  have hFixed := fixed_of_wasserstein2_iterate_limit K hK π ν hLim
  have hMomentν : (∫⁻ x, ENNReal.ofReal (V x) ∂(ν : Measure H)) ≤ ENNReal.ofReal M := by
    refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hV
      (fun x ↦ (mul_nonneg ha.le (norm_nonneg _)).trans (hVnorm x))
      (fun G hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hWeak hG)).trans
      (liminf_le_of_frequently_le (Eventually.of_forall fun n ↦ hMseq (φ n)).frequently)
  refine ⟨ν, ?_, hMomentν, ?_, ?_⟩
  · simpa only [K, ulaProbabilityStep_iterate_toMeasure] using
      congrArg (fun law : ProbabilityMeasure H ↦ (law : Measure H)) hFixed
  · simpa only [hseq] using hBound
  · simpa only [hseq] using hLim

/-- Geometric propagation on the moment-bounded class makes the block
invariant law invariant under the original one-step kernel. The same
propagation estimate gives its attraction and uniqueness in that class. -/
theorem convex_ula_exists_invariant_of_moment_drift_and_geometric_gaps
    (U : H → ℝ) (L : ℝ≥0) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 ≤ h)
    (hStep : (L : ℝ) * h ≤ 2) (π : ProbabilityMeasure H) (m : ℕ)
    (x₀ : H) (V : H → ℝ) (hV : Continuous V) (a M : ℝ) (ha : 0 < a) (hM : 0 ≤ M)
    (hVnorm : ∀ x, a * ‖x - x₀‖ ≤ V x)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAM : A * M + B ≤ M)
    (hDrift : ∀ x, (∫⁻ ξ, ENNReal.ofReal (V (malaProposal U h x ξ)) ∂stdGaussian H) ≤
      ENNReal.ofReal (A * V x + B))
    (hInit : (∫⁻ x, ENNReal.ofReal (V x) ∂(π : Measure H)) ≤ ENNReal.ofReal M)
    (D C r : ℝ) (hD : 0 ≤ D) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hGap : ∀ n,
      wasserstein2 ((ulaLawStep U h)^[m * (n + 1)] (π : Measure H))
        ((ulaLawStep U h)^[m * n] (π : Measure H)) ≤ ENNReal.ofReal (D * r ^ n))
    (hMix : ∀ (μ ν : ProbabilityMeasure H),
      (∫⁻ x, ENNReal.ofReal (V x) ∂(μ : Measure H)) ≤ ENNReal.ofReal M →
      (∫⁻ x, ENNReal.ofReal (V x) ∂(ν : Measure H)) ≤ ENNReal.ofReal M →
      ∀ n, wasserstein2 ((ulaLawStep U h)^[m * n] (μ : Measure H))
        ((ulaLawStep U h)^[m * n] (ν : Measure H)) ≤ ENNReal.ofReal (C * r ^ n)) :
    ∃ πh : ProbabilityMeasure H,
      ulaLawStep U h (πh : Measure H) = (πh : Measure H) ∧
      (∫⁻ x, ENNReal.ofReal (V x) ∂(πh : Measure H)) ≤ ENNReal.ofReal M ∧
      (∀ n, wasserstein2 ((ulaLawStep U h)^[m * n] (π : Measure H)) (πh : Measure H) ≤
        ENNReal.ofReal (D / (1 - r) * r ^ n)) ∧
      Tendsto (fun n ↦ wasserstein2 ((ulaLawStep U h)^[m * n] (π : Measure H))
        (πh : Measure H)) atTop (𝓝 0) ∧
      (∀ (μ : ProbabilityMeasure H),
        (∫⁻ x, ENNReal.ofReal (V x) ∂(μ : Measure H)) ≤ ENNReal.ofReal M →
        ∀ n, wasserstein2 ((ulaLawStep U h)^[m * n] (μ : Measure H)) (πh : Measure H) ≤
          ENNReal.ofReal (C * r ^ n)) ∧
      (∀ (μ : ProbabilityMeasure H),
        (∫⁻ x, ENNReal.ofReal (V x) ∂(μ : Measure H)) ≤ ENNReal.ofReal M →
        (ulaLawStep U h)^[m] (μ : Measure H) = (μ : Measure H) → μ = πh) := by
  have hV₀ : 0 ≤ V := fun x ↦ (mul_nonneg ha.le (norm_nonneg _)).trans (hVnorm x)
  have hMoment (μ : ProbabilityMeasure H)
      (hμ : (∫⁻ x, ENNReal.ofReal (V x) ∂(μ : Measure H)) ≤ ENNReal.ofReal M) (n : ℕ) :=
    ulaLawStep_iterate_radial_moment_le U L hLip h V hV hV₀ A B M hA hB hM hAM hDrift μ hμ n
  obtain ⟨ν, hFixed, hν, hbound, hlim⟩ :=
    convex_ula_exists_block_invariant_of_moments_and_gaps U L hconv hU hLip hh hStep π m
      x₀ V hV a M ha hM hVnorm (fun n ↦ hMoment π hInit (m * n)) D r hD hr hr₁ hGap
  have hmix (μ : ProbabilityMeasure H)
      (hμ : (∫⁻ x, ENNReal.ofReal (V x) ∂(μ : Measure H)) ≤ ENNReal.ofReal M) (n : ℕ) :
        wasserstein2 ((ulaLawStep U h)^[m * n] (μ : Measure H)) (ν : Measure H) ≤
          ENNReal.ofReal (C * r ^ n) := by
    simpa only [Function.iterate_mul, Function.iterate_fixed hFixed] using hMix μ ν hμ hν n
  have huniq (μ : ProbabilityMeasure H)
      (hμ : (∫⁻ x, ENNReal.ofReal (V x) ∂(μ : Measure H)) ≤ ENNReal.ofReal M)
      (hfix : (ulaLawStep U h)^[m] (μ : Measure H) = (μ : Measure H)) : μ = ν := by
    apply eq_of_wasserstein2_eq_zero
    apply le_antisymm _ bot_le
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr₁).const_mul C
    have hlim' := (ENNReal.continuous_ofReal.tendsto _).comp hpow
    change Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C * r ^ n)) atTop
      (𝓝 (ENNReal.ofReal (C * 0))) at hlim'
    rw [mul_zero, ENNReal.ofReal_zero] at hlim'
    apply ge_of_tendsto' hlim'
    intro n
    simpa only [Function.iterate_mul, Function.iterate_fixed hfix] using hmix μ hμ n
  let μ₁ := ulaProbabilityStep U L hLip h ν
  have hμ₁ : (∫⁻ x, ENNReal.ofReal (V x) ∂(μ₁ : Measure H)) ≤ ENNReal.ofReal M :=
    hMoment ν hν 1
  have hP : Function.Commute (ulaLawStep U h) ((ulaLawStep U h)^[m]) :=
    (Function.Commute.refl _).iterate_right m
  have hfix₁ : (ulaLawStep U h)^[m] (μ₁ : Measure H) = (μ₁ : Measure H) :=
    (hP (ν : Measure H)).symm.trans (congrArg (ulaLawStep U h) hFixed)
  exact ⟨ν, congrArg (fun p : ProbabilityMeasure H ↦ (p : Measure H)) (huniq μ₁ hμ₁ hfix₁),
    hν, hbound, hlim, hmix, huniq⟩

set_option maxHeartbeats 800000 in
omit [CompleteSpace H] in
/-- An arbitrary initial coupling can be propagated with a shared independent
noise sample. A pointwise estimate on the terminal square distance integrates
against its weighted initial cost. -/
theorem wasserstein2_le_weighted_synchronous_endpoint {Ω : Type*} [MeasurableSpace Ω]
    (η : Measure Ω) [SFinite η] {μ ν : Measure H} [IsProbabilityMeasure μ] (γ : Coupling μ ν)
    (Φ : H × Ω → H) (hΦ : Measurable Φ) (w : H → ℝ) (hw : Measurable w) (r : ℝ≥0∞)
    (hsecant : ∀ x y, (∫⁻ ω, ENNReal.ofReal (‖Φ (x, ω) - Φ (y, ω)‖ ^ 2) ∂η) ≤
      r * ENNReal.ofReal (‖x - y‖ ^ 2 * ((w x + w y) / 2))) :
    wasserstein2 ((μ.prod η).map Φ) ((ν.prod η).map Φ) ≤
      (r * (∫⁻ z : H × H, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 * ((w z.1 + w z.2) / 2))
        ∂γ.joint)) ^ (1 / 2 : ℝ) := by
  have := γ.isProbabilityMeasure
  let G : (H × H) × Ω → H × H := fun p ↦ (Φ (p.1.1, p.2), Φ (p.1.2, p.2))
  have hleft : Measurable (Prod.map (Prod.fst : H × H → H) (id : Ω → Ω)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hright : Measurable (Prod.map (Prod.snd : H × H → H) (id : Ω → Ω)) :=
    measurable_fst.snd.prodMk measurable_snd
  have hG : Measurable G := (hΦ.comp hleft).prodMk (hΦ.comp hright)
  let c : Coupling ((μ.prod η).map Φ) ((ν.prod η).map Φ) := {
    joint := (γ.joint.prod η).map G
    fst := by
      rw [Measure.map_map measurable_fst hG]
      change (γ.joint.prod η).map (Φ ∘ Prod.map Prod.fst id) = _
      rw [← Measure.map_map hΦ hleft, ← Measure.map_prod_map _ _ measurable_fst measurable_id,
        γ.fst, Measure.map_id]
    snd := by
      rw [Measure.map_map measurable_snd hG]
      change (γ.joint.prod η).map (Φ ∘ Prod.map Prod.snd id) = _
      rw [← Measure.map_map hΦ hright, ← Measure.map_prod_map _ _ measurable_snd measurable_id,
        γ.snd, Measure.map_id] }
  apply (wasserstein2_le_couplingCost c).trans
  rw [couplingCost_eq_squared_lintegral]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  have hfn : Measurable (fun z : H × H ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2)) := by fun_prop
  change (∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂((γ.joint.prod η).map G)) ≤ _
  rw [lintegral_map hfn hG]
  have hprod : Measurable
      (fun p : (H × H) × Ω ↦ ENNReal.ofReal (‖Φ (p.1.1, p.2) - Φ (p.1.2, p.2)‖ ^ 2)) :=
    hfn.comp hG
  rw [lintegral_prod _ hprod.aemeasurable]
  have hwcost : Measurable (fun z : H × H ↦
      ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 * ((w z.1 + w z.2) / 2))) := by fun_prop
  exact (lintegral_mono fun z : H × H ↦ hsecant z.1 z.2).trans_eq (lintegral_const_mul r hwcost)

omit [CompleteSpace H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] in
/-- The stationary weighted square distance is controlled by the squared
radial weights of its endpoints. -/
theorem harris_weighted_secant_cost_le (a β : ℝ) (ha : 0 < a) (hβ : 0 ≤ β)
    (x₀ x y : H) :
    ‖x - y‖ ^ 2 * (((1 + β * harrisLyapunov a (x - x₀)) +
      (1 + β * harrisLyapunov a (y - x₀))) / 2) ≤
      (4 * (1 + β) / a ^ 2) *
        (harrisLyapunov a (x - x₀) ^ 2 + harrisLyapunov a (y - x₀) ^ 2) := by
  let V (z : H) := harrisLyapunov a (z - x₀)
  have hV (z : H) : 1 ≤ V z := by
    dsimp [V, harrisLyapunov]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg ha.le (by unfold harrisRadius; positivity))
  have hnorm (z : H) : a ^ 2 * ‖z - x₀‖ ^ 2 ≤ 2 * V z := by
    dsimp [V, harrisLyapunov]
    calc
      _ = (a * ‖z - x₀‖) ^ 2 := by ring
      _ ≤ 2 * Real.exp (a * ‖z - x₀‖) := by
        have hz : 0 ≤ a * ‖z - x₀‖ := mul_nonneg ha.le (norm_nonneg _)
        linarith [Real.quadratic_le_exp_of_nonneg hz]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (norm_le_harrisRadius (z - x₀)) ha.le)) (by norm_num)
  have hdist : ‖x - y‖ ≤ ‖x - x₀‖ + ‖y - x₀‖ := by
    have heq : x - y = (x - x₀) - (y - x₀) := by abel
    rw [heq]
    exact norm_sub_le _ _
  have hdist₂ : ‖x - y‖ ^ 2 ≤ 2 * (‖x - x₀‖ ^ 2 + ‖y - x₀‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg (x - y)) hdist 2
    nlinarith [sq_nonneg (‖x - x₀‖ - ‖y - x₀‖)]
  have hdistV : ‖x - y‖ ^ 2 ≤ 4 / a ^ 2 * (V x + V y) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha)]
    have hscaled := mul_le_mul_of_nonneg_right hdist₂ (sq_nonneg a)
    nlinarith [hnorm x, hnorm y]
  have hweight : ((1 + β * V x) + (1 + β * V y)) / 2 ≤ (1 + β) * (V x + V y) / 2 := by
    linarith [hV x, hV y]
  change ‖x - y‖ ^ 2 * (((1 + β * V x) + (1 + β * V y)) / 2) ≤
    4 * (1 + β) / a ^ 2 * (V x ^ 2 + V y ^ 2)
  have hx : 0 ≤ V x := zero_le_one.trans (hV x)
  have hy : 0 ≤ V y := zero_le_one.trans (hV y)
  calc
    _ ≤ (4 / a ^ 2 * (V x + V y)) * ((1 + β) * (V x + V y) / 2) :=
      mul_le_mul hdistV hweight (by positivity) (by positivity)
    _ = (2 * (1 + β) / a ^ 2) * (V x + V y) ^ 2 := by ring
    _ ≤ _ := by
      have hsq : (V x + V y) ^ 2 ≤ 2 * (V x ^ 2 + V y ^ 2) := by
        nlinarith [sq_nonneg (V x - V y)]
      convert mul_le_mul_of_nonneg_left hsq
        (show 0 ≤ 2 * (1 + β) / a ^ 2 by positivity) using 1; ring

omit [CompleteSpace H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
/-- The weighted starting cost of every coupling is bounded by the sum of
the two marginal radial moments. -/
theorem lintegral_harris_weighted_secant_cost_le {μ ν : Measure H} (γ : Coupling μ ν)
    (a β : ℝ) (ha : 0 < a) (hβ : 0 ≤ β) (x₀ : H) :
    (∫⁻ z : H × H, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 *
      (((1 + β * harrisLyapunov a (z.1 - x₀)) +
        (1 + β * harrisLyapunov a (z.2 - x₀))) / 2)) ∂γ.joint) ≤
      ENNReal.ofReal (4 * (1 + β) / a ^ 2) *
        ((∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2) ∂μ) +
         (∫⁻ y, ENNReal.ofReal (harrisLyapunov a (y - x₀) ^ 2) ∂ν)) := by
  let V (x : H) := ENNReal.ofReal (harrisLyapunov a (x - x₀) ^ 2)
  have hV : Measurable V := by
    dsimp [V, harrisLyapunov, harrisRadius]
    fun_prop
  have hc : 0 ≤ 4 * (1 + β) / a ^ 2 := by positivity
  calc
    _ ≤ ∫⁻ z : H × H, ENNReal.ofReal (4 * (1 + β) / a ^ 2) * (V z.1 + V z.2) ∂γ.joint :=
      lintegral_mono fun z ↦ by
        have hb := ENNReal.ofReal_le_ofReal (harris_weighted_secant_cost_le a β ha hβ x₀ z.1 z.2)
        simpa only [V, ENNReal.ofReal_mul hc, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] using hb
    _ = _ := by
      have hfst : Measurable (fun z : H × H ↦ V z.1) := hV.comp measurable_fst
      have hsnd : Measurable (fun z : H × H ↦ V z.2) := hV.comp measurable_snd
      have hsum : Measurable (fun z : H × H ↦ V z.1 + V z.2) := hfst.add hsnd
      rw [lintegral_const_mul _ hsum, lintegral_add_right (f := fun z ↦ V z.1) hsnd,
        ← lintegral_map hV measurable_fst, ← lintegral_map hV measurable_snd, γ.fst, γ.snd]

/-- ULA is Feller in the topology of weak convergence of probability measures. -/
theorem continuous_ulaProbabilityStep (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (h : ℝ) :
    Continuous (ulaProbabilityStep U L hLip h) := by
  let η : ProbabilityMeasure H := ⟨stdGaussian H, inferInstance⟩
  let Φ : H × H → H := fun z ↦ malaProposal U h z.1 z.2
  have hg := hLip.continuous
  have hΦ : Continuous Φ := by dsimp [Φ, malaProposal]; fun_prop
  have hprod : Continuous (fun μ : ProbabilityMeasure H ↦ μ.prod η) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_const)
  have hcont := (ProbabilityMeasure.continuous_map hΦ).comp hprod
  have heq : (fun μ : ProbabilityMeasure H ↦ (μ.prod η).map Φ) =
      ulaProbabilityStep U L hLip h := by
    funext μ
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    rfl
  rw [← heq]
  exact hcont

/-- The uniform average of the first \(n+1\) probability measures. -/
private def probabilityCesaroAverage (μs : ℕ → ProbabilityMeasure H) (n : ℕ) :
    ProbabilityMeasure H := by
  refine ⟨((↑(n + 1) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n + 1), (μs i : Measure H)), ⟨?_⟩⟩
  rw [Measure.smul_apply, Measure.finsetSum_apply]
  simp only [smul_eq_mul, measure_univ, Finset.sum_const, Finset.card_range, nsmul_one]
  exact ENNReal.inv_mul_cancel (by positivity) (by simp)

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FiniteDimensional ℝ H] [BorelSpace H] in
private theorem probabilityCesaroAverage_lintegral (μs : ℕ → ProbabilityMeasure H)
    (f : H → ℝ≥0∞) (n : ℕ) :
    (∫⁻ x, f x ∂(probabilityCesaroAverage μs n : Measure H)) =
      (↑(n + 1) : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range (n + 1), ∫⁻ x, f x ∂(μs i : Measure H) := by
  change (∫⁻ x, f x ∂(((↑(n + 1) : ℝ≥0∞)⁻¹) •
      ∑ i ∈ Finset.range (n + 1), (μs i : Measure H))) = _
  rw [lintegral_smul_measure, lintegral_finsetSum_measure]
  rfl

omit [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H] in
private theorem probabilityCesaroAverage_integral (μs : ℕ → ProbabilityMeasure H)
    (f : BoundedContinuousFunction H ℝ) (n : ℕ) :
    (∫ x, f x ∂(probabilityCesaroAverage μs n : Measure H)) =
      ((n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (n + 1), ∫ x, f x ∂(μs i : Measure H) := by
  change (∫ x, f x ∂(((↑(n + 1) : ℝ≥0∞)⁻¹) •
      ∑ i ∈ Finset.range (n + 1), (μs i : Measure H))) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun i _ ↦ f.integrable (μs i))]
  norm_cast
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

private theorem ulaProbabilityStep_probabilityCesaroAverage (U : H → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (h : ℝ) (μs : ℕ → ProbabilityMeasure H) (n : ℕ) :
    ulaProbabilityStep U L hLip h (probabilityCesaroAverage μs n) =
      probabilityCesaroAverage (fun i ↦ ulaProbabilityStep U L hLip h (μs i)) n := by
  apply ProbabilityMeasure.toMeasure_injective
  let Φ : H × H → H := fun p ↦ malaProposal U h p.1 p.2
  have hΦ : Measurable Φ := malaProposal_measurable U h L hLip
  change ((((↑(n + 1) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n + 1), (μs i : Measure H)) :
    Measure H).prod (stdGaussian H)).map Φ =
    (↑(n + 1) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n + 1), ((μs i : Measure H).prod (stdGaussian H)).map Φ
  rw [Measure.prod_smul_left, Measure.map_smul _ hΦ.aemeasurable]
  congr 1
  generalize n + 1 = N
  induction N with
  | zero => simp
  | succ k hk =>
    have hfin : IsFiniteMeasure (∑ i ∈ Finset.range k, (μs i : Measure H)) := by infer_instance
    rw [Finset.sum_range_succ, Measure.add_prod, Measure.map_add _ _ hΦ, hk, Finset.sum_range_succ]

/-- The two boundary terms in the ULA average vanish against every bounded
continuous test function. -/
private theorem ulaProbabilityStep_cesaro_integral_difference_tendsto
    (U : H → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U)) (h : ℝ)
    (μ : ProbabilityMeasure H) (f : BoundedContinuousFunction H ℝ) :
    let S := ulaProbabilityStep U L hLip h
    let ζ n := probabilityCesaroAverage (fun i ↦ S^[i] μ) n
    Tendsto (fun n ↦
      (∫ x, f x ∂(S (ζ n) : Measure H)) - ∫ x, f x ∂(ζ n : Measure H)) atTop (𝓝 0) := by
  intro S ζ
  let g (i : ℕ) : ℝ := ∫ x, f x ∂(S^[i] μ : Measure H)
  have hident (n : ℕ) :
      (∫ x, f x ∂(S (ζ n) : Measure H)) - (∫ x, f x ∂(ζ n : Measure H)) =
        ((n : ℝ) + 1)⁻¹ * (g (n + 1) - g 0) := by
    have hshift : S (ζ n) = probabilityCesaroAverage (fun i ↦ S (S^[i] μ)) n :=
      ulaProbabilityStep_probabilityCesaroAverage U L hLip h (fun i ↦ S^[i] μ) n
    rw [hshift]
    dsimp only [ζ]
    rw [probabilityCesaroAverage_integral,
      probabilityCesaroAverage_integral, ← mul_sub, ← Finset.sum_sub_distrib]
    have hg (i : ℕ) : (∫ x, f x ∂(S (S^[i] μ) : Measure H)) = g (i + 1) := by
      change (∫ x, f x ∂(S (S^[i] μ) : Measure H)) =
        ∫ x, f x ∂(S^[i + 1] μ : Measure H)
      rw [Function.iterate_succ_apply']
    simp_rw [hg]
    rw [show (∑ i ∈ Finset.range (n + 1), (g (i + 1) - g i)) = g (n + 1) - g 0
      from Finset.sum_range_sub g (n + 1)]
  simp_rw [hident]
  have hcoeff : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have ht :=
      (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    change Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) at ht
    exact ht
  have hgnorm (i : ℕ) : ‖g i‖ ≤ ‖f‖ := by
    simpa only [g, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := (S^[i] μ : Measure H))
        (Eventually.of_forall f.norm_coe_le_norm))
  apply hcoeff.zero_mul_isBoundedUnder_le
  refine ⟨2 * ‖f‖, ?_⟩
  change ∀ᶠ n : ℕ in atTop, ‖g (n + 1) - g 0‖ ≤ 2 * ‖f‖
  exact Eventually.of_forall fun n ↦ (norm_sub_le _ _).trans
    (by linarith [hgnorm (n + 1), hgnorm 0])

/-- A Gaussian ULA radial drift with a finite initial moment constructs an
actual one-step invariant law by averaging the iterates and taking a weak limit. -/
theorem ula_exists_invariant_of_radial_drift
    (U : H → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U)) (h : ℝ)
    (μ : ProbabilityMeasure H) (x₀ : H) (V : H → ℝ) (hV : Continuous V)
    (a M : ℝ) (ha : 0 < a) (hM : 0 ≤ M) (hVnorm : ∀ x, a * ‖x - x₀‖ ≤ V x)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAM : A * M + B ≤ M)
    (hDrift : ∀ x, (∫⁻ ξ, ENNReal.ofReal (V (malaProposal U h x ξ)) ∂stdGaussian H) ≤
      ENNReal.ofReal (A * V x + B))
    (hInit : (∫⁻ x, ENNReal.ofReal (V x) ∂(μ : Measure H)) ≤ ENNReal.ofReal M) :
    ∃ ν : ProbabilityMeasure H,
      ulaLawStep U h (ν : Measure H) = (ν : Measure H) ∧
      (∫⁻ x, ENNReal.ofReal (V x) ∂(ν : Measure H)) ≤ ENNReal.ofReal M := by
  let S := ulaProbabilityStep U L hLip h
  let μs (i : ℕ) := S^[i] μ
  let ζ (n : ℕ) := probabilityCesaroAverage μs n
  have hV₀ : 0 ≤ V := fun x ↦ (mul_nonneg ha.le (norm_nonneg _)).trans (hVnorm x)
  have hMom (i : ℕ) : (∫⁻ x, ENNReal.ofReal (V x) ∂(μs i : Measure H)) ≤ ENNReal.ofReal M := by
    simp only [μs, S, ulaProbabilityStep_iterate_toMeasure]
    exact ulaLawStep_iterate_radial_moment_le U L hLip h V hV hV₀ A B M hA hB hM hAM
      hDrift μ hInit i
  have hAvg (n : ℕ) : (∫⁻ x, ENNReal.ofReal (V x) ∂(ζ n : Measure H)) ≤ ENNReal.ofReal M := by
    change (∫⁻ x, ENNReal.ofReal (V x) ∂(probabilityCesaroAverage μs n : Measure H)) ≤ _
    rw [probabilityCesaroAverage_lintegral]
    calc
      _ ≤ (↑(n + 1) : ℝ≥0∞)⁻¹ * ∑ _i ∈ Finset.range (n + 1), ENNReal.ofReal M :=
        mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ hMom i) _
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
        rw [ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]
  have hTight := isTightMeasureSet_of_uniform_radial_moment ζ x₀ V hV a M ha hM hVnorm hAvg
  obtain ⟨ν, φ, hφ, hlim⟩ := exists_weak_subsequence ζ hTight
  have hν : (∫⁻ x, ENNReal.ofReal (V x) ∂(ν : Measure H)) ≤ ENNReal.ofReal M := by
    refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hV hV₀
      (fun G hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG)).trans
      (liminf_le_of_frequently_le (Eventually.of_forall fun n ↦ hAvg (φ n)).frequently)
  have hinvariant : S ν = ν := by
    have h₁ := ((continuous_ulaProbabilityStep U L hLip h).tendsto ν).comp hlim
    apply tendsto_nhds_unique h₁
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have h₂ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f
    have hb := (ulaProbabilityStep_cesaro_integral_difference_tendsto U L hLip h μ f).comp
      hφ.tendsto_atTop
    change Tendsto (fun n ↦
      (∫ x, f x ∂(S (ζ (φ n)) : Measure H)) - ∫ x, f x ∂(ζ (φ n) : Measure H)) atTop (𝓝 0) at hb
    change Tendsto (fun n ↦ ∫ x, f x ∂(ζ (φ n) : Measure H)) atTop
      (𝓝 (∫ x, f x ∂(ν : Measure H))) at h₂
    have hsum := hb.add h₂
    simp only [sub_add_cancel, zero_add] at hsum
    exact hsum
  exact ⟨ν, congrArg (fun p : ProbabilityMeasure H ↦ (p : Measure H)) hinvariant, hν⟩

/-- A normalizable convex potential with Lipschitz gradient has an actual
invariant Gaussian ULA law for small positive steps. The law has an
exponential radial moment. -/
theorem convex_gibbs_ula_exists_invariant (U : H → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) :
    ∃ x₀ : H, ∃ a hmax : ℝ, 0 < a ∧ 0 < hmax ∧
      ∀ h : ℝ, 0 < h → h ≤ hmax → ∃ ν : ProbabilityMeasure H,
        ulaLawStep U h (ν : Measure H) = (ν : Measure H) ∧
        (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - x₀)) ∂(ν : Measure H)) < ⊤ := by
  let L' : ℝ≥0 := L + 1
  have hLp : LipschitzWith L' (gradient U) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (hLip.dist_le_mul x y).trans (by dsimp [L']; gcongr; simp)
  obtain ⟨x₀, a, k, B, hmax, ha, hk, hB, hmaxp, hDrift⟩ :=
    convex_gibbs_ula_has_harris_drift U L' (by dsimp [L']; positivity) hconv hU hLp hZ
  refine ⟨x₀, a, hmax, ha, hmaxp, fun h hh hle ↦ ?_⟩
  let V (x : H) := harrisLyapunov a (x - x₀)
  have hV : Continuous V := by dsimp [V, harrisLyapunov, harrisRadius]; fun_prop
  have hVnorm (x : H) : a * ‖x - x₀‖ ≤ V x := by
    unfold V harrisLyapunov
    calc
      _ ≤ a * harrisRadius (x - x₀) :=
        mul_le_mul_of_nonneg_left (norm_le_harrisRadius _) ha.le
      _ ≤ _ := by linarith [Real.add_one_le_exp (a * harrisRadius (x - x₀))]
  let A := Real.exp (-k * h)
  let C := h * B
  have hA : 0 ≤ A := Real.exp_nonneg _
  have hA₁ : A < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hk hh])
  have hC : 0 ≤ C := mul_nonneg hh.le hB
  let M := V x₀ + C / (1 - A)
  have hV₀ : 0 ≤ V x₀ := Real.exp_nonneg _
  have hM : 0 ≤ M := add_nonneg hV₀ (div_nonneg hC (sub_nonneg.mpr hA₁.le))
  have hAM : A * M + C ≤ M := by
    have heq : (1 - A) * (C / (1 - A)) = C := by
      field_simp [ne_of_gt (sub_pos.mpr hA₁)]
    dsimp [M]
    nlinarith [mul_nonneg (sub_nonneg.mpr hA₁.le) hV₀]
  let μ : ProbabilityMeasure H := ⟨Measure.dirac x₀, inferInstance⟩
  have hInit : (∫⁻ x, ENNReal.ofReal (V x) ∂(μ : Measure H)) ≤ ENNReal.ofReal M := by
    change (∫⁻ x, ENNReal.ofReal (V x) ∂Measure.dirac x₀) ≤ _
    rw [lintegral_dirac]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (div_nonneg hC (sub_nonneg.mpr hA₁.le)))
  obtain ⟨ν, hν, hνmoment⟩ := ula_exists_invariant_of_radial_drift U L' hLp h μ
    x₀ V hV a M ha hM hVnorm A C hA hC hAM (by
      intro x
      exact hDrift h hh hle x) hInit
  exact ⟨ν, hν, hνmoment.trans_lt ENNReal.ofReal_lt_top⟩

/-- Every invariant probability has the Lyapunov moment bounded by the
affine drift equilibrium. Truncation makes the stationarity test valid
before the moment is known to be finite. -/
theorem ula_invariant_radial_moment_le
    (U : H → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U)) (h : ℝ)
    (V : H → ℝ) (hV : Continuous V) (hV₀ : 0 ≤ V)
    (A B : ℝ) (hA : 0 ≤ A) (hA₁ : A < 1) (hB : 0 ≤ B)
    (hDrift : ∀ x, (∫⁻ ξ, ENNReal.ofReal (V (malaProposal U h x ξ)) ∂stdGaussian H) ≤
      ENNReal.ofReal (A * V x + B))
    (μ : Measure H) [IsProbabilityMeasure μ] (hInv : ulaLawStep U h μ = μ) :
    (∫⁻ x, ENNReal.ofReal (V x) ∂μ) ≤ ENNReal.ofReal (B / (1 - A)) := by
  let G (n : ℕ) : H → ℝ := {x | V x ≤ n}.indicator V
  let F (n : ℕ) (x : H) := ENNReal.ofReal (G n x)
  have hSet (n : ℕ) : MeasurableSet {x : H | V x ≤ n} :=
    measurableSet_le hV.measurable measurable_const
  have hG (n : ℕ) : Measurable (G n) := hV.measurable.indicator (hSet n)
  have hG₀ (n : ℕ) (x : H) : 0 ≤ G n x := by
    by_cases hx : V x ≤ n
    · simpa [G, hx] using hV₀ x
    · simp [G, hx]
  have hF (n : ℕ) : Measurable (F n) := (hG n).ennreal_ofReal
  have hFmono : Monotone F := by
    intro n m hnm x
    by_cases hn : V x ≤ n
    · have hm : V x ≤ m := hn.trans (by exact_mod_cast hnm)
      simp [F, G, hn, hm]
    · simp [F, G, hn]
  have hSup (x : H) : (⨆ n, F n x) = ENNReal.ofReal (V x) := by
    apply le_antisymm
    · apply iSup_le
      intro n
      by_cases hn : V x ≤ n <;> simp [F, G, hn]
    · obtain ⟨n, hn⟩ := exists_nat_ge (V x)
      simpa only [F, G, Set.indicator_of_mem (show x ∈ {x : H | V x ≤ n} from hn)]
        using (le_iSup (fun n ↦ F n x) n)
  have hpos : 0 < 1 - A := sub_pos.mpr hA₁
  have hTruncated (n : ℕ) : (∫⁻ x, F n x ∂μ) ≤ ENNReal.ofReal (B / (1 - A)) := by
    let J (x : H) := ENNReal.ofReal (min (V x) n)
    let T (x : H) := ENNReal.ofReal (min (A * V x + B) n)
    have hJ : Measurable J := (hV.measurable.min measurable_const).ennreal_ofReal
    have hT : Measurable T := ((measurable_const.mul hV.measurable).add measurable_const |>.min
      measurable_const).ennreal_ofReal
    have hJT : (∫⁻ x, J x ∂μ) ≤ ∫⁻ x, T x ∂μ := by
      have hp := malaProposal_measurable U h L hLip
      calc
        _ = ∫⁻ x, J x ∂ulaLawStep U h μ := by rw [hInv]
        _ = ∫⁻ x, ∫⁻ ξ, J (malaProposal U h x ξ) ∂stdGaussian H ∂μ := by
          rw [ulaLawStep, lintegral_map hJ hp,
            lintegral_prod (fun p ↦ J (malaProposal U h p.1 p.2)) (hJ.comp hp).aemeasurable]
        _ ≤ _ := by
          apply lintegral_mono
          intro x
          dsimp only [T]
          rw [ENNReal.ofReal_min]
          apply le_min
          · exact (lintegral_mono fun ξ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hDrift x)
          · exact (lintegral_mono fun ξ ↦ ENNReal.ofReal_le_ofReal
              (min_le_right (V (malaProposal U h x ξ)) (n : ℝ))).trans_eq (by simp)
    have hPoint (x : H) : ENNReal.ofReal (1 - A) * F n x + T x ≤ J x + ENNReal.ofReal B := by
      dsimp only [F, T, J]
      rw [← ENNReal.ofReal_mul hpos.le,
        ← ENNReal.ofReal_add (mul_nonneg hpos.le (hG₀ n x))
          (le_min (add_nonneg (mul_nonneg hA (hV₀ x)) hB) (by positivity)),
        ← ENNReal.ofReal_add (le_min (hV₀ x) (by positivity)) hB]
      apply ENNReal.ofReal_le_ofReal
      by_cases hx : V x ≤ (n : ℝ)
      · have hgx : G n x = V x := by simp [G, hx]
        rw [hgx, min_eq_left hx]
        linarith [min_le_left (A * V x + B) (n : ℝ)]
      · have hn : (n : ℝ) ≤ V x := le_of_lt (lt_of_not_ge hx)
        have hgx : G n x = 0 := by simp [G, hx]
        rw [hgx, min_eq_right hn, mul_zero, zero_add]
        linarith [min_le_right (A * V x + B) (n : ℝ)]
    have hJfinite : (∫⁻ x, J x ∂μ) ≠ ⊤ := by
      have hb : (∫⁻ x, J x ∂μ) ≤ ENNReal.ofReal (n : ℝ) :=
        (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
          (min_le_right (V x) (n : ℝ))).trans_eq (by simp)
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
    have hM : ENNReal.ofReal (1 - A) * (∫⁻ x, F n x ∂μ) ≤ ENNReal.ofReal B := by
      apply ENNReal.le_of_add_le_add_right hJfinite
      calc
        _ ≤ ENNReal.ofReal (1 - A) * (∫⁻ x, F n x ∂μ) + (∫⁻ x, T x ∂μ) :=
          add_le_add le_rfl hJT
        _ = ∫⁻ x, ENNReal.ofReal (1 - A) * F n x + T x ∂μ := by
          rw [lintegral_add_right (f := fun x ↦ ENNReal.ofReal (1 - A) * F n x) hT,
            lintegral_const_mul _ (hF n)]
        _ ≤ ∫⁻ x, J x + ENNReal.ofReal B ∂μ := lintegral_mono hPoint
        _ = _ := by
          rw [lintegral_add_right (f := J) (g := fun _ ↦ ENNReal.ofReal B) measurable_const,
            lintegral_const, measure_univ, mul_one, add_comm]
    rw [ENNReal.ofReal_div_of_pos hpos]
    apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hpos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2
    simpa only [mul_comm] using hM
  rw [show (fun x ↦ ENNReal.ofReal (V x)) = (fun x ↦ ⨆ n, F n x) from
    funext fun x ↦ (hSup x).symm, lintegral_iSup hF hFmono]
  exact iSup_le hTruncated

end ULA.Convex
