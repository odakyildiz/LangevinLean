import UnadjustedLangevin.Convex.ColdTheorem
import UnadjustedLangevin.Convex.RelativeBias

set_option linter.style.header false

/-! # Finite-time determination of the invariant bias

The auxiliary orbit of the Gibbs law is used only inside the proof.
A geometric bound on successive defects gives an error of order
h times a contracting factor, uniformly over all permitted steps.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ULA.Convex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Propagate the geometric defect from an arbitrary block index.
The same bound holds for every later step by nonexpansivity. -/
theorem ula_geometric_remainder (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U) (hLip : LipschitzWith L (gradient U))
    {h D r : ℝ} (hh : 0 < h) (hs : (L : ℝ) * h ≤ 2)
    (hD : 0 ≤ D) (hr : 0 ≤ r) (hr' : r < 1)
    (π ν : Measure E) [IsProbabilityMeasure π] [IsProbabilityMeasure ν] (m : ℕ)
    (hInv : ulaLawStep U h ν = ν)
    (hg : ∀ j : ℕ, wasserstein2 ((ulaLawStep U h)^[m * (j + 1)] π)
      ((ulaLawStep U h)^[m * j] π) ≤ ENNReal.ofReal (D * h * r ^ j))
    (hl : Tendsto (fun j : ℕ ↦ wasserstein2 ((ulaLawStep U h)^[m * j] π) ν)
      atTop (𝓝 0)) (k n : ℕ) (hn : m * k ≤ n) :
    wasserstein2 ((ulaLawStep U h)^[n] π) ν ≤ ENNReal.ofReal (D / (1 - r) * h * r ^ k) := by
  let Q := ulaLawStep U h
  let ρ := Q^[m * k] π
  have hρ : IsProbabilityMeasure ρ := ulaLawStep_iterate_isProbability U L hLip h π _
  have he (j : ℕ) : Q^[m * j] ρ = Q^[m * (j + k)] π := by
    rw [Nat.mul_add, Function.iterate_add_apply]
  have hgap (j : ℕ) :
      wasserstein2 (Q^[m * (j + 1)] ρ) (Q^[m * j] ρ) ≤
        ENNReal.ofReal (D * r ^ k * h * r ^ j) := by
    rw [he, he, show j + 1 + k = j + k + 1 by omega]
    refine (hg (j + k)).trans_eq ?_
    rw [pow_add]
    congr 1
    ring
  have hlim : Tendsto (fun j : ℕ ↦ wasserstein2 (Q^[m*j] ρ) ν) atTop (𝓝 0) := by
    simp_rw [he]
    exact hl.comp (tendsto_add_atTop_nat k)
  have htail := convex_ula_first_order_stationary_bias U L hLip hh.le
    (mul_nonneg hD (pow_nonneg hr k)) hr hr' ρ ν m hgap hlim
  have hcomp := convex_ulaLawStep_iterate_wasserstein2_le U L hconv hU hLip hh.le hs
    ρ ν (n - m*k)
  rw [Function.iterate_fixed hInv, WassersteinMixing.wasserstein2_symm ρ ν] at hcomp
  have hidx : Q^[n - m*k] ρ = Q^[n] π := by
    unfold ρ
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hn]
  rw [show (ulaLawStep U h)^[n - m*k] ρ = Q^[n] π from hidx] at hcomp
  refine hcomp.trans (htail.trans_eq ?_)
  congr 1
  ring

/-- For any admissible tail slope and intercept, the Gibbs orbit approaches
the ULA invariant law with an extra factor h in front of the exponential. -/
theorem convex_ula_gibbs_remainder (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (hm : IsMinOn U univ c) (η b : ℝ) (hη : 0 < η) (hb : 0 ≤ b)
    (htail : ∀ x, η * ‖x - c‖ - b ≤ U x - U c) :
    let p := rootData d L η b
    let T := (75 / 22) / p.a ^ 2
    let r := Real.sqrt (rootRetention T (rootLoss L T))
    0 < r ∧ r < 1 ∧ ∀ h : ℝ, 0 < h → h ≤ p.H →
      ∀ ν : ProbabilityMeasure E, ulaLawStep U h ν = ν → ∀ k n : ℕ,
      convexUlaBlockLength h * k ≤ n →
      wasserstein2 ((ulaLawStep U h)^[n] (gibbsMeasure U)) ν ≤
        ENNReal.ofReal (p.bias * h * r ^ k) := by
  intro p T₁ r
  let a := rootA d L η b
  let H := rootMaxStep L η
  let T := (75 / 22) / a ^ 2
  let δ := rootLoss L T
  let q := rootRetention T δ
  let β := 4 * δ / 5
  let V (x : E) := harrisLyapunov a (x - c)
  have hsetup := ula_root_setup U L hL hconv hU hLip hZ c hm η b hη hb htail
  rw [finrank_euclideanSpace_fin] at hsetup
  obtain ⟨ha, hH, hhalf, hHL, hπ, hS⟩ := hsetup
  change 0 < a at ha
  have hT : 0 < T := by unfold T; positivity
  obtain ⟨hd, hd'⟩ := rootLoss_bounds L hT
  obtain ⟨hq, hq'⟩ := rootRetention_bounds hT hd hd'
  have hG := stationaryBrownianDriftConstant_le_gradient_grid_cap U L hconv hU hLip hZ
  rw [Fintype.card_fin] at hG
  have hV : Continuous V := by unfold V harrisLyapunov harrisRadius; fun_prop
  have hv (z : E) : 1 ≤ V z :=
    Real.one_le_exp_iff.mpr (mul_nonneg ha.le (zero_le_one.trans (one_le_harrisRadius _)))
  have hsec (h : ℝ) (hh : 0 < h) (hle : h ≤ H) :=
    ula_root_secant U L hconv hU hLip hh (hle.trans (hhalf.trans (by norm_num)))
      ((mul_le_mul_of_nonneg_right hle L.coe_nonneg).trans hHL) T hT V hV hv
  have hlocal (h : ℝ) (hh : 0 < h) (hle : h ≤ H) (n : ℕ)
      (ht : T ≤ (n : ℝ) * h) (ht' : (n : ℝ) * h ≤ T + 2) :
      (∀ x, let μ := (ulaLawStep U h)^[n] (Measure.dirac x)
        Integrable V μ ∧ (∫ z, V z ∂μ) ≤ V x / 48 + 15 / 2) ∧
      ∀ x y, (V x + V y) / 2 ≤ 24 →
        (∫ w, ‖synchronousPosition U h x w n - synchronousPosition U h y w n‖ ^ 2
          ∂synchronousGaussian) ≤ (1 - δ) * ‖x - y‖ ^ 2 := by
    have ht₀ : (10 / 3) / a ^ 2 ≤ (n : ℝ) * h :=
      (div_le_div_of_nonneg_right (by norm_num : (10:ℝ) / 3 ≤ 75 / 22) (sq_nonneg a)).trans ht
    have hD := (hS h hh hle).1 n ht₀
    have hcap : H ≤ 1 / (4 * (L : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    have hstep : h * (L : ℝ) ≤ 1 / 4 := by
      linarith only [(le_div_iff₀ (by positivity : 0 < 4 * (L : ℝ))).mp (hle.trans hcap)]
    refine ⟨hD, ula_root_local U L hconv hU hLip c a ha hh hstep n ht δ hd ?_ hD⟩
    unfold δ rootLoss
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ht' L.coe_nonneg]
  have hβ : 0 ≤ β := by unfold β δ; positivity
  change 0 < Real.sqrt q ∧ Real.sqrt q < 1 ∧ _
  have hr : 0 < Real.sqrt q := by positivity
  have hr' : Real.sqrt q < 1 := by simpa using Real.sqrt_lt_sqrt hq.le hq'
  refine ⟨hr, hr', ?_⟩
  intro h hh hle ν hInv k n hn
  have hOne : h ≤ 1 := hle.trans (hhalf.trans (by norm_num))
  have hStep : (L : ℝ) * h ≤ 2 := by
    rw [mul_comm]
    exact ((mul_le_mul_of_nonneg_right hle L.coe_nonneg).trans hHL).trans (by norm_num)
  let π := gibbsMeasure U
  have hprob : IsProbabilityMeasure π :=
    isProbabilityMeasure_gibbs_of_finite_partition _ hU.continuous hZ
  let m := convexUlaBlockLength h
  let w (z : E) := 1 + β * V z
  have hw : Measurable w := by unfold w; fun_prop
  let M := Real.exp 4
  let G := convexUlaGradientGridCap d L
  let D := convexUlaBlockError L G β M
  have hM : 0 ≤ M := Real.exp_nonneg _
  have hG₀ := (stationaryBrownianDriftConstant_nonneg U L π).trans hG
  have hD : 0 ≤ D := by unfold D convexUlaBlockError G; positivity
  have hν := (hS h hh hle).2.2.1 ν hInv
  have hsync := hsec h hh hle (hlocal h hh hle)
  have hlim : Tendsto (fun j : ℕ ↦ wasserstein2 ((ulaLawStep U h)^[m * j] π)
      (ν : Measure E)) atTop (𝓝 0) := by
    obtain ⟨γ, hγ⟩ := convex_ula_product_coupling_weighted_cost π (ν : Measure E)
      c a β M M ha hβ hM hM hπ hν
    let C := Real.sqrt (4 * (1 + β) / a ^ 2 * (M + M))
    have hu : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (C * Real.sqrt q ^ j))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto _).comp
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul C)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ ↦ bot_le) ?_
    intro j
    have he := convex_ula_wasserstein_propagate_weighted U L hLip h j (m * j)
      w hw hq.le le_rfl (Real.sqrt_nonneg _) (hsync j) π (ν : Measure E) γ hγ
    rw [Function.iterate_fixed hInv] at he
    exact he
  let D₀ := (1 + 2 * (L : ℝ)) * (4 * stationaryBrownianDriftConstant U L π * Real.sqrt 2)
  have hD₀ : 0 ≤ D₀ := by
    have := stationaryBrownianDriftConstant_nonneg U L π
    unfold D₀
    positivity
  let R := 1 + β * Real.sqrt M
  have hR : 0 ≤ R := by unfold R; positivity
  have hDle : D₀ * Real.sqrt R ≤ D := by
    dsimp only [D₀, D, G, R, convexUlaBlockError]
    gcongr
  have hmTime : (m : ℝ) * h ≤ 2 := (convex_ula_block_length_bounds hh hOne).2.2
  obtain ⟨γ, hγ⟩ := convex_ula_gibbs_weighted_block_defect U L hU hconv hLip hZ m hh
    hOne hStep hmTime c a β M hβ hM hπ ((hS h hh hle).2.1 m)
  have hDefectLe : (D₀ * h) ^ 2 * R ≤ (D * h) ^ 2 := by
    calc
      _ = (D₀ * Real.sqrt R * h) ^ 2 := by
        rw [show (D₀ * Real.sqrt R * h) ^ 2 = (D₀ * h) ^ 2 * (Real.sqrt R) ^ 2 by ring,
          Real.sq_sqrt hR]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hDle hh.le) _
  have := ulaLawStep_iterate_isProbability U L hLip h π m
  refine ula_geometric_remainder U L hconv hU hLip hh hStep hD hr.le hr' π
    (ν : Measure E) m hInv ?_ hlim k n hn
  intro j
  have he := convex_ula_wasserstein_propagate_weighted U L hLip h j (m * j)
    w hw hq.le le_rfl (mul_nonneg hD hh.le) (hsync j) _ π γ
    (hγ.trans (ENNReal.ofReal_le_ofReal hDefectLe))
  rw [Nat.mul_succ, Function.iterate_add_apply]
  exact he

/-- The Gibbs image estimates the invariant bias to arbitrarily small
*relative* error, with a number of blocks fixed before choosing h.
The comparison constants are supplied by A1. -/
theorem A1.ula_relative_bias [NeZero d] {U : E → ℝ} (hu : A1 U) :
    ∃ H : ℝ, 0 < H ∧ ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∀ h : ℝ, 0 < h → h ≤ H →
      ∃ ν : ProbabilityMeasure E, ulaLawStep U h ν = ν ∧
        (∀ ρ : ProbabilityMeasure E, ulaLawStep U h ρ = ρ → ρ = ν) ∧
        ∀ n : ℕ, convexUlaBlockLength h * k ≤ n →
          wasserstein2 ((ulaLawStep U h)^[n] (gibbsMeasure U)) ν ≤
            ENNReal.ofReal δ * wasserstein2 ν (gibbsMeasure U) := by
  obtain ⟨hc, hd, ⟨L, hL, hl⟩, hz⟩ := hu
  obtain ⟨c, hm⟩ := convex_gibbs_exists_minimizer U hd.continuous hc hz
  have hmin : IsMinOn U univ c := fun z _ ↦ hm z
  obtain ⟨hr, ht⟩ := convex_ula_root_radius U hc hd hz c hmin 1 zero_lt_one
  let η := 1 / rootSublevelRadius U c 1
  let p := rootData d L η 1
  let T := (75 / 22) / p.a ^ 2
  let r := Real.sqrt (rootRetention T (rootLoss L T))
  obtain ⟨_, hH, _, _, _, _, hlo, he⟩ :=
    convex_ula_sublevel_data U L hL hc hd hl hz c hmin 1 zero_lt_one
  obtain ⟨hr₀, hr₁, hg⟩ := convex_ula_gibbs_remainder U L hL hc hd hl hz c hmin η 1
    (one_div_pos.mpr hr) zero_le_one ht
  refine ⟨p.H, hH, ?_⟩
  intro δ hδ
  have h₀ : 0 < δ * p.lower := mul_pos hδ hlo
  have hlim : Tendsto (fun j : ℕ ↦ p.bias * r ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁).const_mul p.bias
  obtain ⟨k, hk⟩ := (hlim.eventually_le_const h₀).exists
  refine ⟨k, ?_⟩
  intro h hh hh'
  obtain ⟨ν, hInv, huq, hf, hlow, _⟩ := he h hh hh'
  refine ⟨ν, hInv, huq, ?_⟩
  intro n hn
  refine (hg h hh hh' ν hInv k n hn).trans ?_
  rw [← ENNReal.ofReal_toReal hf, ← ENNReal.ofReal_mul hδ.le]
  apply ENNReal.ofReal_le_ofReal
  change p.bias * r ^ k ≤ δ * p.lower at hk
  calc
    p.bias * h * r ^ k = p.bias * r ^ k * h := by ring
    _ ≤ δ * p.lower * h := mul_le_mul_of_nonneg_right hk hh.le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlow hδ.le

/-- A bound on convergence to the numerical invariant law alone,
without the additive stationary error. -/
theorem A1.ula_invariant_mixing [NeZero d] {U : E → ℝ} (hu : A1 U) (x : E) :
    ∃ A r H : ℝ, 0 < A ∧ 0 < r ∧ 0 < H ∧ ∀ h : ℝ, 0 < h → h ≤ H →
      ∀ ν : ProbabilityMeasure E, ulaLawStep U h ν = ν → ∀ n : ℕ,
        wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) ν ≤
          ENNReal.ofReal (A * Real.exp (-(r * (n : ℝ) * h))) := by
  obtain ⟨hc, hd, ⟨L, hL, hl⟩, hz⟩ := hu
  obtain ⟨c, hm⟩ := convex_gibbs_exists_minimizer U hd.continuous hc hz
  have hmin : IsMinOn U univ c := fun z _ ↦ hm z
  obtain ⟨hr, ht⟩ := convex_ula_root_radius U hc hd hz c hmin 1 zero_lt_one
  let η := 1 / rootSublevelRadius U c 1
  let a := rootA d L η 1
  let H := rootMaxStep L η
  have hsetup := ula_root_setup U L hL hc hd hl hz c hmin η 1
    (one_div_pos.mpr hr) zero_le_one ht
  rw [finrank_euclideanSpace_fin] at hsetup
  obtain ⟨ha, hH, _, hs, _, hdata⟩ := hsetup
  change 0 < a at ha
  have hA : 0 < rootMixStart a c x := by unfold rootMixStart harrisLyapunov; positivity
  refine ⟨_, rootMixRate a H, H, hA, rootMixRate_pos ha hH, hH, ?_⟩
  intro h hh he ν hν n
  obtain ⟨hD, _, hM, _⟩ := hdata h hh he
  exact ula_root_mixing U L hc hd hl c ha hh he
    ((mul_le_mul_of_nonneg_right he L.coe_nonneg).trans hs) ν hν (hM ν hν) hD x n

end ULA.Convex
