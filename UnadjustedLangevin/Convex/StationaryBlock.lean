import UnadjustedLangevin.Convex.DiffusionPrediction
import UnadjustedLangevin.Convex.GridQuadrature

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The actual convex Gibbs stationary block comparison -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal

namespace ULA.Convex

local instance stationaryBlockLpFourExponent : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

section CanonicalGrid

variable {ι : Type*} [Fintype ι]
variable (U : EuclideanSpace ℝ ι → ℝ) (L : ℝ≥0) [IsProbabilityMeasure (gibbsMeasure U)]
  [IsProbabilityMeasure (convexBrownianProbability U)]
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => convexBrownianProbability U
local notation "π" => gibbsMeasure U

set_option maxHeartbeats 800000 in
/-- For every finite uniform grid in the stationary solution, the actual
forward past and future realize the reversible observable grid in `L⁴`. -/
theorem convex_reversible_gradient_grid (hLip : LipschitzWith L (gradient U))
    (initial : Lp E 2 P) (Y : ℝ → Lp E 2 P) (hY : Continuous Y)
    (X : ℝ → Lp E 4 P) {T : ℝ}
    (hEq : ∀ t ∈ Icc 0 T, Y t - initial =
      -(∫ s in 0..t, lpDrift P (gradient U) hLip (Y s)) + convexBrownianNoise U t)
    (hMatch : ∀ t ∈ Icc 0 T, (X t : ConvexBrownianSpace ι → E) =ᵐ[P] Y t)
    (hInitial : initial =ᵐ[P] fun ω ↦ ω.1.2) (hLaw : ∀ t ∈ Icc 0 T, (P).map (Y t) = π)
    (hMom : MemLp (fun x : E ↦ x) 2 π) (hZero : Y 0 = initial)
    (N : ℕ) (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) (hTime : (N : ℝ) * δ ≤ T)
    (hSym : (((P).map (fun ω ↦ (initial ω, Y δ ω))).map Prod.swap =
      (P).map (fun ω ↦ (initial ω, Y δ ω)))) :
    Nonempty (ReversibleObservableGrid P
      (fun i : ℕ ↦ lpFourDrift P (gradient U) hLip (X ((i : ℝ) * δ))) N) := by
  let t (i : ℕ) := (i : ℝ) * δ
  have hNonneg (i : ℕ) : 0 ≤ t i := by dsimp [t]; positivity
  have hNext (i : ℕ) : t (i + 1) = t i + δ := by simp [t, Nat.cast_add, add_mul]
  have hMono : Monotone t := fun i j hij ↦
    mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hδ.le
  have hWindow (i : ℕ) (hi : i ≤ N) : t i ∈ Icc 0 T := ⟨hNonneg i, (hMono hi).trans hTime⟩
  let τ (i : ℕ) : ℝ≥0 := ⟨t i, hNonneg i⟩
  have hδT : δ ≤ T := by simpa [t] using (hWindow 1 hN).2
  obtain ⟨p, hPredict⟩ := convexGradient_prediction U L hLip initial Y hY hEq hInitial hLaw
    hMom hZero δ hδ.le hδT hSym
  let S (i : ℕ) (ω : ConvexBrownianSpace ι) := Y (t i) ω
  let f (i : ℕ) := lpFourDrift P (gradient U) hLip (X (t i))
  let mF (j : ℕ) := lpLangevinPast P initial (convexBrownianNoise U) (t j)
  let mR (j : ℕ) := convexStateFuture U Y (τ (N - j))
  refine reversibleObservableGrid_of_state_predictions P S (gradient U) p hLip.continuous.measurable
    (Lp.stronglyMeasurable p).measurable f N hN π (fun i _ ↦ (Lp.aestronglyMeasurable _).aemeasurable)
    (fun i hi ↦ hLaw _ (hWindow i hi)) (fun i hi ↦ (lpFourDrift_coe P (gradient U) hLip (X (t i))).trans
      ((hMatch _ (hWindow i hi)).fun_comp (gradient U)))
    mF mR (fun j ↦ lpLangevinPast_le P initial (convexBrownianNoise U) (t j))
    (fun j ↦ convexStateFuture_le U Y (τ (N - j))) ?_ ?_ ?_ ?_
  · intro j hj i hi
    exact convexDiffusion_adapted U L hLip initial Y hY hEq (hNonneg i) (hMono hi) (hWindow j hj.le).2
  · intro j _ i hi
    have ht : t (N - j) ≤ t (N - i) := hMono (by omega)
    have hForward : (τ (N - j) : ℝ) + (t (N - i) - t (N - j)) = t (N - i) := by
      change t (N - j) + (t (N - i) - t (N - j)) = t (N - i)
      ring
    have hTimeAt : (τ (N - j) : ℝ) + (t (N - i) - t (N - j)) ≤ T := by
      rw [hForward]
      exact (hWindow (N - i) (by omega)).2
    have he := convexDiffusion_future_measurable U L hLip initial Y hY hEq (τ (N - j))
      (t (N - i) - t (N - j)) (sub_nonneg.mpr ht) hTimeAt
    rwa [hForward] at he
  · intro j hj
    have ht : (τ j : ℝ) + δ ≤ T := by
      change t j + δ ≤ T
      rw [← hNext]
      exact (hWindow (j + 1) hj).2
    have he := (hPredict (τ j) ht).1
    change P[(fun ω ↦ gradient U (Y (t j + δ) ω)) | mF j] =ᵐ[P]
      (fun ω ↦ p (Y (t j) ω)) at he
    rwa [← hNext] at he
  · intro j hj
    let i := N - 1 - j
    have hIndex : i + 1 = N - j := by dsimp [i]; omega
    have ht' : t i + δ = t (N - j) := by rw [← hNext, hIndex]
    have ht : (τ i : ℝ) + δ ≤ T := by
      change t i + δ ≤ T
      rw [ht']
      exact (hWindow (N - j) (by omega)).2
    have he := (hPredict (τ i) ht).2
    have hCut : (⟨(τ i : ℝ) + δ, add_nonneg (τ i).coe_nonneg hδ.le⟩ : ℝ≥0) = τ (N - j) :=
      NNReal.eq ht'
    rw [hCut] at he
    change P[(fun ω ↦ gradient U (Y (t i) ω)) | mR j] =ᵐ[P]
      (fun ω ↦ p (Y (t i + δ) ω)) at he
    rwa [ht'] at he

end CanonicalGrid

section CanonicalDefect

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The synchronous stationary diffusion and its independent Gaussian innovations,
including the forward/backward grid data used to estimate quadrature.
The path retains the initial coordinate so one can change its law. -/
structure ConvexGibbsBlockGrid (U : E → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L (gradient U)) (h : ℝ) (k : ℕ)
    [IsProbabilityMeasure (gibbsMeasure U)] [IsProbabilityMeasure (convexBrownianProbability U)] where
  path : ℝ → Lp E 4 (convexBrownianProbability U)
  continuous_path : Continuous path
  noise : ℕ → Lp E 4 (convexBrownianProbability U)
  start : path 0 =ᵐ[convexBrownianProbability U] fun ω ↦ ω.1.2
  solution : ℝ → Lp E 2 (convexBrownianProbability U)
  continuous_solution : Continuous solution
  solution_eq : ∀ t ∈ Icc 0 ((k : ℝ) * h), solution t - solution 0 =
    -(∫ s in 0..t, lpDrift (convexBrownianProbability U) (gradient U) hLip (solution s)) +
      convexBrownianNoise U t
  path_eq : ∀ t ∈ Icc 0 ((k : ℝ) * h),
    (path t : ConvexBrownianSpace ι → E) =ᵐ[convexBrownianProbability U] solution t
  equation : ∀ j < k, path (((j + 1 : ℕ) : ℝ) * h) = path ((j : ℝ) * h) -
    (∫ s in 0..h, lpFourDrift (convexBrownianProbability U) (gradient U) hLip
      (path ((j : ℝ) * h + s))) + Real.sqrt (2 * h) • noise j
  independent : IndepFun (path 0) (fun ω j ↦ noise j ω) (convexBrownianProbability U)
  iid : iIndepFun (fun j ω ↦ noise j ω) (convexBrownianProbability U)
  gaussian : ∀ j, (convexBrownianProbability U).map (noise j) = stdGaussian E
  initial_law : (convexBrownianProbability U).map (path 0) = gibbsMeasure U
  final_law : (convexBrownianProbability U).map (path ((k : ℝ) * h)) = gibbsMeasure U
  reversible : ∀ j ≤ k, ∀ n : ℕ, 0 < n → Nonempty (ReversibleObservableGrid
    (convexBrownianProbability U) (fun i : ℕ ↦ lpFourDrift (convexBrownianProbability U)
      (gradient U) hLip (path ((i : ℝ) * (h / (n : ℝ))))) (j * n))
  increments : ∀ n : ℕ, 0 < n → ∀ i < k * n,
    ‖lpFourDrift (convexBrownianProbability U) (gradient U) hLip
      (path (((i + 1 : ℕ) : ℝ) * (h / (n : ℝ)))) -
      lpFourDrift (convexBrownianProbability U) (gradient U) hLip
      (path ((i : ℝ) * (h / (n : ℝ))))‖ ≤
    stationaryBrownianDriftConstant U L (gibbsMeasure U) * Real.sqrt (h / (n : ℝ))

set_option maxHeartbeats 1000000 in
/-- The Brownian construction supplies the stationary path grid under A1. -/
theorem exists_convex_gibbs_block_grid
    (U : E → ℝ) (L : ℝ≥0) (hU : Differentiable ℝ U) (hConvex : ConvexOn ℝ univ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    [IsProbabilityMeasure (gibbsMeasure U)] [IsProbabilityMeasure (convexBrownianProbability U)]
    (k : ℕ) {h : ℝ} (hh : 0 < h) (hOne : h ≤ 1) :
    Nonempty (ConvexGibbsBlockGrid U L hLip h k) := by
  let T : ℝ := (k : ℝ) * h
  have hT : 0 ≤ T := by dsimp [T]; positivity
  let P := convexBrownianProbability U
  let π := gibbsMeasure U
  obtain ⟨initial, B, hB, Y, hY, hEq, hLaw, hSym, hScalar, hNoiseInd, hBdef, hInitial, hZero⟩ :=
    convex_exists_stationary_langevin U L hU hConvex hLip hZ hT
  subst B
  have hMom := convex_gibbs_memLp_id U hU.continuous hConvex hZ 2 (by norm_num)
  have hSix := convex_gibbs_memLp_id U hU.continuous hConvex hZ 6 (by norm_num)
  obtain ⟨X, hX, hMatch⟩ := exists_continuous_lpFour_of_stationary_lpTwo P Y hY hT π hLaw hSix
  obtain ⟨W, hInd, hIID, hNoise, _, hEquation⟩ := brownian_lpFour_grid_of_lpTwo P U hLip initial
    convexBrownianCoordinate hB Y hY X hX hT hh hEq hMatch (hScalar h hh) (hNoiseInd h hh)
  have hEquation' (j : ℕ) (hj : j < k) := hEquation j
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt hj)) hh.le)
  have hRate := stationary_brownian_lpFour_drift_grid_increment_le P U hLip initial
    convexBrownianCoordinate hB Y hY X hX hT π hEq hMatch hLaw hScalar hNoiseInd
  have hInitialLaw : (P).map (X 0) = π :=
    (Measure.map_congr (hMatch 0 ⟨le_rfl, hT⟩)).trans (hLaw 0 ⟨le_rfl, hT⟩)
  have hEndLaw : (P).map (X T) = π :=
    (Measure.map_congr (hMatch T ⟨hT, le_rfl⟩)).trans (hLaw T ⟨hT, le_rfl⟩)
  refine ⟨⟨X, hX, W, (hMatch 0 ⟨le_rfl, hT⟩).trans (hZero ▸ hInitial), Y,
    hY, (fun t ht ↦ by rw [hZero]; exact hEq t ht), hMatch, hEquation', hInd, hIID,
    hNoise, hInitialLaw, hEndLaw, ?_, ?_⟩⟩
  · intro j hj n hn
    let δ := h / (n : ℝ)
    have hδ : 0 < δ := div_pos hh (by exact_mod_cast hn)
    by_cases hj0 : j = 0
    · subst j
      exact ⟨⟨fun _ ↦ 0, fun _ ↦ ⊥, fun _ ↦ ⊥, fun _ ↦ bot_le, fun _ ↦ bot_le,
        fun _ hj ↦ False.elim (by omega), fun _ hj ↦ False.elim (by omega),
        fun _ hj ↦ False.elim (by omega), fun _ hj ↦ False.elim (by omega),
        fun _ hj ↦ False.elim (by omega), fun _ hj ↦ False.elim (by omega)⟩⟩
    have hn' : (n : ℝ) * δ = h := mul_div_cancel₀ h (by exact_mod_cast hn.ne')
    have hMesh : (j * n : ℕ) * δ ≤ T := by
      rw [Nat.cast_mul, mul_assoc, hn']
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh.le
    have hδT : δ ≤ T := by
      have hJN : (1 : ℝ) ≤ ((j * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero hj0) hn
      exact (by simpa using mul_le_mul_of_nonneg_right hJN hδ.le : δ ≤ (j * n : ℕ) * δ).trans hMesh
    exact convex_reversible_gradient_grid U L hLip initial Y hY X hEq hMatch hInitial hLaw hMom
      hZero (j * n) (Nat.mul_pos (Nat.pos_of_ne_zero hj0) hn) hδ hMesh (hSym δ ⟨hδ.le, hδT⟩)
  · intro n hn i hi
    let δ := h / (n : ℝ)
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hδ : 0 < δ := div_pos hh (by exact_mod_cast hn)
    have hδ₁ : δ ≤ 1 := (div_le_self hh.le hnR).trans hOne
    have hMesh : (((i + 1 : ℕ) : ℝ) * δ) ≤ T := by
      have hi' : ((i + 1 : ℕ) : ℝ) ≤ ((k * n : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
      refine (mul_le_mul_of_nonneg_right hi' hδ.le).trans_eq ?_
      rw [Nat.cast_mul, mul_assoc, mul_div_cancel₀ h (by exact_mod_cast hn.ne')]
    exact hRate δ hδ hδ₁ i hMesh

set_option maxHeartbeats 1000000 in
/-- Under convexity and normalizability, the actual Brownian construction
produces a first-order weighted coupling of a stationary Gaussian ULA block.
The two radial moments control the weight only. -/
theorem convex_ula_gibbs_weighted_block_defect
    (U : E → ℝ) (L : ℝ≥0) (hU : Differentiable ℝ U) (hConvex : ConvexOn ℝ univ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (k : ℕ) {h : ℝ} (hh : 0 < h) (hOne : h ≤ 1) (hStep : (L : ℝ) * h ≤ 2) (hTime : (k : ℝ) * h ≤ 2)
    (center : E) (a β M : ℝ) (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (hTargetMoment : (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - center) ^ 2) ∂gibbsMeasure U) ≤ ENNReal.ofReal M)
    (hEulerMoment : (∫⁻ x, ENNReal.ofReal (harrisLyapunov a (x - center) ^ 2)
      ∂((ulaLawStep U h)^[k] (gibbsMeasure U))) ≤ ENNReal.ofReal M) :
    ∃ γ : Coupling ((ulaLawStep U h)^[k] (gibbsMeasure U)) (gibbsMeasure U),
      (∫⁻ p : E × E, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 *
        (((1 + β * harrisLyapunov a (p.1 - center)) + (1 + β * harrisLyapunov a (p.2 - center))) / 2))
          ∂γ.joint) ≤ ENNReal.ofReal ((((1 + 2 * (L : ℝ)) *
        (4 * stationaryBrownianDriftConstant U L (gibbsMeasure U) * Real.sqrt 2)) * h) ^ 2 *
          (1 + β * Real.sqrt M)) := by
  let := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  let := convexBrownianProbability_isProbability U hU.continuous hZ
  obtain ⟨grid⟩ := exists_convex_gibbs_block_grid U L hU hConvex hLip hZ k hh hOne
  exact convex_ula_weighted_harris_block_defect_of_reversible_grids
    (convexBrownianProbability U) U L hConvex hU hLip grid.path grid.continuous_path
    grid.noise k hh (stationaryBrownianDriftConstant_nonneg U L (gibbsMeasure U))
    hStep hTime grid.equation grid.independent grid.iid grid.gaussian (gibbsMeasure U)
    grid.initial_law grid.final_law grid.reversible grid.increments center a β M hβ hM
    hTargetMoment hEulerMoment

end CanonicalDefect

end ULA.Convex
