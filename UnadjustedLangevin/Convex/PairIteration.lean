import UnadjustedLangevin.Convex.IterationComplexity

set_option linter.style.header false

/-! # Iteration of a synchronous two-point ULA contraction

One step updates both coordinates with the same Gaussian vector. The pair
forms a Markov chain, so a uniform weighted estimate for a block can be
iterated even when the two starting positions are dependent.
-/

noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The distance between two paths with identical innovations is nonincreasing. -/
theorem ula_pair_antitone (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h)
    (hstep : h * (L : ℝ) ≤ 1) (x y : E) (w : ℕ → E) {i n : ℕ} (hle : i ≤ n) :
    ‖synchronousPosition U h x w n - synchronousPosition U h y w n‖ ≤
      ‖synchronousPosition U h x w i - synchronousPosition U h y w i‖ := by
  have hhL : (L : ℝ) * h ≤ 2 := by rw [mul_comm]; linarith
  induction n, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    exact (convex_proposal_nonexpansive U L hconv hU hLip hh.le hhL
      (synchronousPosition U h x w n) (synchronousPosition U h y w n) (w n)).trans ih

/-- Iterate one weighted contraction for a synchronous pair of ULA paths.
The lower bound on the weight then gives an unweighted mean-square estimate. -/
theorem ula_pair_iterate (U : E → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
    (h : ℝ) (m : ℕ) (W : E → E → ℝ) (hW : Measurable (Function.uncurry W))
    (hW1 : ∀ x y, 1 ≤ W x y) (q : ℝ) (hq : 0 ≤ q)
    (hblock : ∀ x y : E, (∫⁻ w, ENNReal.ofReal
      (‖synchronousPosition U h x w m - synchronousPosition U h y w m‖ ^ 2 *
        W (synchronousPosition U h x w m) (synchronousPosition U h y w m))
        ∂synchronousGaussian) ≤ ENNReal.ofReal (q * (‖x - y‖ ^ 2 * W x y)))
    (j : ℕ) (x y : E) :
    (∫⁻ w, ENNReal.ofReal
      (‖synchronousPosition U h x w (m * j) - synchronousPosition U h y w (m * j)‖ ^ 2)
      ∂synchronousGaussian) ≤ ENNReal.ofReal (q ^ j * (‖x - y‖ ^ 2 * W x y)) := by
  let step (z : E × E) (ξ : E) := (malaProposal U h z.1 ξ, malaProposal U h z.2 ξ)
  let P := markovStep step (stdGaussian E)
  let cost (z : E × E) := ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 * W z.1 z.2)
  let T (n : ℕ) (p : (E × E) × (ℕ → E)) := noiseDrivenChain step p.1 p.2 n
  have hF := malaProposal_measurable U h L hLip
  have hstep : Measurable (fun p : (E × E) × E ↦ step p.1 p.2) :=
    (hF.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      (hF.comp (measurable_fst.snd.prodMk measurable_snd))
  have hTm (n : ℕ) : Measurable (T n) := noiseDrivenChain_measurable _ hstep n
  have hcm : Measurable cost :=
    (((measurable_fst.sub measurable_snd).norm.pow_const 2).mul hW).ennreal_ofReal
  have hpair (n : ℕ) (z : E × E) (w : ℕ → E) :
      T n (z, w) = (synchronousPosition U h z.1 w n, synchronousPosition U h z.2 w n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change step (T n (z, w)) (w n) = _
      rw [ih]
      rfl
  have hIter (μ : Measure (E × E)) [IsProbabilityMeasure μ] (n : ℕ) :
      (μ.prod synchronousGaussian).map (T n) = P^[n] μ := by
    change chainLaw step μ synchronousGaussian n = _
    rw [synchronousGaussian, chainLaw_eq_markovLaws _ hstep]
    induction n with
    | zero => rfl
    | succ n ih => rw [markovLaws, Function.iterate_succ_apply', ih]
  have hProb (n : ℕ) : IsProbabilityMeasure (P^[n] (Measure.dirac (x, y))) := by
    rw [← hIter]
    constructor
    rw [Measure.map_apply (hTm n) MeasurableSet.univ, preimage_univ, measure_univ]
  have hStepBound (μ : Measure (E × E)) [IsProbabilityMeasure μ] :
      (∫⁻ z, cost z ∂P^[m] μ) ≤ ENNReal.ofReal q * (∫⁻ z, cost z ∂μ) := by
    rw [← hIter, lintegral_map hcm (hTm m)]
    have hC : Measurable (fun p ↦ cost (T m p)) := hcm.comp (hTm m)
    rw [lintegral_prod (fun p ↦ cost (T m p)) hC.aemeasurable]
    refine (lintegral_mono fun z ↦ ?_).trans_eq (lintegral_const_mul _ hcm)
    simp_rw [hpair]
    simpa only [ENNReal.ofReal_mul hq] using hblock z.1 z.2
  have hbound (i : ℕ) :
      (∫⁻ z, cost z ∂P^[m * i] (Measure.dirac (x, y))) ≤
        ENNReal.ofReal q ^ i * cost (x, y) := by
    induction i with
    | zero => simp [lintegral_dirac]
    | succ i ih =>
      have := hProb (m * i)
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
      refine (hStepBound (P^[m * i] (Measure.dirac (x, y)))).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_right ih _
  have hp := hbound j
  rw [← hIter, lintegral_map hcm (hTm _), Measure.dirac_prod] at hp
  have hin : Measurable (Prod.mk (x, y) : (ℕ → E) → (E × E) × (ℕ → E)) :=
    measurable_const.prodMk measurable_id
  have hcostm : Measurable (fun p ↦ cost (T (m * j) p)) := hcm.comp (hTm _)
  rw [lintegral_map hcostm hin] at hp
  rw [ENNReal.ofReal_mul (pow_nonneg hq j), ENNReal.ofReal_pow hq]
  apply le_trans _ hp
  apply lintegral_mono
  intro w
  dsimp only
  rw [hpair]
  exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (sq_nonneg _) (hW1 _ _))

end ULA.Convex
