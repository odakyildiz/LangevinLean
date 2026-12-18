import UnadjustedLangevin.Convex.RootData

set_option linter.style.header false

/-! # Mixing from a point with a second-moment bound

A constant weight in the synchronous coupling estimate removes the need
for an exponential moment in the starting prefactor.
-/

noncomputable section

open MeasureTheory Set ULA.Convex
open scoped NNReal ENNReal

namespace ULA.StrictConvex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The product coupling starts at a squared cost proportional to d.
The factor two in the integrand is the block estimate's constant weight. -/
private lemma point_cost {S K : ℝ} (ν : ProbabilityMeasure E) (c : E) (hS : 0 < S)
    (hν : (∫ z, ‖z - c‖ ^ 2 ∂(ν : Measure E)) ≤ S * d)
    (hmem : MemLp (fun z ↦ z - c) 2 (ν : Measure E))
    (hK : 0 ≤ K) (x : E) (hx : ‖x - c‖ ≤ K * Real.sqrt d) :
    (∫⁻ p : E × E, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 * 2)
      ∂(Measure.dirac x).prod (ν : Measure E)) ≤
      ENNReal.ofReal ((2 * Real.sqrt (K ^ 2 + S) * Real.sqrt d) ^ 2) := by
  rw [Measure.dirac_prod, lintegral_map (by fun_prop) (by fun_prop)]
  let B (z : E) := 4 * (‖x - c‖ ^ 2 + ‖z - c‖ ^ 2)
  have hle (z : E) : ‖x - z‖ ^ 2 * 2 ≤ B z := by
    have htri : ‖x - z‖ ≤ ‖x - c‖ + ‖z - c‖ := by
      simpa only [dist_eq_norm, norm_sub_rev c z] using dist_triangle x c z
    unfold B
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖x - c‖ - ‖z - c‖)]
  have hi : Integrable B (ν : Measure E) :=
    ((integrable_const _).add hmem.norm.integrable_sq).const_mul _
  apply le_trans (lintegral_mono (μ := (ν : Measure E)) fun z ↦
    ENNReal.ofReal_le_ofReal (hle z))
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun z ↦ by unfold B; positivity))]
  apply ENNReal.ofReal_le_ofReal
  unfold B
  rw [integral_const_mul, integral_add (integrable_const _) hmem.norm.integrable_sq,
    integral_const, probReal_univ, one_smul, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  have hx₂ := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (Real.sqrt_nonneg _))).mpr hx
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hx₂
  linarith only [hx₂, hν]

/-- Geometric convergence to the invariant law from a point at distance at most
K√d from the center. Both K and the normalized invariant moment stay outside the
decay rate. The bound includes iterations between full blocks. -/
theorem point_mixing (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h S q K : ℝ}
    (hh : 0 < h) (hle : h ≤ 1) (hstep : h * (L : ℝ) ≤ 1)
    (ν : ProbabilityMeasure E) (hInv : ulaLawStep U h ν = ν) (c : E) (hS : 0 < S)
    (hν : (∫ z, ‖z - c‖ ^ 2 ∂(ν : Measure E)) ≤ S * d)
    (hmem : MemLp (fun z ↦ z - c) 2 (ν : Measure E))
    (hq : 0 < q) (hq₁ : q < 1)
    (hSecant : ∀ (j : ℕ) (x y : E),
      (∫⁻ w, ENNReal.ofReal (‖synchronousPosition U h x w (convexUlaBlockLength h * j) -
          synchronousPosition U h y w (convexUlaBlockLength h * j)‖ ^ 2) ∂synchronousGaussian) ≤
        ENNReal.ofReal (q ^ j * (‖x - y‖ ^ 2 * 2)))
    (hK : 0 ≤ K) (x : E) (hx : ‖x - c‖ ≤ K * Real.sqrt d) (n : ℕ) :
    wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) ν ≤
      ENNReal.ofReal ((2 * Real.sqrt (K ^ 2 + S) * Real.exp (-Real.log (Real.sqrt q))) *
        Real.sqrt d * Real.exp (-(rootDecay q 1 * (n : ℝ) * h))) := by
  let μ := Measure.dirac x
  let A := 2 * Real.sqrt (K ^ 2 + S) * Real.sqrt d
  let m := convexUlaBlockLength h
  let γ : Coupling μ (ν : Measure E) :=
    ⟨μ.prod (ν : Measure E), by simp [Measure.map_fst_prod], by simp [Measure.map_snd_prod]⟩
  have hA : 0 ≤ A := by unfold A; positivity
  have hr : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hr₁ : Real.sqrt q < 1 := by simpa using Real.sqrt_lt_sqrt hq.le hq₁
  have hlog : 0 < -Real.log (Real.sqrt q) := neg_pos.mpr (Real.log_neg hr hr₁)
  have hmix (j : ℕ) : wasserstein2 ((ulaLawStep U h)^[m * j] μ) ν ≤
      ENNReal.ofReal (A * Real.exp (-(-Real.log (Real.sqrt q) * (j : ℝ)))) := by
    rw [neg_mul, neg_neg, Real.exp_mul, Real.exp_log hr, Real.rpow_natCast]
    have htwo : ((2 : ℝ) + 2) / 2 = 2 := by norm_num
    have hw := convex_ula_wasserstein_propagate_weighted U L hLip h j (m * j)
      (fun _ ↦ 2) measurable_const hq.le le_rfl hA
      (by simp only [htwo]; exact hSecant j) μ (ν : Measure E) γ
      (by simp only [htwo]; exact point_cost ν c hS hν hmem hK x hx)
    rw [Function.iterate_fixed hInv] at hw
    exact hw
  have hm := convex_ula_block_length_bounds hh hle
  have hs : (L : ℝ) * h ≤ 2 := by rw [mul_comm]; linarith only [hstep]
  refine (convex_ula_geometric_of_block_mixing U L hconv hU hLip hh hs hA hlog μ
    (ν : Measure E) hInv m n hm.1 hm.2.2 hmix).trans_eq ?_
  unfold A rootDecay
  rw [one_add_one_eq_two, neg_mul, neg_mul, mul_right_comm _ (Real.sqrt d)]

end ULA.StrictConvex
