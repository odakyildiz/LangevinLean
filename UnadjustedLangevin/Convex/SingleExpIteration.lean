import UnadjustedLangevin.Convex.SingleExpMixing
import UnadjustedLangevin.Convex.SingleExpMoments
import UnadjustedLangevin.Convex.SingleExpCount
import UnadjustedLangevin.Convex.SingleExpTail
import UnadjustedLangevin.Convex.DimensionIteration

set_option linter.style.header false

/-! # Single-exponential dimension bound for ordinary fixed-step ULA

A Gaussian shift smooths the chain over a period of order the squared
truncation radius. Repeated smoothing controls the transient. Starting a
comparison chain at the Gibbs law for the same time controls the stationary
bias by unweighted quadrature. The only chain used for sampling starts at
the prescribed deterministic point and takes the same step throughout. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

local notation:max "E" d:max => EuclideanSpace ℝ (Fin d)

/-- One step for the entire run, with scale P and absolute W₂ tolerance ε. -/
def singleExpStep (P ε : ℝ) : ℝ :=
  (ε / 2) / (P ^ 18 * Real.log (P / (ε / 2)) ^ 3)

/-- Number of gradient evaluations starting at the prescribed point. -/
def singleExpCount (P ε : ℝ) : ℕ :=
  ⌈P ^ 30 * (1 + Real.log (1 / (ε / 2))) ^ 6 / (ε / 2)⌉₊

private theorem single_exp_mix_to_invariant (d : ℕ) (U : E d → ℝ) (L : ℝ≥0)
    (hU : Differentiable ℝ U) (hconv : ConvexOn ℝ univ U)
    (hLip : LipschitzWith L (gradient U)) (c : E d)
    (P w δ h : ℝ) (hP : 10000 ≤ P) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hw : 1 ≤ w) (hw' : w = Real.log (P / δ))
    (hh : 0 < h) (hhL : h * (L : ℝ) ≤ 1 / 2)
    (n : ℕ) (hn : 0 < n) (ht : 16 * (P ^ 2 * w) ^ 2 ≤ (n : ℝ) * h)
    (μ ν : Measure (E d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hinv : ulaLawStep U h ν = ν)
    (hμ : ∀ i : ℕ, (∫⁻ z, ENNReal.ofReal (harrisLyapunov
      (convexUlaRadialExponent P⁻¹) (z - c) ^ 2) ∂((ulaLawStep U h)^[i] μ)) ≤
        ENNReal.ofReal (P ^ 16))
    (hν : (∫⁻ z, ENNReal.ofReal (harrisLyapunov
      (convexUlaRadialExponent P⁻¹) (z - c) ^ 2) ∂ν) ≤ ENNReal.ofReal (P ^ 16)) :
    ∀ k ≥ n * ⌈320 * w⌉₊, wasserstein2 ((ulaLawStep U h)^[k] μ) ν ≤
      ENNReal.ofReal (δ / 2) := by
  let j := ⌈320 * w⌉₊
  let R := P ^ 2 * w
  have hp : 1 ≤ P := by linarith
  have hpw : P ≤ Real.exp w := by
    rw [hw', Real.exp_log (by positivity)]
    exact le_div_self (by positivity) hδ hδ₁
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp) hw
  have hmix := convex_ula_local_mixing d U L hU hconv hLip hh (by linarith) n j hn
    μ ν c hR (Real.exp_pos (-40 * w)).le ht
    (fun i ↦ single_exp_tail _ c P w hP hw hpw (hμ i))
    (fun i ↦ by
      rw [Function.iterate_fixed hinv]
      exact single_exp_tail ν c P w hP hw hpw hν)
  rw [Function.iterate_fixed hinv] at hmix
  have hclose := hmix.trans (ENNReal.ofReal_le_ofReal
    (single_exp_mixing_error P δ w hP hδ hδ₁ hw hw'))
  intro k hk
  have := ulaLawStep_iterate_isProbability U L hLip h μ (n * j)
  have hne := convex_ulaLawStep_iterate_wasserstein2_le U L hconv hU hLip hh.le
    (by linarith) ((ulaLawStep U h)^[n * j] μ) ν (k - n * j)
  rw [Function.iterate_fixed hinv, ← Function.iterate_add_apply, Nat.sub_add_cancel hk] at hne
  exact hne.trans hclose

/-- Quantitative estimate at any P large enough to control displacement,
dimension, smoothness and the reciprocal linear growth rate. -/
theorem convex_ula_single_exp_of_scale (d : ℕ) [NeZero d] (U : E d → ℝ)
    (L : ℝ≥0) (hL : 0 < (L : ℝ)) (hU : Differentiable ℝ U)
    (hconv : ConvexOn ℝ univ U) (hLip : LipschitzWith L (gradient U))
    (hZ : gibbsPartition U ≠ ⊤) (c x : E d) (hm : IsMinOn U univ c)
    (P : ℝ) (hP : 10000 ≤ P) (hLP : (L : ℝ) ≤ P) (he : Real.exp (d : ℝ) ≤ P)
    (hx : ‖x - c‖ ≤ P) (htail : ∀ y, P⁻¹ * ‖y - c‖ - 1 ≤ U y - U c)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let h := singleExpStep P ε
    0 < h ∧ h ≤ min (1 / 2) (1 / (2 * (L : ℝ))) ∧
    ∃ ν : ProbabilityMeasure (E d), ulaLawStep U h (ν : Measure (E d)) = (ν : Measure (E d)) ∧
      wasserstein2 (ν : Measure (E d)) (gibbsMeasure U) ≤ ENNReal.ofReal (ε / 2) ∧
      ∀ k ≥ singleExpCount P ε,
        wasserstein2 ((ulaLawStep U h)^[k] (Measure.dirac x)) (ν : Measure (E d)) ≤
          ENNReal.ofReal (ε / 4) ∧
        wasserstein2 ((ulaLawStep U h)^[k] (Measure.dirac x)) (gibbsMeasure U) ≤
          ENNReal.ofReal ε := by
  intro h
  have := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  let δ := ε / 2
  let w := Real.log (P / δ)
  let R := P ^ 2 * w
  let m := convexUlaBlockLength h
  let B := ⌈16 * R ^ 2⌉₊
  let j := ⌈320 * w⌉₊
  have hd : (d : ℝ) ≤ P := by linarith only [he, Real.add_one_le_exp (d : ℝ)]
  have hp : 0 < P := by linarith only [hP]
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₁ : δ ≤ 1 := by unfold δ; linarith only [hε₁]
  have hw : 1 ≤ w := (Real.le_log_iff_exp_le (by positivity)).mpr
    ((show Real.exp 1 ≤ P by linarith only [Real.exp_one_lt_three, hP]).trans
      (le_div_self hp.le hδ hδ₁))
  obtain ⟨hh, hh₁, hhP, hn, ht, hdef, hcount⟩ := single_exp_count P δ w hP hδ hδ₁ hw rfl
  change 0 < h at hh
  change h ≤ 1 / 2 at hh₁
  change h * P ≤ 1 / 2 at hhP
  have hhL : h * (L : ℝ) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hLP hh.le).trans hhP
  refine ⟨hh, le_min hh₁ ((le_div_iff₀ (by positivity)).mpr (by linarith only [hhL])), ?_⟩
  obtain ⟨ν, hinv, hν⟩ := single_exp_invariant_moment d U L hL hU hconv hLip hZ c hm
    P h hP hd he htail hh hh₁ hhL
  have hmom := single_exp_moments d U L hL hU hconv hLip hZ c x hm P h hP hd he hx
    htail hh hh₁ hhL
  have hmix := single_exp_mix_to_invariant d U L hU hconv hLip c P w δ h hP hδ hδ₁ hw
    rfl hh hhL (m * B) hn ht
  have hπ := hmix (gibbsMeasure U) ν hinv (fun i ↦ (hmom i).2) hν (m * B * j) le_rfl
  have hx' := hmix (Measure.dirac x) ν hinv (fun i ↦ (hmom i).1) hν
  have hdft := (single_exp_gibbs_error d U L hU hconv hLip hZ hP hd hLP hh hh₁ hhL
    (B * j)).trans (ENNReal.ofReal_le_ofReal hdef)
  rw [Nat.mul_assoc, WassersteinMixing.wasserstein2_symm] at hπ
  have := ulaLawStep_iterate_isProbability U L hLip h (gibbsMeasure U) (m * (B * j))
  have hb : wasserstein2 (ν : Measure (E d)) (gibbsMeasure U) ≤ ENNReal.ofReal δ := by
    refine (WassersteinMixing.wasserstein2_triangle _ ((ulaLawStep U h)^[m * (B * j)]
      (gibbsMeasure U)) _).trans ((add_le_add hπ hdft).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  refine ⟨ν, hinv, hb, ?_⟩
  intro k hk
  have ht' := hx' k (hcount.trans hk)
  refine ⟨by rw [show ε / 4 = δ / 2 by unfold δ; ring]; exact ht', ?_⟩
  have := ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac x) k
  refine (WassersteinMixing.wasserstein2_triangle _ (ν : Measure (E d)) _).trans
    ((add_le_add ht' hb).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) hδ.le]
  exact ENNReal.ofReal_le_ofReal (by unfold δ; linarith)

/-- At a common smoothness bound and scale J the stationary and transient
estimates are uniform in the target and in every positive dimension. -/
theorem convex_gibbs_ula_single_exp (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (J : ℝ) (hJ : 1 ≤ J) (d : ℕ) [NeZero d] (U : E d → ℝ) (c x : E d)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (hm : IsMinOn U univ c) (hpart : convexNormalizedPartition U c ≤ J ^ d)
    (hx : ‖x - c‖ ≤ J ^ d) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let P := (convexUlaSingleExpBase L J) ^ d
    let h := singleExpStep P ε
    0 < h ∧ h ≤ min (1 / 2) (1 / (2 * (L : ℝ))) ∧
    ∃ ν : ProbabilityMeasure (E d), ulaLawStep U h (ν : Measure (E d)) = (ν : Measure (E d)) ∧
      wasserstein2 (ν : Measure (E d)) (gibbsMeasure U) ≤ ENNReal.ofReal (ε / 2) ∧
      ∀ k ≥ singleExpCount P ε,
        wasserstein2 ((ulaLawStep U h)^[k] (Measure.dirac x)) (ν : Measure (E d)) ≤
          ENNReal.ofReal (ε / 4) ∧
        wasserstein2 ((ulaLawStep U h)^[k] (Measure.dirac x)) (gibbsMeasure U) ≤
          ENNReal.ofReal ε := by
  obtain ⟨hK, hJK, hLK, htail⟩ := convex_single_exp_radius L hL J hJ
  have hKP := le_self_pow₀ (hJ.trans hJK) (NeZero.ne d)
  have he : Real.exp (d : ℝ) ≤ (convexUlaSingleExpBase L J) ^ d := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith only [hK, Real.exp_one_lt_three]) d
  exact convex_ula_single_exp_of_scale d U L hL hU hconv hLip hZ c x hm _
    (hK.trans hKP) (hLK.trans hKP) he (hx.trans (pow_le_pow_left₀ (by linarith) hJK d))
    (htail d U c hconv hU hLip hZ hm hpart) hε hε₁

/-- Cold-start iteration corollary under convexity, Lipschitz gradient and finite
partition alone. At fixed L and bounded per-dimension scale the gradient count
is exp(O(d)) times ε⁻¹ log⁶(2e/ε). A single fixed step works for every later iterate. -/
theorem convex_gibbs_ula_single_exp_iteration (d : ℕ) [NeZero d] (U : E d → ℝ)
    (x : E d) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) :
    ∃ c : E d, IsMinOn U univ c ∧
      let J := convexUlaPointScale U x c
      let P := (convexUlaSingleExpBase L J) ^ d
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        let h := singleExpStep P ε
        0 < h ∧ h ≤ min (1 / 2) (1 / (2 * (L : ℝ))) ∧
        ∀ n ≥ singleExpCount P ε,
          wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≠ ⊤ ∧
          wasserstein2Real ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤ ε := by
  obtain ⟨c, hmin⟩ := convex_gibbs_exists_minimizer U hU.continuous hconv hZ
  have hm : IsMinOn U univ c := fun y _ ↦ hmin y
  refine ⟨c, hm, ?_⟩
  intro J P ε hε hε₁
  have hJ : 1 ≤ J := Real.one_le_rpow (le_max_left _ _) (by positivity)
  have hpow : J ^ d = max 1 (max (convexNormalizedPartition U c) ‖x - c‖) :=
    Real.rpow_inv_natCast_pow (by positivity) (NeZero.ne d)
  have hpart : convexNormalizedPartition U c ≤ J ^ d := by
    rw [hpow]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hx : ‖x - c‖ ≤ J ^ d := by
    rw [hpow]
    exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hh, hh₁, _, _, _, hacc⟩ := convex_gibbs_ula_single_exp L hL J hJ d U c x
    hconv hU hLip hZ hm hpart hx hε hε₁
  refine ⟨hh, hh₁, ?_⟩
  intro n hn
  have hu := (hacc n hn).2
  exact ⟨(hu.trans_lt ENNReal.ofReal_lt_top).ne,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq (ENNReal.toReal_ofReal hε.le)⟩

end ULA.Convex
