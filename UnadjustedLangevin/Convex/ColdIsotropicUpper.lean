import UnadjustedLangevin.Convex.ColdUnbounded
import UnadjustedLangevin.GaussianProposalDensity
import Mathlib.Probability.Independence.CharacteristicFunction

set_option linter.style.header false

/-! # Exact finite-time Gaussian law and cold-start upper bound

For a translated spherical Gaussian, the ULA mean and variance relax at
different rates. Coupling the iterate and the target by the same standard
Gaussian vector keeps both rates as well as the invariant inflation factor.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace ULA.Convex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The normalized Gibbs measure of the spherical quadratic is the translate
of a standard Gaussian dilated by the inverse square root of its precision. -/
theorem displaced_flat_gibbs (c : E) {α : ℝ} (ha : 0 < α) :
    gibbsMeasure (displacedFlatPotential α c) =
      (stdGaussian E).map (fun z ↦ c + (Real.sqrt α)⁻¹ • z) := by
  let a := α / 2
  have hp : 0 < a := half_pos ha
  have hZ : gibbsPartition (displacedFlatPotential α c) =
      ENNReal.ofReal (radialGaussianIntegral (H := E) a) := by
    have hi := (integrable_exp_neg_mul_norm_sq (H := E) a hp).comp_sub_right c
    unfold radialGaussianIntegral
    rw [← integral_sub_right_eq_self (μ := volume) (fun z : E ↦ Real.exp (-a * ‖z‖ ^ 2)) c,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    simp only [gibbsPartition, gibbsWeight, displacedFlatPotential, neg_mul, a]
  have hd : radialGaussianDensity a c =
      ENNReal.ofReal (radialGaussianNormalizer (H := E) a) •
        gibbsWeight (displacedFlatPotential α c) := by
    funext z
    simp only [radialGaussianDensity, gibbsWeight, displacedFlatPotential, Pi.smul_apply,
      smul_eq_mul, ENNReal.ofReal_mul (radialGaussianNormalizer_pos a hp).le, neg_mul, a]
  have he := gaussian_proposal_radial_density (1 / (2 * α)) (by positivity) c
  rw [show 2 * (1 / (2 * α)) = α⁻¹ by field_simp,
    show 1 / (4 * (1 / (2 * α))) = a by unfold a; field_simp; ring,
    Real.sqrt_inv, hd, withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    radialGaussianNormalizer, ENNReal.ofReal_inv_of_pos (radialGaussianIntegral_pos a hp)] at he
  rw [gibbsMeasure, hZ, he]

private theorem spherical_noise_sum {a b s : ℝ} (hv : s ^ 2 = a ^ 2 + b ^ 2) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun p ↦ a • p.1 + b • p.2) =
      (stdGaussian E).map (fun z ↦ s • z) := by
  let G := stdGaussian E
  let F (r : ℝ) (z : E) := r • z
  have hm (r : ℝ) : Measurable (F r) := measurable_id.const_smul r
  have hprob (r : ℝ) : IsProbabilityMeasure (G.map (F r)) :=
    (Measure.isProbabilityMeasure_map_iff (hm r).aemeasurable).mpr inferInstance
  have he : (G.prod G).map (fun p ↦ a • p.1 + b • p.2) =
      ((G.map (F a)).prod (G.map (F b))).map (fun p ↦ p.1 + p.2) := by
    rw [Measure.map_prod_map _ _ (hm a) (hm b),
      Measure.map_map (by fun_prop) ((hm a).prodMap (hm b))]
    rfl
  have h1 := hprob a
  have h2 := hprob b
  have h3 := hprob s
  rw [he]
  change _ = G.map (F s)
  apply Measure.ext_of_charFun
  rw [charFun_map_add_prod_eq_mul]
  funext t
  have hnorm (r : ℝ) : (‖r • t‖ : ℂ) ^ 2 = (r : ℂ) ^ 2 * (‖t‖ : ℂ) ^ 2 := by
    exact_mod_cast (show ‖r • t‖ ^ 2 = r ^ 2 * ‖t‖ ^ 2 by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs])
  have hv' : (s : ℂ) ^ 2 = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by exact_mod_cast hv
  simp only [Pi.mul_apply, F, G, charFun_map_smul, charFun_stdGaussian, ← Complex.exp_add,
    hnorm, hv']
  congr 1
  ring

private theorem spherical_step (c u : E) {α h r s : ℝ} (ha : 0 < α) (hh : 0 < h)
    (hv : s ^ 2 = ((1 - α * h) * r) ^ 2 + 2 * h) :
    ulaLawStep (displacedFlatPotential α c) h
      ((stdGaussian E).map (fun z ↦ c + u + r • z)) =
      (stdGaussian E).map (fun z ↦ c + (1 - α * h) • u + s • z) := by
  let G := stdGaussian E
  let U := displacedFlatPotential α c
  let F (z : E) := c + u + r • z
  let B (z : E) := c + (1 - α * h) • u + z
  let S (p : E × E) := ((1 - α * h) * r) • p.1 + Real.sqrt (2 * h) • p.2
  have hF : Measurable F := by unfold F; fun_prop
  have hB : Measurable B := by unfold B; fun_prop
  have hS : Measurable S := by unfold S; fun_prop
  have ht : (G.map F).prod G = (G.prod G).map (Prod.map F id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map G G hF measurable_id
  obtain ⟨_, _, hLip, _, _, hg⟩ := displaced_flat_data_of_le (L := ⟨α, ha.le⟩) ha le_rfl c
  have hsum : (G.prod G).map S = G.map (fun z ↦ s • z) :=
    spherical_noise_sum (b := Real.sqrt (2 * h)) (by rw [Real.sq_sqrt (by positivity), hv])
  have he : (fun p : E × E ↦ malaProposal U h p.1 p.2) ∘ (Prod.map F id) = B ∘ S := by
    funext p
    change malaProposal U h (F p.1) p.2 = B (S p)
    simp only [malaProposal, U, hg, F, B, S]
    module
  change ulaLawStep U h (G.map F) = _
  rw [ulaLawStep, ht, Measure.map_map (malaProposal_measurable U h _ hLip)
    (hF.prodMap measurable_id), he, ← Measure.map_map hB hS, hsum,
    Measure.map_map hB (by fun_prop)]
  rfl

private theorem spherical_variance_sq {α h : ℝ} (ha : 0 < α) (hh : 0 < h)
    (hs : α * h < 2) (n : ℕ) :
    (Real.sqrt (1 - ((1 - α * h) ^ n) ^ 2) * (Real.sqrt (1 - α * h / 2))⁻¹ *
      (Real.sqrt α)⁻¹) ^ 2 =
      (1 - ((1 - α * h) ^ n) ^ 2) / (α * (1 - α * h / 2)) := by
  have hm : ((1 - α * h) ^ n) ^ 2 ≤ 1 := by
    rw [← pow_mul, mul_comm n, pow_mul]
    apply pow_le_one₀ (sq_nonneg _)
    nlinarith only [mul_nonneg (mul_pos ha hh).le (sub_nonneg.mpr hs.le)]
  rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (sub_nonneg.mpr hm),
    Real.sq_sqrt (by linarith), Real.sq_sqrt ha.le]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Exact law of the ordinary ULA iterate from a point. The single Gaussian
vector on the right represents a marginal distribution at the specified time. -/
theorem displaced_flat_law (c x : E) {α h : ℝ} (ha : 0 < α) (hh : 0 < h)
    (hs : α * h < 2) (n : ℕ) :
    (ulaLawStep (displacedFlatPotential α c) h)^[n] (Measure.dirac x) =
      (stdGaussian E).map (fun z ↦ c + (1 - α * h) ^ n • (x - c) +
        (Real.sqrt (1 - ((1 - α * h) ^ n) ^ 2) * (Real.sqrt (1 - α * h / 2))⁻¹ *
          (Real.sqrt α)⁻¹) • z) := by
  induction n with
  | zero =>
    simp [Measure.map_const, add_comm c]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, show (1 - α * h) ^ (n + 1) • (x - c) =
      (1 - α * h) • ((1 - α * h) ^ n • (x - c)) by rw [pow_succ', mul_smul]]
    apply spherical_step _ _ ha hh
    rw [spherical_variance_sq ha hh hs, mul_pow, spherical_variance_sq ha hh hs, pow_succ]
    have hp : 0 < 1 - α * h / 2 := by linarith
    rw [← mul_div_assoc, div_eq_iff (mul_pos ha hp).ne', add_mul,
      div_mul_cancel₀ _ (mul_pos ha hp).ne']
    ring

private theorem spherical_gaussian_rms :
    eLpNorm id 2 (stdGaussian E) = ENNReal.ofReal (Real.sqrt (d : ℝ)) := by
  have hmem : MemLp id 2 (stdGaussian E) := IsGaussian.memLp_id _ _ (by norm_num)
  have hi : Integrable (fun z : E ↦ ‖z‖ ^ 2) (stdGaussian E) := hmem.norm.integrable_sq
  have he := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _)
  simp only [LSI.integral_norm_sq_stdGaussian, finrank_euclideanSpace_fin,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at he
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
    measurable_id.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, id_eq, ← he]
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]

private theorem spherical_coupling (c u : E) (a b : ℝ) :
    wasserstein2 ((stdGaussian E).map (fun z ↦ c + u + a • z))
      ((stdGaussian E).map (fun z ↦ c + b • z)) ≤
      ENNReal.ofReal (‖u‖ + |a - b| * Real.sqrt (d : ℝ)) := by
  apply (wasserstein2_le_random_cost (stdGaussian E) _ _ (by fun_prop) (by fun_prop)).trans
  have he : (fun z : E ↦ c + u + a • z - (c + b • z)) =
      (fun _ : E ↦ u) + (a - b) • (id : E → E) := by
    funext z
    change _ = u + (a - b) • z
    rw [sub_smul]
    abel
  rw [he]
  apply (eLpNorm_add_le (by norm_num)).trans
  rw [eLpNorm_const_smul, spherical_gaussian_rms,
    eLpNorm_const u (by norm_num) (NeZero.ne _), measure_univ, ENNReal.one_rpow, mul_one,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]

private theorem spherical_stddev_bound {q t : ℝ} (hq : q ^ 2 ≤ 1) (ht : 1 ≤ t) :
    |Real.sqrt (1 - q ^ 2) * t - 1| ≤ q ^ 2 + (t - 1) := by
  have hr : 1 - q ^ 2 ≤ Real.sqrt (1 - q ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [hq, sq_nonneg q])
  have hu : Real.sqrt (1 - q ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg q))
  have hl := le_mul_of_one_le_right (Real.sqrt_nonneg (1 - q ^ 2)) ht
  exact abs_le.mpr ⟨by linarith only [hr, hl, ht], by
    linarith only [mul_le_of_le_one_left (zero_le_one.trans ht) hu, sq_nonneg q]⟩

/-- The bias has its exact Gaussian inflation factor. The transient contributions
from the initial mean and variance decay with exponents αh and 2αh respectively. -/
theorem displaced_flat_upper_sharp (c x : E) {α h : ℝ} (ha : 0 < α) (hh : 0 < h)
    (hs : α * h ≤ 1) (n : ℕ) :
    let b := Real.sqrt (d : ℝ) / Real.sqrt α
    wasserstein2 ((ulaLawStep (displacedFlatPotential α c) h)^[n] (Measure.dirac x))
      (gibbsMeasure (displacedFlatPotential α c)) ≤
      ENNReal.ofReal (‖x - c‖ * Real.exp (-(n : ℝ) * (α * h)) +
        b * Real.exp (-2 * (n : ℝ) * (α * h)) +
        b * ((Real.sqrt (1 - α * h / 2))⁻¹ - 1)) := by
  intro b
  rw [displaced_flat_gibbs c ha, displaced_flat_law c x ha hh (by linarith) n]
  apply (spherical_coupling _ _ _ _).trans
  apply ENNReal.ofReal_le_ofReal
  let q := (1 - α * h) ^ n
  let t := (Real.sqrt (1 - α * h / 2))⁻¹
  have hq : 0 ≤ q := pow_nonneg (by linarith) _
  have hq₁ : q ≤ 1 := pow_le_one₀ (by linarith) (sub_le_self _ (by positivity))
  have ht : 1 ≤ t := by
    unfold t
    rw [← one_div]
    exact (one_le_div (Real.sqrt_pos.mpr (by linarith))).mpr
      (Real.sqrt_le_one.mpr (sub_le_self _ (by positivity)))
  have hb : 0 ≤ b := by unfold b; positivity
  have he : q ≤ Real.exp (-(n : ℝ) * (α * h)) := by
    rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hs) (by
      linarith only [Real.add_one_le_exp (-(α * h))]) n
  have he₂ : q ^ 2 ≤ Real.exp (-2 * (n : ℝ) * (α * h)) := by
    rw [show -2 * (n : ℝ) * (α * h) = -(n : ℝ) * (α * h) + -(n : ℝ) * (α * h) by ring,
      Real.exp_add, ← sq]
    exact pow_le_pow_left₀ hq he 2
  have hstd := spherical_stddev_bound (pow_le_one₀ hq hq₁) ht
  change ‖q • (x - c)‖ + |Real.sqrt (1 - q ^ 2) * t * (Real.sqrt α)⁻¹ - (Real.sqrt α)⁻¹|
    * Real.sqrt (d : ℝ) ≤ _
  rw [norm_smul, Real.norm_of_nonneg hq, ← sub_one_mul, abs_mul, abs_of_nonneg
    (by positivity : 0 ≤ (Real.sqrt α)⁻¹)]
  have hcost := mul_le_mul_of_nonneg_left
    (hstd.trans (add_le_add_left he₂ (t - 1))) hb
  unfold b at hcost ⊢
  rw [div_eq_mul_inv] at hcost ⊢
  linarith only [hcost, mul_le_mul_of_nonneg_right he (norm_nonneg (x - c))]

end ULA.Convex
