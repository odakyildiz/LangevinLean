import UnadjustedLangevin.Convex.RootCount
import UnadjustedLangevin.Convex.RootIteration
import UnadjustedLangevin.Convex.RootOscillation
import UnadjustedLangevin.Convex.RootTransport

set_option linter.style.header false

/-! # Mixing on the time scale of the squared radius

A contraction of differences of weighted expectations controls the distance
to stationarity. The sharper synchronous argument is needed for the bias
since this transfer to Wasserstein distance takes a square root.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace ULA.Convex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

def rootMixRate (a H : ℝ) := -Real.log (Real.sqrt (3 / 4)) / (6 / a ^ 2 + H)

def rootMixStart (a : ℝ) (c x : E) :=
  Real.sqrt (13 * (2 + (harrisLyapunov a (x - c) + 8) / 32)) / a / Real.sqrt (3 / 4)

theorem rootMixRate_pos {a H : ℝ} (ha : 0 < a) (hH : 0 < H) :
    0 < rootMixRate a H := by
  have h : Real.sqrt (3 / 4) < 1 := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 : ℝ) / 4 < 1)
  exact div_pos (neg_pos.mpr (Real.log_neg (by positivity) h)) (by positivity)

omit [NeZero d] in
private theorem root_first_moment (ν : Measure E) [IsProbabilityMeasure ν] (a : ℝ) (c : E)
    (hν : (∫⁻ z, ENNReal.ofReal (harrisLyapunov a (z - c) ^ 2) ∂ν) ≤
      ENNReal.ofReal (Real.exp 4)) :
    Integrable (fun z ↦ harrisLyapunov a (z - c)) ν ∧
      (∫ z, harrisLyapunov a (z - c) ∂ν) ≤ 8 := by
  let V (z : E) := harrisLyapunov a (z - c)
  have hm : Continuous V := by unfold V harrisLyapunov harrisRadius; fun_prop
  have hi : Integrable (fun z ↦ V z ^ 2) ν :=
    ⟨(hm.pow 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z ↦ sq_nonneg (V z))).2
        (hν.trans_lt ENNReal.ofReal_lt_top)⟩
  have hi' : Integrable V ν :=
    ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi).integrable (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z ↦ sq_nonneg (V z))]
    at hν
  have hM : Real.exp 4 ≤ 56 := by
    rw [show (4 : ℝ) = 1 + 1 + (1 + 1) by norm_num, Real.exp_add, Real.exp_add]
    calc
      _ ≤ (2.72 * 2.72) * (2.72 * 2.72 : ℝ) := by
        have he : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
        gcongr
      _ ≤ _ := by norm_num
  have hsq := ((ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp hν).trans hM
  have hb : (∫ z, V z ∂ν) ≤ ∫ z, (4 + V z ^ 2 / 16) ∂ν :=
    integral_mono hi' ((integrable_const _).add (hi.div_const _))
      (fun z ↦ by dsimp; nlinarith only [sq_nonneg (V z - 8)])
  rw [integral_add (integrable_const _) (hi.div_const _), integral_const, probReal_univ,
    one_smul, integral_div] at hb
  exact ⟨hi', by change (∫ z, V z ∂ν) ≤ 8; linarith only [hsq, hb]⟩

private theorem root_mix_clock {a H h : ℝ} (ha : 0 < a) (hH : 0 < H)
    {m : ℕ} (hm : 0 < m) (hh : 0 < h) (hmh : (m : ℝ) * h ≤ 6 / a ^ 2 + H) (n : ℕ) :
    Real.sqrt (3 / 4) ^ (n / m) ≤
      1 / Real.sqrt (3 / 4) * Real.exp (-(rootMixRate a H * (n : ℝ) * h)) := by
  let j := n / m
  have hN : (n : ℝ) * h ≤ (6 / a ^ 2 + H) * ((j : ℝ) + 1) := by
    have hlt : (n : ℝ) ≤ (m : ℝ) * ((j : ℝ) + 1) := by
      exact_mod_cast (Nat.lt_mul_div_succ n hm).le
    calc
      _ ≤ ((m : ℝ) * ((j : ℝ) + 1)) * h := by gcongr
      _ = ((m : ℝ) * h) * ((j : ℝ) + 1) := by ring
      _ ≤ _ := by gcongr
  have hscale : rootMixRate a H * (6 / a ^ 2 + H) = -Real.log (Real.sqrt (3 / 4)) :=
    div_mul_cancel₀ _ (by positivity)
  have hbound := mul_le_mul_of_nonneg_left hN (rootMixRate_pos ha hH).le
  rw [← mul_assoc (rootMixRate a H) (6 / a ^ 2 + H), hscale] at hbound
  have hs : 0 < Real.sqrt (3 / 4) := by positivity
  rw [show 1 / Real.sqrt (3 / 4) = Real.exp (-Real.log (Real.sqrt (3 / 4))) by
    rw [Real.exp_neg, Real.exp_log hs, one_div], ← Real.exp_add,
    ← Real.rpow_natCast, Real.rpow_def_of_pos hs]
  apply Real.exp_le_exp.mpr
  linarith only [hbound]

omit [NeZero d] in
theorem ula_root_mixing (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (c : E) {a H h : ℝ} (ha : 0 < a)
    (hh : 0 < h) (hle : h ≤ H) (hstep : h * (L : ℝ) ≤ 1)
    (ν : ProbabilityMeasure E) (hInv : ulaLawStep U h (ν : Measure E) = (ν : Measure E))
    (hν : (∫⁻ z, ENNReal.ofReal (harrisLyapunov a (z - c) ^ 2) ∂(ν : Measure E)) ≤
      ENNReal.ofReal (Real.exp 4))
    (hD : ∀ n : ℕ, (10 / 3) / a ^ 2 ≤ (n : ℝ) * h → ∀ x,
      let μ := (ulaLawStep U h)^[n] (Measure.dirac x)
      Integrable (fun z ↦ harrisLyapunov a (z - c)) μ ∧
        (∫ z, harrisLyapunov a (z - c) ∂μ) ≤ harrisLyapunov a (x - c) / 48 + 15 / 2)
    (x : E) (n : ℕ) :
    wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (ν : Measure E) ≤
      ENNReal.ofReal (rootMixStart a c x * Real.exp (-(rootMixRate a H * (n : ℝ) * h))) := by
  let m := ⌈(6 / a ^ 2) / h⌉₊
  let j := n / m
  let μ (i : ℕ) := (ulaLawStep U h)^[i] (Measure.dirac x)
  let Z := 2 + (harrisLyapunov a (x - c) + 8) / 32
  have hZ : 0 < Z := by unfold Z harrisLyapunov; positivity
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have ht : 6 / a ^ 2 ≤ (m : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have ht' : (m : ℝ) * h ≤ 6 / a ^ 2 + H := by
    have hg := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (show 0 ≤ (6 / a ^ 2) / h by positivity)).le hh.le
    rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hg
    exact hg.trans (add_le_add le_rfl hle)
  obtain ⟨hi, h8⟩ := root_first_moment _ _ _ hν
  have htime₀ : (10 / 3) / a ^ 2 ≤ (m : ℝ) * h :=
    (div_le_div_of_nonneg_right (by norm_num : (10 : ℝ) / 3 ≤ 6) (sq_nonneg a)).trans ht
  have hosc := ula_root_oscillation U L hconv hU hLip c a ha hh hstep m ht (hD m htime₀)
  obtain ⟨hμ, htests⟩ := ula_root_iteration U L hLip c a h m ν hInv hi h8 (hD m htime₀) hosc j x
  have hprob (i : ℕ) : IsProbabilityMeasure (μ i) :=
    ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac x) _
  have hw := ula_root_transport (μ (m * j)) (ν : Measure E) c a
    ((3 / 4) ^ j * Z) ha (by positivity) hμ hi htests
  have hanti : Antitone (fun i ↦ wasserstein2 (μ i) (ν : Measure E)) := by
    apply antitone_nat_of_succ_le
    intro i
    change wasserstein2 ((ulaLawStep U h)^[i+1] _) _ ≤ _
    rw [Function.iterate_succ_apply']
    simpa only [hInv] using convex_ulaLawStep_wasserstein2_le U L hconv hU hLip hh.le
      (by linarith only [hstep]) (μ i) (ν : Measure E)
  refine (hanti (show m * j ≤ n from Nat.mul_div_le n m)).trans
    (hw.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [show 13 * ((3 / 4 : ℝ) ^ j * Z) = (3 / 4 : ℝ) ^ j * (13 * Z) by ring,
    Real.sqrt_mul (by positivity),
    show Real.sqrt ((3 / 4 : ℝ) ^ j) = Real.sqrt (3 / 4) ^ j from by
      rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt (3 / 4) ^ j by positivity), ← pow_mul,
        mul_comm j, pow_mul, Real.sq_sqrt (by norm_num)]]
  have htime := root_mix_clock ha (hh.trans_le hle) hm hh ht' n
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right htime (Real.sqrt_nonneg _)) ha.le).trans_eq ?_
  change _ = Real.sqrt (13 * Z) / a / Real.sqrt (3 / 4) * _
  ring

/-- Transient and bias estimates with no dependence of the bias on initialization. -/
theorem convex_ula_tail_control (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (hm : IsMinOn U univ c) (η b : ℝ) (hη : 0 < η) (hb : 0 ≤ b)
    (ht : ∀ z, η * ‖z - c‖ - b ≤ U z - U c) (x : E) :
    let p := rootData d L η b
    RootControl U x (rootMixStart p.a c x) p.bias (rootMixRate p.a p.H) p.H := by
  intro p
  have hs := ula_root_setup U L hL hconv hU hLip hZ c hm η b hη hb ht
  rw [finrank_euclideanSpace_fin] at hs
  obtain ⟨_, _, _, hHL, _, hS⟩ := hs
  obtain ⟨ha, hH, _, _, _, hB, _, hdata⟩ :=
    convex_ula_root_data U L hL hconv hU hLip hZ c hm η b hη hb ht
  change 0 < p.a at ha
  change 0 < p.H at hH
  have hA : 0 < rootMixStart p.a c x := by unfold rootMixStart harrisLyapunov; positivity
  refine ⟨hA, hB, rootMixRate_pos ha hH, hH, ?_⟩
  intro h hh hle n
  obtain ⟨ν, hInv, _, hf, _, hbias, _⟩ := hdata h hh hle
  obtain ⟨hD, _, hν, _⟩ := hS h hh hle
  have hstep := (mul_le_mul_of_nonneg_right hle L.coe_nonneg).trans hHL
  have hmix := ula_root_mixing U L hconv hU hLip c ha hh hle hstep ν hInv (hν ν hInv) hD x n
  have hstat := (ENNReal.ofReal_toReal hf).symm.le.trans (ENNReal.ofReal_le_ofReal hbias)
  have := ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac x) n
  have := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  refine (WassersteinMixing.wasserstein2_triangle _ (ν : Measure E) _).trans
    ((add_le_add hmix hstat).trans_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hB.le hh.le)]

/-- Every positive level gives an explicit upper bound under A1 alone. -/
theorem convex_ula_sublevel_control (U : E → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (hm : IsMinOn U univ c) (b : ℝ) (hb : 0 < b) (x : E) :
    let p := sublevelData U L c b
    RootControl U x (rootMixStart p.a c x) p.bias (rootMixRate p.a p.H) p.H := by
  obtain ⟨hr, ht⟩ := convex_ula_root_radius U hconv hU hZ c hm b hb
  exact convex_ula_tail_control U L hL hconv hU hLip hZ c hm _ b (div_pos hb hr) hb.le ht x

end ULA.Convex
