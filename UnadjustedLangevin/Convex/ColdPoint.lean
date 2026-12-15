import UnadjustedLangevin.Convex.ColdCorrelation
import ProximalLangevin.MeanFieldDrift

set_option linter.style.header false

/-! # From correlations to a prescribed point

A test of Gibbs integral one is supported in a small ball around the
prescribed initial point. A density bound controls the test after one
block, and a Gaussian shift bounds its oscillation after two blocks.
The initial law of the algorithm is always a point mass. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private lemma cold_bump_bound (μ : Measure E) [IsProbabilityMeasure μ] (x : E)
    {d : ℕ} {C H r : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H) (hr : 0 < r)
    (hm : μ.real (Metric.closedBall x r) ≤ H * r ^ d)
    {B : ℝ≥0} {f : E → ℝ} (hf : ColdTest B (fun z ↦ f z - 1))
    (h₀ : ∀ z, 0 ≤ f z) (h₁ : ∀ z, f z ≤ C / r ^ d) (hs : ∀ z, r < ‖z - x‖ → f z = 0) :
    ‖∫ z, f z - 1 ∂μ‖ ≤ 1 + H * C := by
  have hi : Integrable f μ := by
    simpa only [Pi.add_def, sub_add_cancel] using (hf.integrable μ).add (integrable_const (1:ℝ))
  have hle : (∫ z, f z ∂μ) ≤ H * C := by
    let S := Metric.closedBall x r
    have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
    have hb : ∀ z, f z ≤ S.indicator (fun _ ↦ C / r ^ d) z := by
      intro z
      by_cases hz : z ∈ S
      · simpa only [indicator_of_mem hz] using h₁ z
      · have h : r < ‖z - x‖ := by simpa [S, Metric.mem_closedBall, dist_eq_norm] using hz
        rw [indicator_of_notMem hz, hs z h]
    have hh := integral_mono hi ((integrable_const _).indicator hS) hb
    rw [integral_indicator_const _ hS, smul_eq_mul] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_right hm (show 0 ≤ C / r ^ d by positivity)).trans_eq
      (by field_simp))
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
    Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [integral_nonneg (μ := μ) (f := f) h₀, mul_nonneg hH hC],
    by linarith only [hle]⟩

theorem cold_repeat_smooth (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    {m : ℕ} {t R K r : ℝ} (ht : 0 < t) (hm : t ≤ (m : ℝ) * h) (hK : 0 < K)
    (hRK : 4 * R ^ 2 ≤ K ^ 2 * t) (hr : 0 < r) (hrt : r ^ 2 ≤ t)
    {F : E → ℝ} {B : ℝ≥0} (hF : ColdTest B F) (hb : ∀ z, ‖shiftTest U h F m z‖ ≤ R)
    (n : ℕ) (hn : 2 * m ≤ n) (x z : E) (hz : ‖z - x‖ ≤ r) :
    shiftTest U h F n z ≤ shiftTest U h F n x + K*r := by
  have hmp : 0 < m := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at hm
    simp at hm
    linarith
  let G := shiftTest U h F (n-m)
  have hG : ColdTest B G := hF.run U L hconv hU hLip hh hstep _
  have hG' (y : E) : ‖G y‖ ≤ R := by
    unfold G
    rw [show n-m = m + (n - 2 * m) by omega, shiftTest_add]
    exact shiftTest_bound U h hb _ _
  let μ (a : E) := (ulaLawStep U h)^[m] (Measure.dirac a)
  have hp (a : E) : IsProbabilityMeasure (μ a) :=
    ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac a) m
  have hmem (a : E) : MemLp G 2 (μ a) :=
    MemLp.of_bound hG.1.continuous.aestronglyMeasurable R (Eventually.of_forall hG')
  have hvar : (∫ u, G u ^ 2 ∂μ x) ≤ R ^ 2 := by
    simpa only [coldPair, sq] using coldPair_sq_bound (μ x) G hG'
  have hd : ‖z - x‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz _
  have hmean := convex_ula_shift_mean U L hU hconv hLip hh hstep m hmp z x
    (hd.trans (hrt.trans hm)) G hG.1.continuous.measurable (hmem z) (hmem x)
  have ht' := ht.trans_le hm
  have hsq : (shiftTest U h F n z - shiftTest U h F n x) ^ 2 ≤ (K*r) ^ 2 := by
    have hrep : shiftTest U h F n = shiftTest U h G m := by
      unfold G
      rw [← shiftTest_add, Nat.sub_add_cancel (by omega)]
    rw [hrep, shiftTest_dirac U L hLip h hG m z, shiftTest_dirac U L hLip h hG m x]
    apply hmean.trans
    apply (mul_le_mul_of_nonneg_left hvar (by positivity)).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ ht']
    calc
      _ = ‖z - x‖ ^ 2 * (4 * R ^ 2) := by ring
      _ ≤ r ^ 2 * (K ^ 2 * ((m : ℝ) * h)) := mul_le_mul hd
        (hRK.trans (by gcongr)) (by positivity) (by positivity)
      _ = _ := by ring
  linarith only [(sq_le_sq.mp hsq).trans_eq (abs_of_pos (mul_pos hK hr)),
    le_abs_self (shiftTest U h F n z - shiftTest U h F n x)]

theorem cold_point_test_le (U : E → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : MemLp (fun x ↦ x) 2 μ)
    {F : E → ℝ} {B : ℝ≥0} (hF : ColdTest B F) (hc : (∫ z, F z ∂μ) = 0)
    (h : ℝ) (n : ℕ) (x : E) {ε : ℝ} (hε : 0 < ε)
    (ha : wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) μ ≤ ENNReal.ofReal ε) :
    shiftTest U h F n x ≤ (B : ℝ) * ε := by
  have hp (k : ℕ) := ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac x) k
  have hi (k : ℕ) : MemLp (fun z ↦ z) 2 ((ulaLawStep U h)^[k] (Measure.dirac x)) := by
    induction k with
    | zero =>
      apply MemLp.of_bound measurable_id.aestronglyMeasurable ‖x‖
      simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ulaLawStep_memLp_two U L hLip h _ ih
  have hw := ProximalLangevin.integral_lipschitz_wasserstein2 _ μ (hi n) hμ hF.1
  rw [hc, sub_zero, Real.norm_eq_abs] at hw
  rw [shiftTest_dirac U L hLip h hF]
  exact (le_abs_self _).trans (hw.trans (mul_le_mul_of_nonneg_left
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top ha).trans_eq
      (ENNReal.toReal_ofReal hε.le)) B.coe_nonneg))

private lemma cold_center_interval (μ : Measure E) [IsProbabilityMeasure μ]
    {x : E} {a b r : ℝ} {B : ℝ≥0} {f g : E → ℝ}
    (hf : ColdTest B (fun z ↦ f z - 1)) (h₀ : ∀ z, 0 ≤ f z)
    (hs : ∀ z, r < ‖z - x‖ → f z = 0) (hi : ∫ z, f z ∂μ = 1)
    (hg : ColdTest B g) (hint : ∀ z, ‖z - x‖ ≤ r → a ≤ g z ∧ g z ≤ b) :
    a ≤ coldPair μ (fun z ↦ f z - 1) g + (∫ z, g z ∂μ) ∧
    coldPair μ (fun z ↦ f z - 1) g + (∫ z, g z ∂μ) ≤ b := by
  have hfi : Integrable f μ := by
    simpa only [Pi.add_def, sub_add_cancel] using (hf.integrable μ).add (integrable_const (1:ℝ))
  have hc : ∀ z, (f z - 1) * g z + g z = f z * g z := fun z ↦ by ring
  have hfg : Integrable (fun z ↦ f z * g z) μ := by
    simp_rw [← hc]
    exact (hf.product hg μ).add (hg.integrable μ)
  have hp (z : E) : f z * a ≤ f z * g z ∧ f z * g z ≤ f z * b := by
    by_cases h : ‖z - x‖ ≤ r
    · exact ⟨mul_le_mul_of_nonneg_left (hint z h).1 (h₀ z),
        mul_le_mul_of_nonneg_left (hint z h).2 (h₀ z)⟩
    · simp [hs z (not_le.mp h)]
  have h₁ := integral_mono (hfi.mul_const a) hfg (fun z ↦ (hp z).1)
  have h₂ := integral_mono hfg (hfi.mul_const b) (fun z ↦ (hp z).2)
  rw [integral_mul_const, hi, one_mul] at h₁ h₂
  unfold coldPair
  rw [← integral_add (hf.product hg μ) (hg.integrable μ)]
  simp_rw [hc]
  exact ⟨h₁,h₂⟩

/-- A successful iterate must satisfy this test inequality at *every* small
radius. The left side is independent of the radius. -/
theorem cold_point_correlation (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp (fun x ↦ x) 2 μ) (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    (x : E) (m : ℕ) (B : ℝ≥0) (hB : 1 ≤ (B : ℝ)) {e : ℝ} (he : 0 ≤ e)
    (hsym : ∀ n : ℕ, ∀ f g : E → ℝ, ColdTest B f → ColdTest B g →
      coldPair μ f (shiftTest U h g (m*n)) ≤ coldPair μ g (shiftTest U h f (m*n)) + n * e)
    {q R K t C H r : ℝ} {d : ℕ} (hq : 0 < q) (hq' : q ≤ 1 / 2) (hR : q * R ^ 2 ≤ 1 / 8)
    (ht : 0 < t) (hm : t ≤ (m : ℝ) * h) (hK : 0 < K)
    (hRK : 4 * R ^ 2 ≤ K ^ 2 * t) (hr : 0 < r) (hrt : r ^ 2 ≤ t)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hsize : 1 + H*C ≤ R)
    (hball : ∀ z, ((ulaLawStep U h)^[m] (Measure.dirac z)).real
      (Metric.closedBall x r) ≤ H * r ^ d)
    (g : E → ℝ) (hg : ColdTest B g) (hg₁ : ∀ z, ‖g z‖ ≤ 1) (hgμ : (∫ z, g z ∂μ) ≤ 1/4)
    (hst : ∀ z, ‖z - x‖ ≤ r → 3/4 ≤ ∫ a, g a ∂(ulaLawStep U h)^[m*2] (Measure.dirac z))
    (f : E → ℝ) (hf : ColdTest B (fun z ↦ f z - 1))
    (h₀ : ∀ z, 0 ≤ f z) (h₁ : ∀ z, f z ≤ C / r ^ d)
    (hs : ∀ z, r < ‖z - x‖ → f z = 0) (hi : ∫ z, f z ∂μ = 1)
    (j : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hacc : wasserstein2 ((ulaLawStep U h)^[m*(2*(j+2))] (Measure.dirac x)) μ ≤
      ENNReal.ofReal ε) :
    q ^ j / 8 ≤ K * r + (B : ℝ) * ε + (3 * (j:ℝ) + 10) * e := by
  let F := fun z ↦ f z - 1
  have hF : ColdTest B F := hf
  have hfi : Integrable f μ := by
    simpa only [Pi.add_def, sub_add_cancel] using (hf.integrable μ).add (integrable_const (1:ℝ))
  have hmean : (∫ z, F z ∂μ) = 0 := by
    unfold F
    rw [integral_sub hfi (integrable_const _), hi, integral_const, probReal_univ,
      one_smul, sub_self]
  have hb (z : E) : ‖shiftTest U h F m z‖ ≤ R := by
    rw [shiftTest_dirac U L hLip h hF]
    have := ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac z) m
    exact (cold_bump_bound _ x hC hH hr (hball z) hf h₀ h₁ hs).trans hsize
  have h1 : ColdTest B (fun _ : E ↦ 1) := ColdTest.one hB
  have hloc : 1 / 2 - 2 * e ≤ coldPair μ F (shiftTest U h g (m*2)) := by
    have hs' := hsym 2 _ g h1 hg
    rw [shiftTest_one] at hs'
    simp only [coldPair, one_mul, mul_one, Nat.cast_ofNat] at hs'
    have hrun := hg.run U L hconv hU hLip hh hstep (m*2)
    have hl := (cold_center_interval μ (a := 3/4) (b := (B : ℝ)) hf h₀ hs hi hrun
      (fun z hz ↦ ⟨by rw [shiftTest_dirac U L hLip h hg]; exact hst z hz,
        (le_abs_self _).trans (hrun.2 z)⟩)).1
    unfold F
    linarith only [hl, hs', hgμ]
  have hc := cold_correlation μ U L hconv hU hLip hh hstep m B he hsym
    hq hq' hR F g hF hg hg₁ hb hloc j
  let k := 2*(j+2)
  have hmk : 2 * m ≤ m*k := by
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by unfold k; omega)
  have htest := cold_point_test_le U L hLip μ hμ hF hmean h (m*k) x hε hacc
  have hrun := hF.run U L hconv hU hLip hh hstep (m*k)
  have hu := (cold_center_interval μ (a := -(B : ℝ)) (b := (B : ℝ)*ε + K*r) hf h₀ hs hi hrun
    (fun z hz ↦ ⟨(abs_le.mp (show |shiftTest U h F (m*k) z| ≤ (B : ℝ) from hrun.2 z)).1,
      (cold_repeat_smooth U L hconv hU hLip hh hstep ht hm hK hRK hr hrt hF hb (m*k) hmk
        x z hz).trans (add_le_add htest le_rfl)⟩)).2
  have hv := hsym k F _ hF h1
  rw [shiftTest_one] at hv
  simp only [coldPair, mul_one, one_mul, hmean] at hv
  unfold k at hu hv
  push_cast at hv
  unfold F at hu hv hc
  linarith only [hc, hu, hv]

end ULA.Convex
