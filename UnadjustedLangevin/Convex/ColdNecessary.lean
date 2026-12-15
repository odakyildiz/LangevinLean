import UnadjustedLangevin.Convex.ColdPoint
import UnadjustedLangevin.Convex.ColdSmoothing
import UnadjustedLangevin.Convex.ColdSymmetry
import UnadjustedLangevin.Convex.ColdBump
import UnadjustedLangevin.Convex.ColdStepLimit
import UnadjustedLangevin.Convex.ColdStay
import UnadjustedLangevin.Convex.ColdInterpolate
import UnadjustedLangevin.Convex.ColdWindow

set_option linter.style.header false

/-! # A logarithmic lower bound at every fixed target and point

The moment equation forces the step to be small. The correlation estimate
then rules out equilibration in less than logarithmic physical time. All
test functions are used only in the proof of a lower bound on the law
started from the given point mass. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem cold_common_test {C A r : ℝ} {d : ℕ} (hC : 1 ≤ C)
    (hCA : C ≤ A) (hr : 0 < r) (hr' : r ≤ 1)
    {G : ℝ≥0} (hG : (G : ℝ) ≤ A) (g : E → ℝ) (hg : LipschitzWith G g)
    (hg' : ∀ z, ‖g z‖ ≤ 1) (f : E → ℝ) (h₀ : ∀ z, 0 ≤ f z)
    (h₁ : ∀ z, f z ≤ C / r ^ d) (hf : LipschitzWith (C / r ^ (d + 1)).toNNReal f) :
    let B := (A / r ^ (d + 1)).toNNReal
    1 ≤ (B : ℝ) ∧ ColdTest B g ∧ ColdTest B (fun z ↦ f z - 1) := by
  intro B
  have hA : 1 ≤ A := hC.trans hCA
  have hC₀ : 0 ≤ C := by linarith
  have hA₀ : 0 ≤ A := by linarith
  have hB : (B : ℝ) = A / r ^ (d + 1) := Real.coe_toNNReal _ (by positivity)
  have hab : A ≤ (B : ℝ) := hB.symm ▸ le_div_self hA₀ (by positivity) (pow_le_one₀ hr.le hr')
  have hb := hA.trans hab
  refine ⟨hb, ⟨hg.weaken (by exact_mod_cast hG.trans hab), fun z ↦ (hg' z).trans hb⟩,
    ?_, ?_⟩
  · have hle : (C / r ^ (d + 1)).toNNReal ≤ B := Real.toNNReal_le_toNNReal (by gcongr)
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [dist_sub_right]
    exact (hf.weaken hle).dist_le_mul z w
  · intro z
    have hbound : f z ≤ (B : ℝ) := by
      rw [hB]
      apply (h₁ z).trans
      exact div_le_div₀ hA₀ hCA (by positivity) (pow_le_pow_of_le_one hr.le hr' (by omega))
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [h₀ z], by linarith⟩

private theorem cold_transfer_budget (U : E → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 < h) (hstep : h * (L : ℝ) ≤ 1)
    {C K : ℝ} {m : ℕ}
    (hK : C * ((m : ℝ) * h) ≤ K)
    (B : ℝ≥0) (μ : Measure E)
    (hs : ∀ f g : E → ℝ, ColdTest B f → ColdTest B g →
      coldPair μ f (shiftTest U h g 1) ≤ coldPair μ g (shiftTest U h f 1) +
        C * h * Real.sqrt h * (B : ℝ) ^ 2) :
    ∀ n : ℕ, ∀ f g : E → ℝ, ColdTest B f → ColdTest B g →
      coldPair μ f (shiftTest U h g (m*n)) ≤ coldPair μ g (shiftTest U h f (m*n)) +
        n * (K * Real.sqrt h * (B : ℝ) ^ 2) := by
  intro n f g hf hg
  have hl := coldPair_transfer U L hconv hU hLip hh hstep μ B _ hs (m*n) f g hf hg
  refine hl.trans (add_le_add le_rfl ?_)
  rw [Nat.cast_mul]
  calc
    _ = (n:ℝ) * (C * ((m : ℝ) * h) * Real.sqrt h * (B : ℝ) ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- Root mean square distance to the reference minimum, used only to set the scale. -/
def coldRadius (U : E → ℝ) (c : E) := Real.sqrt (∫ z, ‖z - c‖ ^ 2 ∂gibbsMeasure U)

/-- Lower coefficient with no hidden choices of times, cutoffs or normalizers. -/
def coldLowerFactor (U : E → ℝ) (L : ℝ≥0) (c x : E) (e : ℝ) : ℝ :=
  let d := Fintype.card ι
  let D := coldStepSlope (Module.finrank ℝ E) L (coldRadius U c)
  let W := coldFloor (Module.finrank ℝ E) L e
  let t := min (1 / (4 * ((L : ℝ) + 1))) (99 * coldStayTime U c x / 200)
  let H := Real.exp 1 * (2 / Real.sqrt t) ^ d
  let C := coldBumpConstant U x
  let R := 1 + H * C
  let q := 1 / (8 * (1 + R ^ 2))
  let K := Real.sqrt (4 * R ^ 2 / t)
  let J := (2 * malaRejectionConstant U L + 1) * (100 * t / 99)
  let A := max C (coldCutoffLip U c : ℝ)
  let b := min t (1 / (16 * K))
  let P := 16 * (1 + 10 * J * Real.sqrt D) * (A / b ^ (d + 1)) ^ 2
  let B := (13/10) / q ^ (2 * (d + 1) + 1)
  coldLower W P B D t

set_option maxHeartbeats 1400000 in
-- Combining the block and scalar estimates unfolds the full list of constants once.
/-- Pointwise elapsed time and count on the entire explicit accuracy interval. -/
theorem convex_ula_cold_lower_explicit [Nonempty ι] (U : E → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤)
    (c : E) (hc : IsMinOn U univ c) (x : E) :
    let d := (Module.finrank ℝ E : ℝ)
    let D := coldStepSlope d L (coldRadius U c)
    let e := coldWindow d L (coldRadius U c)
    let a := coldLowerFactor U L c x e
    0 < D ∧ 0 < e ∧ e ≤ 1 ∧ 0 < a ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ e → ∀ h : ℝ, 0 < h → ∀ N : ℕ,
      (∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        ENNReal.ofReal ε) →
      D * a * (1 + Real.log (1 / ε)) ≤ (N : ℝ) * h ∧
      a * (1 + Real.log (1 / ε)) / ε ≤ (N : ℝ) := by
  intro dim D e a
  obtain ⟨hD, he, he₁, hW, hwindow⟩ := convex_ula_cold_window U L hL hconv hU hLip hZ c hc x
  change 0 < D at hD
  change 0 < e at he
  have := isProbabilityMeasure_gibbs_of_finite_partition U hU.continuous hZ
  let μ := gibbsMeasure U
  have hμ : MemLp (fun z ↦ z) 2 μ := convex_gibbs_memLp_id U hU.continuous hconv hZ 2
    (by norm_num)
  let G := coldCutoffLip U c
  let u := coldStayTime U c x
  obtain ⟨g, hu, hg, hg₁, hgμ, hstay⟩ :=
    convex_gibbs_ula_cold_stay_explicit U L hconv hU hLip hZ x c hc
  change 0 < u at hu
  let C := coldBumpConstant U x
  obtain ⟨hC, hbump⟩ := convex_ula_cold_bump_explicit U hU hZ x
  change 1 ≤ C at hC
  have hC₀ := zero_lt_one.trans_le hC
  let M := 2 * malaRejectionConstant U L + 1
  obtain ⟨hM, hsym⟩ := cold_ula_symmetry_explicit U L hconv hU hLip hZ
  change 0 < M at hM
  let t := min (1 / (4 * ((L : ℝ) + 1))) (99 * u / 200)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 99 * u / 200 := min_le_right _ _
  have htL := (le_div_iff₀ (by positivity : 0 < 4 * ((L:ℝ) + 1))).mp
    (show t ≤ 1 / (4 * ((L:ℝ) + 1)) from min_le_left _ _)
  have ht₁ : t ≤ 1 / 2 := by linarith only [htL, mul_pos ht hL]
  let d := Fintype.card ι
  let H := Real.exp 1 * (2 / Real.sqrt t) ^ d
  obtain ⟨hH, hball⟩ := convex_ula_cold_smoothing_explicit U L hLip t ht (min_le_left _ _)
  change 0 < H at hH
  let R := 1 + H*C
  let q := 1 / (8 * (1 + R ^ 2))
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * (1 + R ^ 2))).mpr
    linarith only [sq_nonneg R]
  have hR : q * R ^ 2 ≤ 1 / 8 := by
    unfold q
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  let K := Real.sqrt (4 * R ^ 2 / t)
  have hK : 0 < K := by unfold K R; positivity
  have hRK : 4 * R ^ 2 ≤ K ^ 2 * t :=
    (div_le_iff₀ ht).mp (Real.sq_sqrt (by positivity)).ge
  let J := M * (100 * t / 99)
  have hJ : 0 < J := by unfold J; positivity
  let A := max C (G:ℝ)
  have hA : 1 ≤ A := hC.trans (le_max_left _ _)
  have hA₀ := zero_lt_one.trans_le hA
  let b := min t (1 / (16 * K))
  have hb₀ : 0 < b := by unfold b; positivity
  have hbt : b ≤ t := min_le_left _ _
  let P := 16 * (1 + 10 * J * Real.sqrt D) * (A / b ^ (d + 1)) ^ 2
  let Q := (13/10) / q ^ (2 * (d + 1) + 1)
  have hP : 0 < P := by unfold P; positivity
  have hQ : 1 < Q := (one_lt_div (by positivity)).mpr
    ((pow_le_one₀ hq.le (by linarith : q ≤ 1)).trans_lt (by norm_num))
  obtain ⟨ha, hbound⟩ := cold_interpolate hW hP hQ hD ht
  refine ⟨hD, he, he₁, ha, ?_⟩
  intro ε hε hε' h hh N hacc
  obtain ⟨hhD, hf, htime⟩ := hwindow ε hε hε' h hh N hacc
  apply hbound ε hε h hh hhD N (hf.trans htime)
  intro hsmall
  have hht : h ≤ t := by linarith only [hsmall, ht]
  have hh₁ : h ≤ 1 := by linarith only [hht, ht₁]
  have hstep : h * (L:ℝ) ≤ 1 := by
    linarith only [htL, ht, mul_le_mul_of_nonneg_right hht hL.le]
  let m := ⌈t/h⌉₊
  have hm₀ : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm : t ≤ (m : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hm₂ : (m : ℝ) * h ≤ 100 * t / 99 := by
    have hi : (m:ℝ) < t/h + 1 := Nat.ceil_lt_add_one (by positivity)
    have hj := mul_le_mul_of_nonneg_right hi.le hh.le
    rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hj
    linarith only [hj, hsmall]
  have hm' : (m : ℝ) * h ≤ 2 * t := by linarith only [hm₂, ht]
  let j := N / (2 * m)
  have hj : 2 * (j:ℝ) * t ≤ (N:ℝ) * h := by
    have hle : (j:ℝ) * (2 * (m : ℝ)) ≤ (N:ℝ) := by exact_mod_cast Nat.div_mul_le_self N (2*m)
    linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ (j:ℝ) by positivity),
      mul_le_mul_of_nonneg_right hle hh.le]
  have hN : N ≤ m*(2*(j+2)) := by
    rw [← mul_assoc, Nat.mul_comm m 2]
    exact (Nat.lt_mul_div_succ N (by omega : 0 < 2*m)).le.trans
      (Nat.mul_le_mul_left _ (by unfold j; omega))
  refine ⟨j, hj, cold_linear_power (d+1) j hq (by linarith) hA hD hJ hK hb₀
    (by linarith only [hbt, ht₁]) (min_le_right _ _) hε (hε'.trans he₁) hhD ?_⟩
  let r := b * q ^ j
  have hr : 0 < r := by unfold r; positivity
  have hrt : r ≤ t := (mul_le_of_le_one_right hb₀.le
    (pow_le_one₀ hq.le (by linarith only [hq']))).trans hbt
  have hru : r ≤ u := by linarith only [hrt, ht', hu]
  have hr' : r ≤ 1 := by linarith only [hrt, ht₁]
  have hr₂ : r ^ 2 ≤ t := by nlinarith only [hr, hr', hrt]
  obtain ⟨f,h₀,h₁,hs,hi,hf⟩ := hbump r hr hr'
  let B := (A / r ^ (d + 1)).toNNReal
  have hB : (B : ℝ) = A / r ^ (d + 1) :=
    Real.coe_toNNReal _ (div_nonneg (zero_le_one.trans hA) (by positivity))
  obtain ⟨hb, hgB, hfB⟩ := cold_common_test hC (show C ≤ A from le_max_left _ _)
    hr hr' (show (G:ℝ) ≤ A from le_max_right _ _) g hg hg₁ f h₀ h₁ hf
  have htr := cold_transfer_budget U L hconv hU hLip hh hstep
    (mul_le_mul_of_nonneg_left hm₂ hM.le) B μ
    (fun a b ha hb ↦ sub_le_iff_le_add'.mp
      (abs_le.mp (hsym h hh hh₁ B a b ha.1 hb.1 ha.2 hb.2)).2)
  have htime : ((m * 2 : ℕ) : ℝ)*h ≤ u := by push_cast; linarith only [hm₂, ht']
  have hcor := cold_point_correlation μ hμ U L hconv hU hLip hh hstep x m B hb
    (by positivity : 0 ≤ J * Real.sqrt h * (B : ℝ) ^ 2) htr hq hq' hR ht hm hK hRK hr hr₂
    (zero_le_one.trans hC) hH.le (le_refl R) (fun z ↦ hball h hh hht m hm hm' z x r hr)
    g hgB hg₁ hgμ (fun z hz ↦ hstay h hh hstep _ htime z (hz.trans hru))
    f hfB h₀ h₁ hs hi j hε (hacc _ hN)
  rw [hB] at hcor
  exact hcor

/-- At each fixed potential and fixed point, any positive step giving persistent
absolute W₂ accuracy requires at least order log(1/ε) elapsed time. -/
theorem convex_gibbs_ula_cold_time [Nonempty ι] (U : E → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (x : E) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ h : ℝ, 0 < h → ∀ N : ℕ,
      (∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        ENNReal.ofReal ε) → c * (1 + Real.log (1 / ε)) ≤ (N : ℝ) * h := by
  obtain ⟨c, hc⟩ := convex_gibbs_exists_minimizer U hU.continuous hconv hZ
  obtain ⟨hd, he, he₁, ha, hcount⟩ :=
    convex_ula_cold_lower_explicit U L hL hconv hU hLip hZ c (fun z _ ↦ hc z) x
  exact ⟨_, _, mul_pos hd ha, he, he₁, fun ε hε hε' h hh N hacc ↦
    (hcount ε hε hε' h hh N hacc).1⟩

/-- At each fixed potential and fixed point, any positive step giving persistent
absolute W₂ accuracy requires at least order ε⁻¹ log(1/ε) evaluations. -/
theorem convex_gibbs_ula_cold_necessary [Nonempty ι] (U : E → ℝ) (L : ℝ≥0)
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (hZ : gibbsPartition U ≠ ⊤) (x : E) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ h : ℝ, 0 < h → ∀ N : ℕ,
      (∀ n ≥ N, wasserstein2 ((ulaLawStep U h)^[n] (Measure.dirac x)) (gibbsMeasure U) ≤
        ENNReal.ofReal ε) → c * (1 + Real.log (1/ε)) / ε ≤ (N:ℝ) := by
  obtain ⟨c, hc⟩ := convex_gibbs_exists_minimizer U hU.continuous hconv hZ
  obtain ⟨_, he, he₁, ha, hcount⟩ :=
    convex_ula_cold_lower_explicit U L hL hconv hU hLip hZ c (fun z _ ↦ hc z) x
  exact ⟨_, _, ha, he, he₁, fun ε hε hε' h hh N hacc ↦
    (hcount ε hε hε' h hh N hacc).2⟩

end ULA.Convex
