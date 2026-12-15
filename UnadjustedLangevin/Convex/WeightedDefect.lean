import UnadjustedLangevin.Convex.UniformBound
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

set_option linter.style.header false

/-! # Fourth moments and weighted stationary block defects -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace ULA.Convex

local instance lpFourNormExponent : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

section WeightedCost

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]

/-- The weighted squared displacement is bounded by the squared `L⁴`
displacement and the `L²` weight. -/
theorem weighted_displacement_lintegral_le (P : Measure Ω) (D : Ω → H) (w : Ω → ℝ)
    (hD : AEStronglyMeasurable D P) (hw : AEStronglyMeasurable w P) :
    (∫⁻ ω, ENNReal.ofReal (‖D ω‖ ^ 2 * w ω) ∂P) ≤
      eLpNorm D 4 P ^ 2 * eLpNorm w 2 P := by
  let f : Ω → ℝ≥0∞ := fun ω ↦ ‖D ω‖ₑ ^ (2 : ℝ)
  let g : Ω → ℝ≥0∞ := fun ω ↦ ‖w ω‖ₑ
  have hf : AEMeasurable f P := hD.enorm.pow_const _
  have hg : AEMeasurable g P := hw.enorm
  calc
    _ ≤ ∫⁻ ω, (f * g) ω ∂P := by
      apply lintegral_mono
      intro ω
      change ENNReal.ofReal (‖D ω‖ ^ 2 * w ω) ≤ (‖D ω‖ₑ ^ (2 : ℝ)) * ‖w ω‖ₑ
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _) 2,
        ENNReal.rpow_two, ofReal_norm]
      apply mul_le_mul_right
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ (∫⁻ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) *
        (∫⁻ ω, g ω ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hf hg
    _ = _ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hD,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hw]
      simp only [f, g, ← ENNReal.rpow_mul, ENNReal.toReal_ofNat, ← ENNReal.rpow_two]
      norm_num [← ENNReal.rpow_mul]

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- A coupled endpoint displacement of order `h` in `L⁴` gives a squared
weighted cost of order `h²` when both positions have bounded `L²` weights. -/
theorem convex_weighted_endpoint_cost_le (P : Measure Ω) (X Y : Ω → H) (w : H → ℝ)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hw : Measurable w)
    {D h M : ℝ} (hD : 0 ≤ D) (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hFourth : eLpNorm (fun ω ↦ X ω - Y ω) 4 P ≤ ENNReal.ofReal (D * h))
    (hWX : eLpNorm (w ∘ X) 2 P ≤ ENNReal.ofReal M)
    (hWY : eLpNorm (w ∘ Y) 2 P ≤ ENNReal.ofReal M) :
    (∫⁻ p : H × H, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 * ((w p.1 + w p.2) / 2))
        ∂(aeRandomVariableCoupling P X Y hX hY).joint) ≤
      ENNReal.ofReal ((D * h) ^ 2 * M) := by
  let average : Ω → ℝ := fun ω ↦ (w (X ω) + w (Y ω)) / 2
  have hWeight : eLpNorm average 2 P ≤ ENNReal.ofReal M := by
    have heq : average = (1 / 2 : ℝ) • ((w ∘ X) + (w ∘ Y)) := by
      ext ω
      change _ = (1 / 2 : ℝ) * (w (X ω) + w (Y ω))
      dsimp [average]
      ring
    have hFactor : ‖(1 / 2 : ℝ)‖ₑ = ENNReal.ofReal (1 / 2) := by
      rw [← ofReal_norm, Real.norm_of_nonneg (by norm_num)]
    rw [heq, eLpNorm_const_smul, hFactor]
    calc
      _ ≤ ENNReal.ofReal (1 / 2) *
          (eLpNorm (w ∘ X) 2 P + eLpNorm (w ∘ Y) 2 P) :=
        mul_le_mul_right (eLpNorm_add_le (p := 2) (by norm_num)) _
      _ ≤ ENNReal.ofReal (1 / 2) * (ENNReal.ofReal M + ENNReal.ofReal M) :=
        mul_le_mul_right (add_le_add hWX hWY) _
      _ = ENNReal.ofReal M := by
        rw [← ENNReal.ofReal_add hM hM, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
  change (∫⁻ p : H × H, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 * ((w p.1 + w p.2) / 2))
      ∂P.map (fun ω ↦ (X ω, Y ω))) ≤ _
  rw [lintegral_map' (by fun_prop) (hX.prodMk hY)]
  change (∫⁻ ω, ENNReal.ofReal (‖X ω - Y ω‖ ^ 2 * average ω) ∂P) ≤ _
  have hAverage : AEStronglyMeasurable average P :=
    ((hw.comp_aemeasurable hX).add (hw.comp_aemeasurable hY)).div_const 2 |>.aestronglyMeasurable
  refine (weighted_displacement_lintegral_le P (fun ω ↦ X ω - Y ω) average
    (hX.sub hY).aestronglyMeasurable hAverage).trans ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (mul_nonneg hD hh) 2]
  exact mul_le_mul' (pow_le_pow_left' hFourth 2) hWeight

end WeightedCost

section MartingaleMoments

variable {Ω H : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] (P : Measure Ω) [IsFiniteMeasure P]

private theorem norm_add_fourth_le (x y : H) :
    ‖x + y‖ ^ 4 ≤ ‖x‖ ^ 4 + 4 * (‖x‖ ^ 2 * inner ℝ x y) +
      8 * (‖x‖ ^ 2 * ‖y‖ ^ 2) + 3 * ‖y‖ ^ 4 := by
  have hInner := abs_real_inner_le_norm x y
  have hBound := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hInner) (sq_nonneg ‖y‖)
  have hSq := sq_le_sq.mpr (hInner.trans (le_abs_self _))
  rw [show ‖x + y‖ ^ 4 = (‖x + y‖ ^ 2) ^ 2 by ring, norm_add_sq_real]
  nlinarith [hBound, hSq, sq_nonneg (‖x‖ * ‖y‖ - ‖y‖ ^ 2)]

private theorem norm_sq_mul_inner_integrable {X Y : Ω → H}
    (hX : MemLp X 4 P) (hY : MemLp Y 4 P) :
    Integrable (fun ω ↦ ‖X ω‖ ^ 2 * inner ℝ (X ω) (Y ω)) P := by
  have hXm := hX.aestronglyMeasurable
  have hYm := hY.aestronglyMeasurable
  refine (hX.integrable_norm_pow' (p := 4) |>.add
    (hY.integrable_norm_pow' (p := 4))).mono' (by fun_prop) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖X ω‖)]
  simp only [Pi.add_apply]
  calc
    _ ≤ ‖X ω‖ ^ 2 * (‖X ω‖ * ‖Y ω‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (sq_nonneg _)
    _ ≤ ‖X ω‖ ^ 4 + ‖Y ω‖ ^ 4 := by
      have hxy := mul_nonneg (sq_nonneg ‖X ω‖) (sq_nonneg (‖X ω‖ - ‖Y ω‖))
      nlinarith [hxy, sq_nonneg (‖X ω‖ ^ 2 - ‖Y ω‖ ^ 2)]

/-- The square root of the fourth moment increases by at most four times
that of a centered increment. Only the fourth moments of the increment and
the preceding sum enter the bound. -/
theorem sqrt_fourth_moment_add_le {X Y : Ω → H} (hX : MemLp X 4 P) (hY : MemLp Y 4 P)
    (hCentered : (∫ ω, ‖X ω‖ ^ 2 * inner ℝ (X ω) (Y ω) ∂P) = 0) :
    Real.sqrt (∫ ω, ‖X ω + Y ω‖ ^ 4 ∂P) ≤
      Real.sqrt (∫ ω, ‖X ω‖ ^ 4 ∂P) + 4 * Real.sqrt (∫ ω, ‖Y ω‖ ^ 4 ∂P) := by
  have hSquared {Z : Ω → H} (hZ : MemLp Z 4 P) : MemLp (fun ω ↦ ‖Z ω‖ ^ 2) 2 P := by
    have heq := hZ.norm_rpow_div (2 : ℝ≥0∞)
    have hExp : (4 : ℝ≥0∞) / 2 = 2 := calc
      (4 : ℝ≥0∞) / 2 = (2 * 2) / 2 := by norm_num
      _ = 2 := ENNReal.mul_div_cancel_right (by simp) (by simp)
    simpa only [hExp, ENNReal.toReal_ofNat, Real.rpow_two] using heq
  have hX2 := hSquared hX
  have hY2 := hSquared hY
  have hCross : Integrable (fun ω ↦ ‖X ω‖ ^ 2 * ‖Y ω‖ ^ 2) P := hX2.integrable_mul hY2
  have hSchwarz := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all P fun ω ↦ sq_nonneg ‖X ω‖) (ae_of_all P fun ω ↦ sq_nonneg ‖Y ω‖)
    (by simpa using hX2) (by simpa using hY2)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, ← pow_mul] at hSchwarz
  change (∫ ω, ‖X ω‖ ^ 2 * ‖Y ω‖ ^ 2 ∂P) ≤
    Real.sqrt (∫ ω, ‖X ω‖ ^ 4 ∂P) * Real.sqrt (∫ ω, ‖Y ω‖ ^ 4 ∂P) at hSchwarz
  let a := ∫ ω, ‖X ω‖ ^ 4 ∂P
  let b := ∫ ω, ‖Y ω‖ ^ 4 ∂P
  have ha : 0 ≤ a := integral_nonneg fun _ ↦ by positivity
  have hb : 0 ≤ b := integral_nonneg fun _ ↦ by positivity
  have hX4 := hX.integrable_norm_pow' (p := 4)
  have hY4 := hY.integrable_norm_pow' (p := 4)
  have hCenter4 := (norm_sq_mul_inner_integrable P hX hY).const_mul 4
  have hCross8 := hCross.const_mul 8
  have hY43 := hY4.const_mul 3
  have hAdd : (∫ ω, ‖X ω + Y ω‖ ^ 4 ∂P) ≤ a +
      8 * (∫ ω, ‖X ω‖ ^ 2 * ‖Y ω‖ ^ 2 ∂P) + 3 * b := by
    have hBound := integral_mono ((hX.add hY).integrable_norm_pow' (p := 4))
      (((hX4.add hCenter4).add hCross8).add hY43)
      (fun ω ↦ norm_add_fourth_le (X ω) (Y ω))
    rw [integral_add' ((hX4.add hCenter4).add hCross8) hY43,
      integral_add' (hX4.add hCenter4) hCross8, integral_add' hX4 hCenter4,
      integral_const_mul, integral_const_mul, integral_const_mul, hCentered, mul_zero, add_zero]
      at hBound
    exact hBound
  have hFinal : (∫ ω, ‖X ω + Y ω‖ ^ 4 ∂P) ≤ (Real.sqrt a + 4 * Real.sqrt b) ^ 2 := by
    change _ ≤ Real.sqrt a * Real.sqrt b at hSchwarz
    calc
      _ ≤ a + 8 * (∫ ω, ‖X ω‖ ^ 2 * ‖Y ω‖ ^ 2 ∂P) + 3 * b := hAdd
      _ ≤ (Real.sqrt a + 4 * Real.sqrt b) ^ 2 := by
        have hScale := mul_le_mul_of_nonneg_left hSchwarz (show 0 ≤ (8 : ℝ) by norm_num)
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  exact (Real.sqrt_le_left (by positivity)).mpr hFinal

/-- Conditional centering annihilates the linear term in the fourth-moment
estimate whenever the accumulated sum is measurable in the past. -/
theorem integral_norm_sq_mul_inner_eq_zero_of_condExp [CompleteSpace H]
    {mPast : MeasurableSpace Ω} (hPast : mPast ≤ mΩ) {X Y : Ω → H}
    (hX : MemLp X 4 P) (hY : MemLp Y 4 P) (hAdapted : AEStronglyMeasurable[mPast] X P)
    (hCentered : P[Y | mPast] =ᵐ[P] 0) :
    (∫ ω, ‖X ω‖ ^ 2 * inner ℝ (X ω) (Y ω) ∂P) = 0 := by
  let B : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  let f : Ω → H := fun ω ↦ ‖X ω‖ ^ 2 • X ω
  have hNorm : AEStronglyMeasurable[mPast] (fun ω ↦ ‖X ω‖) P :=
    continuous_norm.comp_aestronglyMeasurable hAdapted
  have hNormSq : AEStronglyMeasurable[mPast] (fun ω ↦ ‖X ω‖ ^ 2) P := hNorm.pow 2
  have hf : AEStronglyMeasurable[mPast] f P := hNormSq.smul hAdapted
  have hEq : (fun ω ↦ B (f ω) (Y ω)) = fun ω ↦ ‖X ω‖ ^ 2 * inner ℝ (X ω) (Y ω) := by
    funext ω
    change inner ℝ (‖X ω‖ ^ 2 • X ω) (Y ω) = _
    rw [real_inner_smul_left]
  have hProduct : Integrable (fun ω ↦ B (f ω) (Y ω)) P := by
    rw [hEq]
    exact norm_sq_mul_inner_integrable (mΩ := mΩ) P hX hY
  rw [← hEq, ← integral_condExp hPast]
  have hPulled := condExp_bilin_of_aestronglyMeasurable_left B hf hProduct
    (hY.integrable (by norm_num))
  apply integral_eq_zero_of_ae
  filter_upwards [hPulled, hCentered] with ω hω hc
  simp [hω, hc]

/-- Fourth moments of a sum of martingale differences accumulate in
quadrature, with no bounded-increment or deterministic variance premise. -/
theorem sqrt_fourth_moment_sum_le_of_condExp [CompleteSpace H]
    (past : ℕ → MeasurableSpace Ω) (hPast : ∀ j, past j ≤ mΩ)
    (D : ℕ → Ω → H) (k : ℕ) (hD : ∀ j < k, MemLp (D j) 4 P)
    (hAdapted : ∀ j < k, AEStronglyMeasurable[past j] (fun ω ↦ ∑ i ∈ Finset.range j, D i ω) P)
    (hCentered : ∀ j < k, P[D j | past j] =ᵐ[P] 0) :
    Real.sqrt (∫ ω, ‖∑ i ∈ Finset.range k, D i ω‖ ^ 4 ∂P) ≤
      4 * ∑ j ∈ Finset.range k, Real.sqrt (∫ ω, ‖D j ω‖ ^ 4 ∂P) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let X : Ω → H := fun ω ↦ ∑ i ∈ Finset.range k, D i ω
    have hMemX : MemLp X 4 P := memLp_finsetSum _ fun i hi ↦ hD i
      ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self k))
    have hk : k < k + 1 := Nat.lt_succ_self k
    have hDX := integral_norm_sq_mul_inner_eq_zero_of_condExp P (hPast k) hMemX
      (hD k hk) (hAdapted k hk) (hCentered k hk)
    simp only [Finset.sum_range_succ]
    change Real.sqrt (∫ ω, ‖X ω + D k ω‖ ^ 4 ∂P) ≤ 4 * _
    have hp := sqrt_fourth_moment_add_le P hMemX (hD k hk) hDX
    have hi := ih (fun i hi ↦ hD i (hi.trans hk)) (fun i hi ↦ hAdapted i (hi.trans hk))
      (fun i hi ↦ hCentered i (hi.trans hk))
    dsimp [X] at hp ⊢
    linarith

omit [InnerProductSpace ℝ H] [IsFiniteMeasure P] in
/-- The square of the `L⁴` norm is the square root of the fourth moment. -/
theorem lpFour_norm_sq_eq_sqrt_integral (Z : Lp H 4 P) :
    ‖Z‖ ^ 2 = Real.sqrt (∫ ω, ‖Z ω‖ ^ 4 ∂P) := by
  have hMeas := Lp.aestronglyMeasurable Z
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hMeas,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity) (by fun_prop),
    ← ENNReal.toReal_rpow, ← Real.rpow_two, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
  norm_num only [ENNReal.toReal_ofNat, div_mul_eq_mul_div, one_mul]
  congr 2
  apply lintegral_congr
  intro ω
  rw [← ofReal_norm, ENNReal.rpow_ofNat, ENNReal.ofReal_pow (norm_nonneg _) 4]

/-- A sum of martingale differences in `L⁴` has squared norm at most four
times the sum of the squared norms of its increments. -/
theorem lpFour_norm_sum_sq_le_of_condExp [CompleteSpace H]
    (past : ℕ → MeasurableSpace Ω) (hPast : ∀ j, past j ≤ mΩ)
    (D : ℕ → Lp H 4 P) (k : ℕ)
    (hAdapted : ∀ j < k, AEStronglyMeasurable[past j] (fun ω ↦ ∑ i ∈ Finset.range j, D i ω) P)
    (hCentered : ∀ j < k, P[D j | past j] =ᵐ[P] 0) :
    ‖∑ i ∈ Finset.range k, D i‖ ^ 2 ≤ 4 * ∑ j ∈ Finset.range k, ‖D j‖ ^ 2 := by
  rw [lpFour_norm_sq_eq_sqrt_integral P]
  simp_rw [lpFour_norm_sq_eq_sqrt_integral P (D _)]
  have hEq : (∫ ω, ‖(∑ i ∈ Finset.range k, D i : Lp H 4 P) ω‖ ^ 4 ∂P) =
      ∫ ω, ‖∑ i ∈ Finset.range k, D i ω‖ ^ 4 ∂P := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range k) D] with ω hω
    rw [hω]
  rw [hEq]
  exact sqrt_fourth_moment_sum_le_of_condExp P past hPast (fun j ω ↦ D j ω) k
    (fun j _ ↦ Lp.memLp (D j)) hAdapted hCentered

end MartingaleMoments

section DiscreteQuadrature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Discrete summation by parts controls the weighted increments of an error
sequence by the total variation of the weights and its uniform norm bound. -/
theorem norm_weighted_increment_sum_le (a : ℕ → ℝ) (f : ℕ → E) (k : ℕ)
    {B : ℝ} (hBound : ∀ i ≤ k, ‖f i‖ ≤ B) :
    ‖∑ i ∈ Finset.range k, a i • (f (i + 1) - f i)‖ ≤
      (|a k| + |a 0| + ∑ i ∈ Finset.range k, |a i - a (i + 1)|) * B := by
  have hParts : ∀ n : ℕ, (∑ i ∈ Finset.range n, a i • (f (i + 1) - f i)) =
      a n • f n - a 0 • f 0 + ∑ i ∈ Finset.range n, (a i - a (i + 1)) • f (i + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, smul_sub, sub_smul]
      abel
  rw [hParts]
  calc
    _ ≤ ‖a k • f k - a 0 • f 0‖ + ‖∑ i ∈ Finset.range k, (a i - a (i + 1)) • f (i + 1)‖ :=
      norm_add_le _ _
    _ ≤ (|a k| * B + |a 0| * B) + ∑ i ∈ Finset.range k, |a i - a (i + 1)| * B := by
      apply add_le_add
      · refine (norm_sub_le _ _).trans ?_
        simp only [norm_smul, Real.norm_eq_abs]
        exact add_le_add (mul_le_mul_of_nonneg_left (hBound k le_rfl) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hBound 0 (Nat.zero_le _)) (abs_nonneg _))
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hBound (i + 1) (Finset.mem_range.mp hi)) (abs_nonneg _)
    _ = _ := by rw [add_mul, add_mul, Finset.sum_mul]

/-- On a reversible grid, the sum of weighted observable increments is
controlled by the forward and backward martingale sums and the prediction
error multiplied by the variation of the weights. -/
theorem norm_weighted_reversible_grid_le (a : ℕ → ℝ) (f prediction : ℕ → E) (k : ℕ)
    {B : ℝ} (hError : ∀ i ≤ k, ‖prediction i - f i‖ ≤ B) :
    ‖∑ i ∈ Finset.range k, a i • (f (i + 1) - f i)‖ ≤
      (‖∑ i ∈ Finset.range k, a i • (f (i + 1) - prediction i)‖ +
       ‖∑ i ∈ Finset.range k, a i • (f i - prediction (i + 1))‖ +
       (|a k| + |a 0| + ∑ i ∈ Finset.range k, |a i - a (i + 1)|) * B) / 2 := by
  let forward := ∑ i ∈ Finset.range k, a i • (f (i + 1) - prediction i)
  let backward := ∑ i ∈ Finset.range k, a i • (f i - prediction (i + 1))
  let error := ∑ i ∈ Finset.range k, a i •
    ((prediction (i + 1) - f (i + 1)) - (prediction i - f i))
  have hSum : (∑ i ∈ Finset.range k, a i • (f (i + 1) - f i)) =
      (1 / 2 : ℝ) • (forward - backward - error) := by
    dsimp [forward, backward, error]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hTerm :
        (f (i + 1) - prediction i) - (f i - prediction (i + 1)) -
          ((prediction (i + 1) - f (i + 1)) - (prediction i - f i)) =
        (f (i + 1) - f i) + (f (i + 1) - f i) := by abel
    rw [← smul_sub, ← smul_sub, hTerm, ← two_smul ℝ, smul_smul, smul_smul]
    congr 1
    ring
  have hErrorSum : ‖error‖ ≤ (|a k| + |a 0| + ∑ i ∈ Finset.range k, |a i - a (i + 1)|) * B :=
    norm_weighted_increment_sum_le a (fun i ↦ prediction i - f i) k hError
  rw [hSum, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hNorm : ‖forward - backward - error‖ ≤ ‖forward‖ + ‖backward‖ +
      (|a k| + |a 0| + ∑ i ∈ Finset.range k, |a i - a (i + 1)|) * B :=
    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) hErrorSum)
  change (1 / 2 : ℝ) * ‖forward - backward - error‖ ≤
    (‖forward‖ + ‖backward‖ + (|a k| + |a 0| + ∑ i ∈ Finset.range k, |a i - a (i + 1)|) * B) / 2
  linarith

end DiscreteQuadrature

section Interpolation

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] (P : Measure Ω) [IsFiniteMeasure P]

omit [InnerProductSpace ℝ H] [IsFiniteMeasure P] in
/-- Cauchy–Schwarz interpolates the fourth moment between the second and
sixth moments. -/
theorem integral_norm_fourth_le_sqrt_second_mul_sixth {Z : Ω → H}
    (hTwo : MemLp Z 2 P) (hSix : Integrable (fun ω ↦ ‖Z ω‖ ^ 6) P) :
    (∫ ω, ‖Z ω‖ ^ 4 ∂P) ≤
      Real.sqrt (∫ ω, ‖Z ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖Z ω‖ ^ 6 ∂P) := by
  have hMeas := hTwo.aestronglyMeasurable
  have hCube : MemLp (fun ω ↦ ‖Z ω‖ ^ 3) 2 P := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    simpa only [← pow_mul] using hSix
  have hSchwarz := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all P fun ω ↦ norm_nonneg (Z ω)) (ae_of_all P fun ω ↦ pow_nonneg (norm_nonneg (Z ω)) 3)
    (by simpa using hTwo.norm) (by simpa using hCube)
  simp only [← pow_succ' _ 3, Real.rpow_two, ← pow_mul, ← Real.sqrt_eq_rpow] at hSchwarz
  exact hSchwarz

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- A continuous `L²` process with a common law of finite sixth moment on a
closed time interval has a continuous `L⁴` representative on that interval. -/
theorem exists_continuous_lpFour_of_stationary_lpTwo
    (Y : ℝ → Lp H 2 P) (hY : Continuous Y) {T : ℝ} (hT : 0 ≤ T)
    (π : Measure H) (hStationary : ∀ t ∈ Set.Icc 0 T, P.map (Y t) = π)
    (hSix : MemLp (id : H → H) 6 π) :
    ∃ Z : ℝ → Lp H 4 P, Continuous Z ∧ ∀ t ∈ Set.Icc 0 T, (Z t : Ω → H) =ᵐ[P] Y t := by
  let clamp : ℝ → ℝ := fun t ↦ min T (max 0 t)
  have hClamp (t : ℝ) : clamp t ∈ Set.Icc 0 T := ⟨le_min hT (le_max_left _ _), min_le_left _ _⟩
  let X (t : ℝ) : Lp H 2 P := Y (clamp t)
  have hXContinuous : Continuous X := hY.comp (by fun_prop : Continuous clamp)
  have hXMeas (t : ℝ) : AEMeasurable (X t) P := (Lp.aestronglyMeasurable (X t)).aemeasurable
  have hXLaw (t : ℝ) : P.map (X t) = π := hStationary _ (hClamp t)
  have hXSix (t : ℝ) : MemLp (X t) 6 P := by
    have hMap : MemLp (id : H → H) 6 (P.map (X t)) := hXLaw t ▸ hSix
    exact hMap.comp_of_map (hXMeas t)
  have hXFour (t : ℝ) : MemLp (X t) 4 P := (hXSix t).mono_exponent (by norm_num)
  let Z (t : ℝ) : Lp H 4 P := (hXFour t).toLp (X t)
  have hZCoe (t : ℝ) : (Z t : Ω → H) =ᵐ[P] X t := MemLp.coeFn_toLp (hXFour t)
  let M := ∫ x : H, ‖x‖ ^ 6 ∂π
  have hInt (t : ℝ) : (∫ ω, ‖X t ω‖ ^ 6 ∂P) = M := by
    have hMeas : AEStronglyMeasurable (fun x : H ↦ ‖x‖ ^ 6) (P.map (X t)) := by fun_prop
    calc
      _ = ∫ x, ‖x‖ ^ 6 ∂P.map (X t) := (integral_map (hXMeas t) hMeas).symm
      _ = M := by rw [hXLaw]
  have hUniformSix (s t : ℝ) : (∫ ω, ‖X s ω - X t ω‖ ^ 6 ∂P) ≤ 128 * M := by
    have hS := (hXSix s).integrable_norm_pow' (p := 6)
    have hK := (hXSix t).integrable_norm_pow' (p := 6)
    have hST := ((hXSix s).sub (hXSix t)).integrable_norm_pow' (p := 6)
    calc
      _ ≤ ∫ ω, 64 * (‖X s ω‖ ^ 6 + ‖X t ω‖ ^ 6) ∂P := by
        apply integral_mono hST ((hS.add hK).const_mul 64)
        intro ω
        let x := X s ω
        let y := X t ω
        change ‖x - y‖ ^ 6 ≤ 64 * (‖x‖ ^ 6 + ‖y‖ ^ 6)
        have hxy : ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ :=
          (norm_sub_le _ _).trans (by linarith [le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖])
        refine (pow_le_pow_left₀ (norm_nonneg _) hxy 6).trans ?_
        rw [mul_pow]
        rcases le_total ‖x‖ ‖y‖ with h | h
        · rw [max_eq_right h]
          nlinarith [pow_nonneg (norm_nonneg x) 6]
        · rw [max_eq_left h]
          nlinarith [pow_nonneg (norm_nonneg y) 6]
      _ = 128 * M := by rw [integral_const_mul, integral_add hS hK, hInt, hInt]; ring
  have hBound (s t : ℝ) : ‖Z s - Z t‖ ^ 2 ≤
      Real.sqrt (‖X s - X t‖ * Real.sqrt (128 * M)) := by
    have hZMoment : (∫ ω, ‖(Z s - Z t) ω‖ ^ 4 ∂P) = ∫ ω, ‖X s ω - X t ω‖ ^ 4 ∂P := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (Z s) (Z t), hZCoe s, hZCoe t] with ω hd hs ht
      rw [hd, Pi.sub_apply, hs, ht]
    have hXMoment : (∫ ω, ‖X s ω - X t ω‖ ^ 2 ∂P) = ‖X s - X t‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (X s) (X t)] with ω hω
      rw [hω, Pi.sub_apply, real_inner_self_eq_norm_sq]
    rw [lpFour_norm_sq_eq_sqrt_integral P, hZMoment]
    apply Real.sqrt_le_sqrt
    refine (integral_norm_fourth_le_sqrt_second_mul_sixth P
      ((Lp.memLp (X s)).sub (Lp.memLp (X t)))
      (((hXSix s).sub (hXSix t)).integrable_norm_pow' (p := 6))).trans ?_
    change Real.sqrt (∫ ω, ‖X s ω - X t ω‖ ^ 2 ∂P) *
      Real.sqrt (∫ ω, ‖X s ω - X t ω‖ ^ 6 ∂P) ≤ _
    rw [hXMoment, Real.sqrt_sq (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hUniformSix s t)) (norm_nonneg _)
  refine ⟨Z, continuous_iff_continuousAt.mpr (fun t ↦ ?_), fun t ht ↦ ?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hUpper (s : ℝ) : ‖Z s - Z t‖ ≤
        Real.sqrt (Real.sqrt (‖X s - X t‖ * Real.sqrt (128 * M))) :=
      Real.le_sqrt_of_sq_le (hBound s t)
    apply squeeze_zero (fun _ ↦ norm_nonneg _) hUpper
    have hc : Continuous (fun s : ℝ ↦
        Real.sqrt (Real.sqrt (‖X s - X t‖ * Real.sqrt (128 * M)))) := by fun_prop
    simpa only [sub_self, norm_zero, zero_mul, Real.sqrt_zero] using hc.tendsto t
  · simpa only [X, clamp, max_eq_right ht.1, min_eq_right ht.2] using hZCoe t

end Interpolation

section Quadrature

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  (P : Measure Ω) [IsFiniteMeasure P]

/-- Apply a Lipschitz drift to an `L⁴` random variable, allowing a nonzero
drift at the origin. -/
def lpFourDrift (g : H → H) {L : ℝ≥0} (hLip : LipschitzWith L g) (X : Lp H 4 P) :
    Lp H 4 P :=
  (centered_lipschitz hLip).compLp (by simp) X + Lp.const 4 P (g 0)

/-- The lifted `L⁴` drift represents pointwise application of the drift. -/
theorem lpFourDrift_coe (g : H → H) {L : ℝ≥0} (hLip : LipschitzWith L g)
    (X : Lp H 4 P) : lpFourDrift P g hLip X =ᵐ[P] fun ω ↦ g (X ω) := by
  unfold lpFourDrift
  filter_upwards [Lp.coeFn_add ((centered_lipschitz hLip).compLp (by simp) X)
      (Lp.const 4 P (g 0)), (centered_lipschitz hLip).coeFn_compLp (by simp) X,
    Lp.coeFn_const (μ := P) (p := 4) (c := g 0)] with ω hadd hcomp hconst
  simp only [hadd, hcomp, hconst, Function.comp_apply, Pi.add_apply, Function.const_apply]
  exact sub_add_cancel _ _

/-- A Lipschitz drift keeps its Lipschitz constant in `L⁴`. -/
theorem lpFourDrift_lipschitz (g : H → H) {L : ℝ≥0} (hLip : LipschitzWith L g) :
    LipschitzWith L (lpFourDrift P g hLip) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  simp only [lpFourDrift, dist_eq_norm, add_sub_add_right_eq_sub]
  exact (centered_lipschitz hLip).norm_compLp_sub_le (by simp) X Y

variable [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The nonexpansive convex gradient step is nonexpansive in `L⁴`. -/
theorem lpFour_convex_gradient_step_nonexpansive (U : H → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) {h : ℝ} (hh : 0 ≤ h)
    (hStep : (L : ℝ) * h ≤ 2) (X Y : Lp H 4 P) :
    ‖(X - h • lpFourDrift P (gradient U) hLip X) -
      (Y - h • lpFourDrift P (gradient U) hLip Y)‖ ≤ ‖X - Y‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub
      (X - h • lpFourDrift P (gradient U) hLip X)
      (Y - h • lpFourDrift P (gradient U) hLip Y),
    Lp.coeFn_sub X (h • lpFourDrift P (gradient U) hLip X),
    Lp.coeFn_sub Y (h • lpFourDrift P (gradient U) hLip Y),
    Lp.coeFn_smul h (lpFourDrift P (gradient U) hLip X),
    Lp.coeFn_smul h (lpFourDrift P (gradient U) hLip Y),
    lpFourDrift_coe P (gradient U) hLip X, lpFourDrift_coe P (gradient U) hLip Y,
    Lp.coeFn_sub X Y] with ω hSub hX hY hsX hsY hgX hgY hXY
  simp only [hSub, hX, hY, hsX, hsY, hgX, hgY, hXY, Pi.sub_apply, Pi.smul_apply]
  simpa only [malaProposal, smul_zero, add_zero] using
    convex_proposal_nonexpansive U L hconv hU hLip hh hStep (X ω) (Y ω) 0

/-- An order-step fourth-moment quadrature estimate on each prefix of a
finite comparison block propagates to the coupled Euler endpoint. -/
theorem lpFour_convex_stationary_quadrature_euler_le
    (U : H → ℝ) (L : ℝ≥0) (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U))
    (X : ℕ → Lp H 4 P) (Y : ℕ → ℝ → Lp H 4 P) (noise : ℕ → Lp H 4 P) (k : ℕ)
    {h budget : ℝ} (hh : 0 ≤ h) (hStep : (L : ℝ) * h ≤ 2)
    (hInitial : X 0 = Y 0 0) (hYContinuous : ∀ j < k, Continuous (Y j))
    (hEuler : ∀ j < k,
      X (j + 1) = X j - h • lpFourDrift P (gradient U) hLip (X j) + noise j)
    (hDiffusion : ∀ j < k, Y (j + 1) 0 = Y j 0 -
      (∫ s in 0..h, lpFourDrift P (gradient U) hLip (Y j s)) + noise j)
    (hQuadrature : ∀ j ≤ k, ‖∑ i ∈ Finset.range j, ∫ s in 0..h,
      lpFourDrift P (gradient U) hLip (Y i s) - lpFourDrift P (gradient U) hLip (Y i 0)‖
        ≤ budget) :
    ‖X k - Y k 0‖ ≤ (1 + (L : ℝ) * (k * h)) * budget := by
  let g := lpFourDrift P (gradient U) hLip
  let increment (j : ℕ) := ∫ s in 0..h, g (Y j s) - g (Y j 0)
  let R (j : ℕ) := ∑ i ∈ Finset.range j, increment i
  refine convex_quadrature_grid_error_le g (lpFourDrift_lipschitz P (gradient U) hLip)
    X (fun j ↦ Y j 0) R k hh
    (lpFour_convex_gradient_step_nonexpansive P U L hconv hU hLip hh hStep)
    hInitial (by simp [R]) hQuadrature ?_
  intro j hj
  have hIntegral : increment j = (∫ s in 0..h, g (Y j s)) - h • g (Y j 0) := by
    have hIntegrable : IntervalIntegrable (fun s ↦ g (Y j s)) volume 0 h :=
      ((lpFourDrift_lipschitz P (gradient U) hLip).continuous.comp
        (hYContinuous j hj)).intervalIntegrable 0 h
    dsimp [increment]
    rw [intervalIntegral.integral_sub hIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero]
  have hR : R (j + 1) - R j = increment j := by simp [R, Finset.sum_range_succ]
  rw [hEuler j hj, hDiffusion j hj, hR, hIntegral]
  dsimp [g]
  abel

end Quadrature

section LiftIntegral

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  (P : Measure Ω) [IsProbabilityMeasure P]

/-- On a probability space, the inclusion from `L⁴` to `L²` is a
continuous linear contraction. -/
def lpFourToTwo : Lp H 4 P →L[ℝ] Lp H 2 P := by
  let hMem (X : Lp H 4 P) : MemLp X 2 P := (Lp.memLp X).mono_exponent (by norm_num)
  let e (X : Lp H 4 P) := (hMem X).toLp X
  have hCoe (X : Lp H 4 P) : e X =ᵐ[P] X := MemLp.coeFn_toLp (hMem X)
  refine LinearMap.mkContinuous
    { toFun := e
      map_add' := ?_
      map_smul' := ?_ } 1 ?_
  · intro X Y
    apply Lp.ext
    filter_upwards [hCoe (X + Y), hCoe X, hCoe Y, Lp.coeFn_add (e X) (e Y), Lp.coeFn_add X Y]
      with ω ha hx hy he hxy
    rw [ha, he, hxy, Pi.add_apply, Pi.add_apply, hx, hy]
  · intro c X
    change e (c • X) = c • e X
    apply Lp.ext
    filter_upwards [hCoe (c • X), hCoe X, Lp.coeFn_smul c (e X), Lp.coeFn_smul c X]
      with ω hC hx hSm hSX
    rw [hC, hSm, hSX, Pi.smul_apply, Pi.smul_apply, hx]
  · intro X
    change ‖e X‖ ≤ 1 * ‖X‖
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top X)
    simpa only [measure_univ, ENNReal.one_rpow, mul_one] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := 4)
        (by norm_num) (Lp.aestronglyMeasurable X)

/-- Passing from `L⁴` to `L²` preserves the random variable. -/
theorem lpFourToTwo_coe (X : Lp H 4 P) : lpFourToTwo P X =ᵐ[P] X :=
  MemLp.coeFn_toLp ((Lp.memLp X).mono_exponent (by norm_num))

/-- The inclusion identifies two `L⁴` random variables only if they are equal. -/
theorem lpFourToTwo_injective : Function.Injective (lpFourToTwo P (H := H)) := by
  intro X Y hXY
  apply Lp.ext
  exact (lpFourToTwo_coe P X).symm.trans (hXY ▸ lpFourToTwo_coe P Y)

/-- The drift applied in `L⁴`, then included into `L²`, is the same drift as
the one applied directly in `L²`. -/
theorem lpFourToTwo_drift (g : H → H) {L : ℝ≥0} (hLip : LipschitzWith L g) (X : Lp H 4 P) :
    lpFourToTwo P (lpFourDrift P g hLip X) = lpDrift P g hLip (lpFourToTwo P X) := by
  apply Lp.ext
  filter_upwards [lpFourToTwo_coe P (lpFourDrift P g hLip X), lpFourToTwo_coe P X,
    lpFourDrift_coe P g hLip X, lpDrift_coe P g hLip (lpFourToTwo P X)] with ω ha hx hg h₂
  rw [ha, hg, h₂, hx]

variable [CompleteSpace H]

/-- If a higher-moment representative has the same values as a solution
and the same forcing on a segment, its Bochner integral equation lifts to
`L⁴`. -/
theorem lpFour_integral_segment_eq_of_lpTwo (g : H → H) {L : ℝ≥0} (hLip : LipschitzWith L g)
    (X : ℝ → Lp H 4 P) (Y : ℝ → Lp H 2 P) (hX : Continuous X)
    {a b : ℝ} (hab : a ≤ b) (N : Lp H 4 P) (N₂ : Lp H 2 P)
    (hMatch : ∀ t ∈ Set.Icc a b, (X t : Ω → H) =ᵐ[P] Y t)
    (hForcing : (N : Ω → H) =ᵐ[P] N₂)
    (hEq : Y b = Y a - (∫ t in a..b, lpDrift P g hLip (Y t)) + N₂) :
    X b = X a - (∫ t in a..b, lpFourDrift P g hLip (X t)) + N := by
  have hAgree (t : ℝ) (ht : t ∈ Set.Icc a b) : lpFourToTwo P (X t) = Y t :=
    Lp.ext ((lpFourToTwo_coe P (X t)).trans (hMatch t ht))
  have hN : lpFourToTwo P N = N₂ := Lp.ext ((lpFourToTwo_coe P N).trans hForcing)
  have hInt : lpFourToTwo P (∫ t in a..b, lpFourDrift P g hLip (X t)) =
      ∫ t in a..b, lpDrift P g hLip (Y t) := by
    have hContinuous := (lpFourDrift_lipschitz P g hLip).continuous.comp hX
    have hComm := (lpFourToTwo P).intervalIntegral_comp_comm (μ := volume)
      (hContinuous.intervalIntegrable a b)
    simp only [Function.comp_apply] at hComm
    rw [← hComm]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hab]
    intro t ht
    change lpFourToTwo P (lpFourDrift P g hLip (X t)) = lpDrift P g hLip (Y t)
    rw [lpFourToTwo_drift, hAgree t ht]
  apply lpFourToTwo_injective P
  rw [map_add, map_sub, hInt, hN, hAgree a ⟨le_rfl, hab⟩, hAgree b ⟨hab, le_rfl⟩]
  exact hEq

end LiftIntegral

section CanonicalBlock

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] (P : Measure Ω) [IsProbabilityMeasure P]

/-- The stationary quadrature bound controls the fourth-moment distance
on the original probability space and retains the Euler path as a function
of the initial point and the Gaussian increments. -/
theorem convex_ula_block_path_of_fourth_quadrature
    (U : H → ℝ) (L : ℝ≥0) (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U))
    (Y : ℕ → ℝ → Lp H 4 P) (W : ℕ → Lp H 4 P) (k : ℕ)
    {h D : ℝ} (hh : 0 ≤ h) (hD : 0 ≤ D)
    (hStep : (L : ℝ) * h ≤ 2) (hTime : (k : ℝ) * h ≤ 2)
    (hYContinuous : ∀ j < k, Continuous (Y j))
    (hDiffusion : ∀ j < k, Y (j + 1) 0 = Y j 0 -
      (∫ s in 0..h, lpFourDrift P (gradient U) hLip (Y j s)) + Real.sqrt (2 * h) • W j)
    (hQuadrature : ∀ j ≤ k, ‖∑ i ∈ Finset.range j, ∫ s in 0..h,
      lpFourDrift P (gradient U) hLip (Y i s) - lpFourDrift P (gradient U) hLip (Y i 0)‖
        ≤ D * h)
    : ∃ X : ℕ → Lp H 4 P,
      (∀ n : ℕ, X n =ᵐ[P] fun ω ↦ noiseDrivenChain (Hilbert.pointwiseUpdate U h)
        (Y 0 0 ω) (fun j ↦ W j ω) n) ∧
      eLpNorm (fun ω ↦ X k ω - Y k 0 ω) 4 P ≤ ENNReal.ofReal (((1 + 2 * (L : ℝ)) * D) * h) := by
  let X : ℕ → Lp H 4 P := Nat.rec (Y 0 0) fun j x ↦
    x - h • lpFourDrift P (gradient U) hLip x + Real.sqrt (2 * h) • W j
  have hPointwise (n : ℕ) : X n =ᵐ[P] fun ω ↦
      noiseDrivenChain (Hilbert.pointwiseUpdate U h) (Y 0 0 ω) (fun j ↦ W j ω) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (X n - h • lpFourDrift P (gradient U) hLip (X n) +
        Real.sqrt (2 * h) • W n : Lp H 4 P) =ᵐ[P] _
      filter_upwards [ih, lpFourDrift_coe P (gradient U) hLip (X n),
        Lp.coeFn_add (X n - h • lpFourDrift P (gradient U) hLip (X n))
          (Real.sqrt (2 * h) • W n), Lp.coeFn_sub (X n) (h • lpFourDrift P (gradient U) hLip (X n)),
        Lp.coeFn_smul h (lpFourDrift P (gradient U) hLip (X n)),
        Lp.coeFn_smul (Real.sqrt (2 * h)) (W n)] with ω hi hg hAdd hSub hsG hsW
      simp only [hAdd, hSub, hsG, hsW, hg, hi, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        noiseDrivenChain_succ, Hilbert.pointwiseUpdate]
  have hFourthNorm : ‖X k - Y k 0‖ ≤ ((1 + 2 * (L : ℝ)) * D) * h := by
    calc
      _ ≤ (1 + (L : ℝ) * (k * h)) * (D * h) :=
        lpFour_convex_stationary_quadrature_euler_le P U L hconv hU hLip X Y
          (fun j ↦ Real.sqrt (2 * h) • W j) k hh hStep rfl hYContinuous
          (fun _ _ ↦ rfl) hDiffusion hQuadrature
      _ ≤ (1 + 2 * (L : ℝ)) * (D * h) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hD hh)
        have hScale := mul_le_mul_of_nonneg_left hTime L.coe_nonneg
        linarith
      _ = _ := by ring
  have hFourth : eLpNorm (fun ω ↦ X k ω - Y k 0 ω) 4 P ≤
      ENNReal.ofReal (((1 + 2 * (L : ℝ)) * D) * h) := by
    have heq : ((X k - Y k 0 : Lp H 4 P) : Ω → H) =ᵐ[P] fun ω ↦ X k ω - Y k 0 ω :=
      Lp.coeFn_sub (X k) (Y k 0)
    rw [eLpNorm_congr_ae heq.symm, ← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hFourthNorm
  exact ⟨X, hPointwise, hFourth⟩

/-- Fourth-moment quadrature on a stationary block, together with the two
position-weight moments, gives a weighted coupling of the actual ULA block
endpoint and the stationary target. -/
theorem convex_ula_weighted_block_defect_of_fourth_quadrature
    (U : H → ℝ) (L : ℝ≥0) (hconv : ConvexOn ℝ Set.univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U))
    (Y : ℕ → ℝ → Lp H 4 P) (W : ℕ → Lp H 4 P) (k : ℕ)
    {h D M : ℝ} (hh : 0 ≤ h) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hStep : (L : ℝ) * h ≤ 2) (hTime : (k : ℝ) * h ≤ 2)
    (hYContinuous : ∀ j < k, Continuous (Y j))
    (hDiffusion : ∀ j < k, Y (j + 1) 0 = Y j 0 -
      (∫ s in 0..h, lpFourDrift P (gradient U) hLip (Y j s)) + Real.sqrt (2 * h) • W j)
    (hQuadrature : ∀ j ≤ k, ‖∑ i ∈ Finset.range j, ∫ s in 0..h,
      lpFourDrift P (gradient U) hLip (Y i s) - lpFourDrift P (gradient U) hLip (Y i 0)‖
        ≤ D * h)
    (hIndependent : IndepFun (Y 0 0) (fun ω j ↦ W j ω) P)
    (hInnovations : iIndepFun (fun j ω ↦ W j ω) P)
    (hGaussian : ∀ j, P.map (W j) = stdGaussian H)
    (π : Measure H) (hInitial : P.map (Y 0 0) = π) (hStationary : P.map (Y k 0) = π)
    (w : H → ℝ) (hw : Measurable w)
    (hTargetWeight : eLpNorm w 2 π ≤ ENNReal.ofReal M)
    (hEulerWeight : eLpNorm w 2 ((ulaLawStep U h)^[k] π) ≤ ENNReal.ofReal M) :
    ∃ γ : Coupling ((ulaLawStep U h)^[k] π) π,
      (∫⁻ p : H × H, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 * ((w p.1 + w p.2) / 2))
          ∂γ.joint) ≤ ENNReal.ofReal ((((1 + 2 * (L : ℝ)) * D) * h) ^ 2 * M) := by
  obtain ⟨X, hPointwise, hFourth⟩ := convex_ula_block_path_of_fourth_quadrature
    P U L hconv hU hLip Y W k hh hD hStep hTime hYContinuous hDiffusion hQuadrature
  have hLaw (n : ℕ) : P.map (X n) = (ulaLawStep U h)^[n] π := by
    rw [Measure.map_congr (hPointwise n), noiseDrivenChain_law_eq_markovLaws P
      (Hilbert.pointwiseUpdate U h) (Hilbert.pointwiseUpdate_measurable U h L hLip)
      (Y 0 0) (fun j ω ↦ W j ω) (Lp.aestronglyMeasurable (Y 0 0)).aemeasurable
      (fun j ↦ (Lp.aestronglyMeasurable (W j)).aemeasurable)
      hIndependent hInnovations (stdGaussian H) hGaussian n, hInitial]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [markovLaws, ih, Function.iterate_succ_apply']
      rfl
  have hXm : AEMeasurable (X k) P := (Lp.aestronglyMeasurable (X k)).aemeasurable
  have hYm : AEMeasurable (Y k 0) P := (Lp.aestronglyMeasurable (Y k 0)).aemeasurable
  have hWX : eLpNorm (w ∘ X k) 2 P ≤ ENNReal.ofReal M := by
    rw [← eLpNorm_map_measure hw.aestronglyMeasurable hXm, hLaw]
    exact hEulerWeight
  have hWY : eLpNorm (w ∘ Y k 0) 2 P ≤ ENNReal.ofReal M := by
    rw [← eLpNorm_map_measure hw.aestronglyMeasurable hYm, hStationary]
    exact hTargetWeight
  suffices ∃ γ : Coupling (P.map (X k)) (P.map (Y k 0)),
      (∫⁻ p : H × H, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 * ((w p.1 + w p.2) / 2))
          ∂γ.joint) ≤ ENNReal.ofReal ((((1 + 2 * (L : ℝ)) * D) * h) ^ 2 * M) by
    rwa [hLaw, hStationary] at this
  exact ⟨aeRandomVariableCoupling P (X k) (Y k 0) hXm hYm,
    convex_weighted_endpoint_cost_le P (X k) (Y k 0) w hXm hYm hw
      (by positivity) hh hM hFourth hWX hWY⟩

end CanonicalBlock

end ULA.Convex
