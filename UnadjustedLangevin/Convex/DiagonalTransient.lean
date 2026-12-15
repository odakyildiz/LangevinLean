import UnadjustedLangevin.Convex.DiagonalTransientScalar
import UnadjustedLangevin.Convex.AsymptoticCountScalar

set_option linter.style.header false

/-! # Two-sided transient estimates for Gaussian ULA from any point -/

noncomputable section
open MeasureTheory Filter WassersteinMixing
open scoped ENNReal Topology RealInnerProductSpace

namespace ULA.Convex.Diagonal

variable {d : ℕ} {α : Fin d → ℝ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The upper prefactor includes both the displacement and twice the
target variance in each direction. -/
def transientRadius (α : Fin d → ℝ) (c x : E) :=
  Real.sqrt (∑ i, ((x i - c i) ^ 2 + 2 * (Real.sqrt (α i))⁻¹ ^ 2))

theorem transient_eq (ha : ∀ i, 0 < α i) (c x : E) {h : ℝ} (hh : 0 < h)
    (hs : ∀ i, α i * h < 2) (n : ℕ) :
    wasserstein2Real ((ulaLawStep (potential α c) h)^[n] (Measure.dirac x))
      (law c (stationaryScale α h)) =
        Real.sqrt (∑ i, transientCost (α i) (x i - c i) h n) := by
  rw [wasserstein2Real, iterate_law ha c x hh hs n,
    distance _ _ (fun i ↦ by unfold iterateScale stationaryScale; positivity)
      (fun i ↦ by unfold stationaryScale; positivity), ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (c i + (1 - α i * h) ^ n * (x i - c i) - c i) ^ 2 +
    (iterateScale α h n i - stationaryScale α h i) ^ 2 = _
  rw [add_sub_cancel_left]
  rfl

/-- The rate on each side is explicit for every step less than the inverse
of the largest eigenvalue. The rate loss tends to zero with the step size. -/
theorem transient_bounds (ha : ∀ i, 0 < α i) (c x : E) {h : ℝ} (hh : 0 < h)
    (hs : ∀ i, α i * h < 1) (i : Fin d) (hi : rate α c x = speed (α i) (x i - c i)) (n : ℕ) :
    let T := wasserstein2Real ((ulaLawStep (potential α c) h)^[n] (Measure.dirac x))
      (law c (stationaryScale α h))
    amplitude (α i) (x i - c i) * Real.exp (-(rate α c x / (1 - α i * h) * n * h)) ≤ T ∧
      T ≤ transientRadius α c x * Real.exp (-(rate α c x * n * h)) := by
  have he := transient_eq ha c x hh (fun j ↦ lt_trans (hs j) (by norm_num)) n
  have hcoord (j : Fin d) := transientCost_bounds (u := x j - c j) (r := rate α c x)
    (ha j) hh (hs j) (Finset.inf'_le (fun k ↦ speed (α k) (x k - c k))
      (Finset.mem_univ j)) n
  rw [he]
  constructor
  · apply Real.le_sqrt_of_sq_le
    have hl := (hcoord i).1
    rw [← hi] at hl
    exact hl.trans (Finset.single_le_sum (f := fun j ↦ transientCost (α j) (x j - c j) h n)
      (fun _ _ ↦ transientCost_nonneg _ _ _ _) (Finset.mem_univ i))
  · unfold transientRadius
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow, Real.sq_sqrt (by positivity), Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ (hcoord j).2

/-- A single prefactor works at all sufficiently small steps, for all n
including zero. The exponential rate on the upper side has no slack. -/
theorem transient_exponential (ha : ∀ i, 0 < α i) (c x : E) :
    ∃ K : ℝ, 0 < K ∧ ∀ ζ : ℝ, 0 < ζ → ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n : ℕ,
    let T := wasserstein2Real ((ulaLawStep (potential α c) h)^[n] (Measure.dirac x))
      (law c (stationaryScale α h))
    K⁻¹ * Real.exp (-((rate α c x + ζ) * n * h)) ≤ T ∧
      T ≤ K * Real.exp (-(rate α c x * n * h)) := by
  obtain ⟨i, hi⟩ := slowest α c x
  let a := amplitude (α i) (x i - c i)
  let K := max a⁻¹ (transientRadius α c x)
  have ha' : 0 < a := amplitude_pos (ha i) _
  have hK : 0 < K := (inv_pos.mpr ha').trans_le (le_max_left _ _)
  have hK' : K⁻¹ ≤ a := (inv_le_comm₀ hK ha').mpr (le_max_left _ _)
  refine ⟨K, hK, fun ζ hζ ↦ ?_⟩
  let r := rate α c x
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ j, α j * h < 1 := by
    apply eventually_all.mpr
    intro j
    filter_upwards [hid.eventually_lt_const (one_div_pos.mpr (ha j))] with h hu
    exact (lt_div_iff₀' (ha j)).mp hu
  have hlim : Tendsto (fun h : ℝ ↦ r / (1 - α i * h)) (𝓝[>] 0) (𝓝 r) := by
    have hc : ContinuousAt (fun h : ℝ ↦ r / (1 - α i * h)) 0 := by fun_prop (disch := simp)
    simpa only [Function.comp_def, mul_zero, sub_zero, div_one] using hc.tendsto.comp hid
  filter_upwards [self_mem_nhdsWithin, hs, hlim.eventually_le_const
    (show r < r + ζ by linarith only [hζ])] with h hh hstep hrate
  intro n
  have hh' : 0 < h := hh
  obtain ⟨hlo, hhi⟩ := transient_bounds ha c x hh' hstep i hi n
  have hle : r / (1 - α i * h) ≤ r + ζ := hrate
  refine ⟨le_trans ?_ hlo, hhi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.exp_pos _).le)⟩
  apply mul_le_mul hK' _ (Real.exp_pos _).le ha'.le
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) hh'.le))

end ULA.Convex.Diagonal

namespace ULA.Convex.Gaussian

open Diagonal

variable {d : ℕ} [NeZero d] {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The transient criterion holds for all symmetric positive definite precisions.
Its two exponential bounds here hold from time zero without an additive error. -/
theorem cold_transient (hs : H.IsSymmetric) (hp : ∀ z, z ≠ 0 → 0 < ⟪H z, z⟫) (c x : E) :
    ColdTransient (fun h n ↦ wasserstein2Real
      ((ulaLawStep (quadratic H c) h)^[n] (Measure.dirac x)) (stationary hs c h))
        (coldRate hs c x) := by
  let R := axes hs
  let U := potential (precision hs) (R c)
  have hA : A1 U := admissible (precision_pos hs hp) _
  obtain ⟨K, hK, h⟩ := transient_exponential (precision_pos hs hp) (R c) (R x)
  intro ζ hζ _
  refine ⟨K, 0, hK, le_rfl, ?_⟩
  filter_upwards [self_mem_nhdsWithin, h ζ hζ] with h₀ hh he
  intro n _
  have hp₀ : 0 < h₀ := hh
  have haz : 0 ≤ ζ * h₀ := by positivity
  have hu : quadratic H c = U ∘ R := quadratic_eq hs c
  rw [hu, rotate_iterate hA, stationary, show axes hs = R from rfl,
    wasserstein2Real_map_isometry]
  obtain ⟨h₁, h₂⟩ := he n
  refine ⟨(sub_le_self _ haz).trans h₁, h₂.trans ?_⟩
  refine le_trans ?_ (le_add_of_nonneg_right haz)
  apply mul_le_mul_of_nonneg_left _ hK.le
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_self _ hζ.le) (Nat.cast_nonneg _)) hp₀.le))

end ULA.Convex.Gaussian
