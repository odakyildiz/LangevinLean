import UnadjustedLangevin.Convex.ColdIsotropicCount
import UnadjustedLangevin.Convex.ColdIsotropicTail
import UnadjustedLangevin.Convex.ColdBudget

set_option linter.style.header false

/-! # Fixed targets and variation across the full A1 class

A1 imposes no quantitative scale or initialization condition. For each target the least
count is finite and has the same accuracy order. Already in a single positive dimension
the possible leading coefficients fill the entire positive half-line.
-/

noncomputable section

open MeasureTheory Filter Set Asymptotics
open scoped ENNReal NNReal Topology

namespace ULA.Convex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Convexity, differentiability with globally Lipschitz gradient and finite partition.
The Lipschitz constant is existential and no bound on the partition is required. -/
def A1 (U : E → ℝ) : Prop :=
  ConvexOn ℝ univ U ∧ Differentiable ℝ U ∧
    (∃ L : ℝ≥0, 0 < (L : ℝ) ∧ LipschitzWith L (gradient U)) ∧ gibbsPartition U ≠ ⊤

variable [NeZero d]

/-- Matching accuracy and budget bounds with all target and start dependencies
outside the quantifiers over accuracy and budget. -/
theorem A1.cold_matching {U : E → ℝ} (h : A1 U) (x : E) :
    (∀ ε : ℝ, 0 < ε → IsLeast (coldUlaCounts U x ε) (coldUlaOptimalCount U x ε)) ∧
    (fun ε ↦ (coldUlaOptimalCount U x ε : ℝ)) =Θ[𝓝[>] 0] (fun ε ↦ Real.log (1 / ε) / ε) ∧
    ∃ c C r H : ℝ, 0 < c ∧ 0 < C ∧ 0 < r ∧ 0 < H ∧ ∀ N : ℕ,
      let q := Real.log ((N : ℝ) + 2) / ((N : ℝ) + 1)
      let step := min H (q / r)
      0 < step ∧ ENNReal.ofReal (c * q) ≤ coldUlaOptimalError U x N ∧
        coldUlaOptimalError U x N ≤ coldUlaTailError U x step N ∧
        coldUlaTailError U x step N ≤ ENNReal.ofReal (C * q) := by
  obtain ⟨hconv, hU, ⟨L, hL, hLip⟩, hZ⟩ := h
  exact ⟨fun _ he ↦ coldUlaOptimalCount_isLeast d U L hL hconv hU hLip hZ x he,
    convex_gibbs_ula_cold_isTheta d U L hL hconv hU hLip hZ x,
    convex_gibbs_ula_cold_budget U L hL hconv hU hLip hZ x⟩

/-- Existence of a leading coefficient is a separate assertion from a two-sided
order bound. When this limit exists under A1, it must be strictly positive. -/
def HasColdCoefficient (U : E → ℝ) (x : E) (a : ℝ) : Prop :=
  Tendsto (fun ε : ℝ ↦ ε * (coldUlaOptimalCount U x ε : ℝ) / Real.log (1 / ε))
    (𝓝[>] 0) (𝓝 a)

theorem A1.cold_coefficient_pos {U : E → ℝ} (h : A1 U) (x : E) {a : ℝ}
    (ha : HasColdCoefficient U x a) : 0 < a := by
  obtain ⟨hconv, hU, ⟨L, hL, hLip⟩, hZ⟩ := h
  obtain ⟨c, _, ε₀, hc, _, h₀, _, hl⟩ :=
    convex_gibbs_ula_cold_matching d U L hL hconv hU hLip hZ x
  refine hc.trans_le (ge_of_tendsto ha ?_)
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hid.eventually_le_const h₀,
    hid.eventually_lt_const zero_lt_one] with ε he he₀ he₁
  have hp : 0 < ε := he
  obtain ⟨N, hN, hlow, _⟩ := hl ε hp he₀
  have heq := (coldUlaOptimalCount_isLeast d U L hL hconv hU hLip hZ x hp).unique hN
  have hlog := Real.log_pos ((one_lt_div hp).mpr he₁)
  rw [heq, le_div_iff₀ hlog]
  linarith only [(div_le_iff₀ hp).mp hlow, hc]

/-- Choose the precision to realize a specified root mean square radius. -/
theorem cold_precision_for_radius (d : ℕ) [NeZero d] {b : ℝ} (hb : 0 < b) :
    ∃ α : ℝ, 0 < α ∧ Real.sqrt (d : ℝ) / Real.sqrt α = b ∧
      (Real.sqrt (d : ℝ) ≤ b → α ≤ 1) := by
  have hd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos _))
  refine ⟨(Real.sqrt (d : ℝ) / b) ^ 2, by positivity, ?_, ?_⟩
  · rw [Real.sqrt_sq (by positivity)]
    field_simp
  · intro h
    exact pow_le_one₀ (by positivity) ((div_le_one hb).mpr h)

private theorem normalized_sphere (x c : E) {b : ℝ} (hb : 0 < b) :
    ∃ (α : ℝ) (U : E → ℝ), 0 < α ∧ Real.sqrt (d : ℝ) / Real.sqrt α = b ∧
      A1 U ∧ gibbsPartition U = 1 ∧ IsMinOn U univ c ∧
      (Real.sqrt (d : ℝ) ≤ b → LipschitzWith 1 (gradient U)) ∧
      ∀ ε : ℝ, 0 < ε → coldUlaOptimalCount U x ε =
        coldUlaOptimalCount (displacedFlatPotential α (x - c)) 0 ε := by
  obtain ⟨α, hα, heq, hcap⟩ := cold_precision_for_radius d hb
  let L : ℝ≥0 := ⟨α, hα.le⟩
  let U := displacedFlatPotential α c
  obtain ⟨hconv, hU, hLip, hZ, hmin, _⟩ := displaced_flat_data_of_le (L := L) hα le_rfl c
  obtain ⟨V, hz, hv, hd, hg, _, _, hcount, hm⟩ :=
    convex_gibbs_ula_cold_normalization d U hconv hU hZ
  refine ⟨α, V, hα, heq, ⟨hv, hd, ⟨L, hα, hg.symm ▸ hLip⟩, by simp [hz]⟩,
    hz, (hm c).mpr hmin, ?_, ?_⟩
  · intro h
    rw [hg]
    exact hLip.weaken (show L ≤ 1 by exact_mod_cast hcap h)
  · intro ε he
    have hsets : coldUlaCounts U x ε = coldUlaCounts (displacedFlatPotential α (x - c)) 0 ε := by
      ext M
      unfold U
      refine (displaced_flat_count_iff c x hα he M).trans ?_
      simpa only [zero_sub, norm_neg] using (displaced_flat_count_iff (x - c) 0 hα he M).symm
    rw [hcount, coldUlaOptimalCount, coldUlaOptimalCount, hsets]

/-- Arbitrary positive coefficients occur even with a prescribed start, a common
center at unit distance, and partition exactly one. For a ≥ √d/4 the same witnesses
all obey the unit Lipschitz ceiling. -/
theorem cold_realize_coefficient (x c : E) (hc : ‖x - c‖ = 1) {a : ℝ} (ha : 0 < a) :
    ∃ U : E → ℝ, A1 U ∧ gibbsPartition U = 1 ∧ IsMinOn U univ c ∧
      (Real.sqrt (d : ℝ) / 4 ≤ a → LipschitzWith 1 (gradient U)) ∧
      HasColdCoefficient U x a := by
  obtain ⟨α, U, hα, heq, hU, hZ, hmin, hcap, hcount⟩ :=
    normalized_sphere x c (show 0 < 4 * a by positivity)
  refine ⟨U, hU, hZ, hmin, fun h ↦ hcap (by linarith), ?_⟩
  have hl := coldIsotropic_limit hα (x - c) hc
  rw [heq, show 4 * a / 4 = a by ring] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  rw [hcount ε he]

/-- The target is chosen *before* the tolerance. One unit-smooth, unit-partition
target at unit displacement exceeds any prescribed multiple of the accuracy rate,
simultaneously over the entire interval (0,1]. -/
theorem cold_A1_arbitrary_prefactor (x c : E) (hc : ‖x - c‖ = 1) (K : ℝ) (hK : 0 ≤ K) :
    ∃ U : E → ℝ, A1 U ∧ gibbsPartition U = 1 ∧ IsMinOn U univ c ∧
      LipschitzWith 1 (gradient U) ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        K * (1 + Real.log (1 / ε)) / ε < (coldUlaOptimalCount U x ε : ℝ) := by
  let b := Real.sqrt (d : ℝ) + 16 * (K + 1)
  have hb : 16 ≤ b := by unfold b; linarith [Real.sqrt_nonneg (d : ℝ)]
  have hk : 16 * K < b := by unfold b; linarith [Real.sqrt_nonneg (d : ℝ)]
  obtain ⟨α, U, hα, heq, hU, hZ, hmin, hcap, hcount⟩ :=
    normalized_sphere x c (by linarith : 0 < b)
  refine ⟨U, hU, hZ, hmin, hcap (le_add_of_nonneg_right (by positivity)), ?_⟩
  intro ε he he₁
  rw [hcount ε he, div_lt_iff₀ he]
  have hsmall : 8 * ε ≤ 1 / 2 * (Real.sqrt (d : ℝ) / Real.sqrt α) := by
    rw [heq]
    linarith only [hb, he₁]
  have hlo := (coldIsotropic_joint hα (x - c) hc he he₁ (by norm_num : (0:ℝ) < 1 / 2)
    (by norm_num) hsmall).1
  rw [heq] at hlo
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div he).mpr he₁)
  have hp : 0 < b := by linarith
  have ht : 1 + Real.log (1 / ε) ≤ 2 * (coldIsotropicTime b ε - Real.log 2) := by
    have h1 : Real.exp 1 ≤ b / 4 := by linarith only [hb, Real.exp_one_lt_three]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rw [Real.log_exp, Real.log_div hp.ne' (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h2
    push_cast at h2
    have h3 : Real.log (b / ε) / 2 ≤ coldIsotropicTime b ε := le_max_right _ _
    rw [Real.log_div hp.ne' he.ne'] at h3
    rw [one_div, Real.log_inv]
    linarith only [h2, h3]
  linarith only [hlo, mul_le_mul_of_nonneg_right ht hp.le,
    mul_lt_mul_of_pos_right hk (show 0 < 1 + Real.log (1 / ε) by positivity)]

/-- At each fixed dimension and start, the set of finite leading coefficients
across the entire A1 class is exactly the open positive half-line. -/
theorem cold_A1_coefficients (x : E) :
    {a : ℝ | ∃ U : E → ℝ, A1 U ∧ HasColdCoefficient U x a} = Ioi 0 := by
  ext a
  constructor
  · rintro ⟨U, h, hl⟩
    exact h.cold_coefficient_pos x hl
  · intro ha
    let u : E := EuclideanSpace.single 0 (1 : ℝ)
    have hu : ‖u‖ = 1 := by
      simpa only [norm_one] using PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) (0 : Fin d) (1 : ℝ)
    obtain ⟨V, hv, _, _, _, hl⟩ := cold_realize_coefficient x (x - u)
      (by rw [sub_sub_cancel, hu]) (show 0 < a from ha)
    exact ⟨V, hv, hl⟩

end ULA.Convex
