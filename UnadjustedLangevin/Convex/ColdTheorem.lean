import UnadjustedLangevin.Convex.ColdA1
import UnadjustedLangevin.Convex.ColdExplicit

set_option linter.style.header false

/-! # Two-sided bounds for fixed-step ULA under A1 -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ULA.Convex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Under A1 alone, the target supplies the Lipschitz bound and center.
The formula applies to every prescribed starting point. The height b and
bias share θ may be chosen separately for each starting point. -/
theorem A1.ula_explicit {U : E → ℝ} (h : A1 U) :
    ∃ (L : ℝ≥0) (c : E), 0 < (L : ℝ) ∧ LipschitzWith L (gradient U) ∧
      IsMinOn U univ c ∧ ∀ (x : E) (b θ : ℝ), 0 < b → 0 < θ → θ < 1 →
      let ε₀ := coldWindow d L (coldRadius U c)
      let lo := coldLowerFactor U L c x ε₀
      let hi := coldUpperFactor (sublevelData U L c b) c x ε₀ θ
      0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < lo ∧ 0 < hi ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        lo * (1 + Real.log (1 / ε)) / ε ≤ (coldUlaOptimalCount U x ε : ℝ) ∧
        (coldUlaOptimalCount U x ε : ℝ) ≤ hi * (1 + Real.log (1 / ε)) / ε := by
  obtain ⟨hconv, hU, ⟨L, hL, hLip⟩, hZ⟩ := h
  obtain ⟨c, hmin⟩ := convex_gibbs_exists_minimizer U hU.continuous hconv hZ
  have hm : IsMinOn U univ c := fun z _ ↦ hmin z
  exact ⟨L, c, hL, hLip, hm, convex_ula_cold_explicit U L hL hconv hU hLip hZ c hm⟩

/-- For a prescribed point, the stationary bias is linear in the step and the
persistent error also has an exponentially decaying transient. The least count
over all positive fixed steps is attained at every positive tolerance and has
order log(1/ε)/ε as ε decreases to zero. All constants may depend on U and x. -/
theorem A1.ula_bounds {U : E → ℝ} (h : A1 U) (x : E) :
    (∃ b B a₁ a₂ r₁ r₂ h₀ : ℝ,
      0 < b ∧ 0 < B ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < r₁ ∧ 0 < r₂ ∧ 0 < h₀ ∧
      ∀ s : ℝ, 0 < s → s ≤ h₀ → ∃ πs : ProbabilityMeasure E,
        ulaLawStep U s πs = πs ∧
        (∀ ν : ProbabilityMeasure E, ulaLawStep U s ν = ν → ν = πs) ∧
        ENNReal.ofReal (b * s) ≤ wasserstein2 πs (gibbsMeasure U) ∧
        wasserstein2 πs (gibbsMeasure U) ≤ ENNReal.ofReal (B * s) ∧
        ∀ N : ℕ,
          ENNReal.ofReal (a₁ * (s + Real.exp (-(r₁ * N * s)))) ≤ coldUlaTailError U x s N ∧
          coldUlaTailError U x s N ≤ ENNReal.ofReal (a₂ * (s + Real.exp (-(r₂ * N * s))))) ∧
    (∀ ε : ℝ, 0 < ε → IsLeast (coldUlaCounts U x ε) (coldUlaOptimalCount U x ε)) ∧
    ∃ c₁ c₂ ε₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        c₁ * (1 + Real.log (1 / ε)) / ε ≤ (coldUlaOptimalCount U x ε : ℝ) ∧
        (coldUlaOptimalCount U x ε : ℝ) ≤ c₂ * (1 + Real.log (1 / ε)) / ε := by
  obtain ⟨L, c, hL, hLip, hm, hexplicit⟩ := h.ula_explicit
  obtain ⟨hconv, hU, _, hZ⟩ := h
  have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hleast := fun (ε : ℝ) (he : 0 < ε) ↦
    coldUlaOptimalCount_isLeast d U L hL hconv hU hLip hZ x he
  refine ⟨?_, hleast, ?_⟩
  · let p := sublevelData U L c (d : ℝ)
    let A := rootMixStart p.a c x
    let r := rootMixRate p.a p.H
    have hctrl : RootControl U x A p.bias r p.H :=
      convex_ula_sublevel_control U L hL hconv hU hLip hZ c hm d hdpos x
    have hd : p.Valid U c := convex_ula_sublevel_data U L hL hconv hU hLip hZ c hm d hdpos
    obtain ⟨_, _, hH₁, _, _, _, hb, hbounds⟩ := hd
    obtain ⟨hA, hB, hr, hH, hup⟩ := hctrl
    obtain ⟨a₁, r₁, ha₁, hr₁, hlower⟩ := cold_tail_lower U L hL hconv hU hLip hZ x
    refine ⟨p.lower, p.bias, a₁, max A p.bias, r₁, r, p.H, hb, hB, ha₁,
      hA.trans_le (le_max_left _ _), hr₁, hr, hH, ?_⟩
    intro s hs hs₀
    obtain ⟨πs, hinv, huniq, hfin, hlo, hbias, _⟩ := hbounds s hs hs₀
    have heq := ENNReal.ofReal_toReal hfin
    refine ⟨πs, hinv, huniq, (ENNReal.ofReal_le_ofReal hlo).trans heq.le,
      heq.ge.trans (ENNReal.ofReal_le_ofReal hbias), fun N ↦
      ⟨hlower s hs (hs₀.trans hH₁) N, iSup₂_le fun n hn ↦ ?_⟩⟩
    refine (hup s hs hs₀ n).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_add, add_comm (_ * s)]
    exact add_le_add (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (neg_le_neg
      (by gcongr))) (Real.exp_nonneg _) (hA.trans_le (le_max_left _ _)).le)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le)
  · obtain ⟨he, he₁, hlo, hhi, hcount⟩ :=
      hexplicit x d (9 / 10) hdpos (by norm_num) (by norm_num)
    exact ⟨_, _, _, hlo, hhi, he, he₁, hcount⟩

end ULA.Convex
