import UnadjustedLangevin.Convex.RootSetup
import UnadjustedLangevin.Convex.PairIteration

set_option linter.style.header false

/-! # Iterating a weighted oscillation bound for ordinary ULA -/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace ULA.Convex

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private lemma root_project (U : E → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
    (h : ℝ) (k : ℕ) (f : E → ℝ) (hf : Measurable f) :
    let P := fun x ↦ ∫ z, f z ∂(ulaLawStep U h)^[k] (Measure.dirac x)
    Measurable P ∧ ∀ μ : Measure E, IsProbabilityMeasure μ →
      Integrable f ((ulaLawStep U h)^[k] μ) →
      Integrable P μ ∧ (∫ z, f z ∂(ulaLawStep U h)^[k] μ) = ∫ x, P x ∂μ := by
  intro P
  let F := fun p : E × (ℕ → E) ↦ synchronousPosition U h p.1 p.2 k
  have hm : Measurable F := synchronousPosition_measurable U L hLip h k
  have hP : P = fun x ↦ ∫ w, (f ∘ F) (x, w) ∂synchronousGaussian := by
    funext x
    have hx : Measurable (fun w ↦ synchronousPosition U h x w k) :=
      hm.comp (measurable_const.prodMk measurable_id)
    unfold P
    rw [← synchronousPosition_map_dirac U L hLip, integral_map hx.aemeasurable
      hf.aestronglyMeasurable]
    rfl
  rw [hP]
  constructor
  · apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact (hf.comp hm).stronglyMeasurable
  intro μ hμ hi
  rw [← synchronousPosition_map U L hLip] at hi ⊢
  have hiF : Integrable (f ∘ F) (μ.prod synchronousGaussian) :=
    (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mp hi
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  exact ⟨hiF.integral_prod_left, integral_prod _ hiF⟩

private lemma root_block_integrable (U : E → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
    (h : ℝ) (n : ℕ) (V : E → ℝ) (hV : Measurable V) (hpos : ∀ x, 0 ≤ V x)
    (hD : ∀ x, let μ := (ulaLawStep U h)^[n] (Measure.dirac x)
      Integrable V μ ∧ (∫ z, V z ∂μ) ≤ V x / 48 + 15 / 2)
    (μ : Measure E) [IsProbabilityMeasure μ] (hi : Integrable V μ) :
    Integrable V ((ulaLawStep U h)^[n] μ) := by
  let F := fun p : E × (ℕ → E) ↦ synchronousPosition U h p.1 p.2 n
  have hm : Measurable F := synchronousPosition_measurable U L hLip h n
  have hd (x : E) : Integrable (fun w ↦ V (F (x,w))) synchronousGaussian ∧
      (∫ w, V (F (x,w)) ∂synchronousGaussian) ≤ V x / 48 + 15 / 2 := by
    have hx : Measurable (fun w ↦ synchronousPosition U h x w n) :=
      hm.comp (measurable_const.prodMk measurable_id)
    have hd := hD x
    dsimp only at hd
    rw [← synchronousPosition_map_dirac U L hLip,
      integrable_map_measure hV.aestronglyMeasurable hx.aemeasurable,
      integral_map hx.aemeasurable hV.aestronglyMeasurable] at hd
    exact hd
  rw [← synchronousPosition_map U L hLip]
  apply (integrable_map_measure hV.aestronglyMeasurable hm.aemeasurable).mpr
  refine (integrable_prod_iff (hV.comp hm).aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun x ↦ (hd x).1), ?_⟩
  have hmeas : StronglyMeasurable (fun x ↦ ∫ w, ‖V (F (x,w))‖ ∂synchronousGaussian) := by
    apply StronglyMeasurable.integral_prod_right
    exact (hV.comp hm).norm.stronglyMeasurable
  apply ((hi.div_const 48).add (integrable_const (15 / 2 : ℝ))).mono' hmeas.aestronglyMeasurable
  refine ae_of_all _ (fun x ↦ ?_)
  change ‖∫ w, ‖V (F (x,w))‖ ∂synchronousGaussian‖ ≤ V x / 48 + 15 / 2
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp_rw [Real.norm_of_nonneg (hpos _)]
  exact (hd x).2

/-- Contraction of weighted oscillations over one block implies geometric decay
against the invariant law, with the initial weight entering only once. -/
theorem ula_root_iteration (U : E → ℝ) (L : ℝ≥0) (hLip : LipschitzWith L (gradient U))
    (c : E) (a h : ℝ) (n : ℕ) (ν : ProbabilityMeasure E)
    (hInv : ulaLawStep U h (ν : Measure E) = (ν : Measure E)) :
    let V := fun z ↦ harrisLyapunov a (z - c)
    let Q := fun x ↦ (ulaLawStep U h)^[n] (Measure.dirac x)
    Integrable V (ν : Measure E) → (∫ z, V z ∂(ν : Measure E)) ≤ 8 →
    (∀ x, Integrable V (Q x) ∧ (∫ z, V z ∂Q x) ≤ V x / 48 + 15 / 2) →
    (∀ f : E → ℝ, Measurable f →
      (∀ x y, f x - f y ≤ (1 + V x / 32) + (1 + V y / 32)) →
      ∀ x y, (∫ z, f z ∂Q x) - (∫ z, f z ∂Q y) ≤
        (3 / 4) * ((1 + V x / 32) + (1 + V y / 32))) →
    ∀ (j : ℕ) (x : E), let μ := (ulaLawStep U h)^[n * j] (Measure.dirac x)
      Integrable V μ ∧ ∀ f : E → ℝ, Measurable f → (∀ z, |f z| ≤ 1 + V z / 32) →
        (∫ z, f z ∂μ) - (∫ z, f z ∂(ν : Measure E)) ≤
          (3 / 4 : ℝ) ^ j * (2 + (V x + 8) / 32) := by
  intro V Q hν hν8 hD hosc j x
  let μ (i : ℕ) (z : E) := (ulaLawStep U h)^[n * i] (Measure.dirac z)
  have hV : Measurable V := by unfold V harrisLyapunov harrisRadius; fun_prop
  have hpos (y : E) : 0 ≤ V y := Real.exp_nonneg _
  have hprob (i : ℕ) (z : E) : IsProbabilityMeasure (μ i z) :=
    ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac z) _
  have hi (i : ℕ) (z : E) : Integrable V (μ i z) := by
    induction i with
    | zero =>
      unfold μ
      rw [Nat.mul_zero, Function.iterate_zero_apply]
      exact integrable_dirac (by simp)
    | succ i ih =>
      have := hprob i z
      unfold μ
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
      exact root_block_integrable U L hLip h n V hV hpos hD (μ i z) ih
  refine ⟨hi j x, ?_⟩
  intro f hf hb
  have hfi (ρ : Measure E) [IsProbabilityMeasure ρ] (hiρ : Integrable V ρ) :
      Integrable f ρ := by
    apply ((integrable_const (1 : ℝ)).add (hiρ.div_const 32)).mono' hf.aestronglyMeasurable
    exact ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hb z
  let P (i : ℕ) (z : E) := ∫ w, f w ∂μ i z
  have hPm (i : ℕ) : Measurable (P i) := (root_project U L hLip h (n * i) f hf).1
  have hstep (i : ℕ) (z : E) : P (i + 1) z = ∫ w, P i w ∂Q z := by
    have := hprob (i + 1) z
    have hint := hfi (μ (i + 1) z) (hi _ _)
    unfold μ at hint
    unfold P μ
    rw [Nat.mul_succ, Function.iterate_add_apply] at hint ⊢
    exact ((root_project U L hLip h (n * i) f hf).2 (Q z)
      (ulaLawStep_iterate_isProbability U L hLip h (Measure.dirac z) n) hint).2
  let q := (3 / 4 : ℝ)
  have hq : 0 < q := by unfold q; norm_num
  have hp (i : ℕ) (y z : E) :
      P i y - P i z ≤ q ^ i * ((1 + V y / 32) + (1 + V z / 32)) := by
    induction i generalizing y z with
    | zero =>
      simp only [P, μ, Nat.mul_zero, Function.iterate_zero_apply, integral_dirac,
        pow_zero, one_mul]
      linarith only [(abs_le.mp (hb y)).2, (abs_le.mp (hb z)).1]
    | succ i ih =>
      have hscale (v w : E) :
          P i v / q ^ i - P i w / q ^ i ≤ (1 + V v / 32) + (1 + V w / 32) := by
        rw [← sub_div, div_le_iff₀ (by positivity), mul_comm]
        exact ih v w
      have h := hosc (fun v ↦ P i v / q ^ i) ((hPm i).div_const _) hscale y z
      rw [integral_div, integral_div, ← sub_div, div_le_iff₀ (by positivity)] at h
      rw [hstep, hstep, pow_succ]
      exact h.trans_eq (by unfold q; ring)
  have hInvj := Function.iterate_fixed hInv (n * j)
  have hint : Integrable f ((ulaLawStep U h)^[n * j] (ν : Measure E)) := by
    rw [hInvj]
    exact hfi _ hν
  obtain ⟨hPi, heq⟩ := (root_project U L hLip h (n * j) f hf).2 (ν : Measure E)
    inferInstance hint
  rw [hInvj] at heq
  change Integrable (P j) (ν : Measure E) at hPi
  have hW : Integrable (fun z ↦ 1 + V z / 32) (ν : Measure E) :=
    (integrable_const (1 : ℝ)).add (hν.div_const 32)
  have hR := (integrable_const (1 + V x / 32)).add hW
  have hcompare := integral_mono ((integrable_const (P j x)).sub hPi)
    (hR.const_mul (q ^ j)) (hp j x)
  simp only [Pi.sub_apply, Pi.add_apply] at hcompare
  rw [integral_sub (integrable_const _) hPi, integral_const_mul,
    integral_add (integrable_const _) hW,
    integral_add (integrable_const _) (hν.div_const 32), integral_div] at hcompare
  simp only [integral_const, probReal_univ, one_smul] at hcompare
  rw [heq]
  change P j x - (∫ z, P j z ∂(ν : Measure E)) ≤ q ^ j * (2 + (V x + 8) / 32)
  exact hcompare.trans (mul_le_mul_of_nonneg_left (by linarith only [hν8]) (by positivity))

end ULA.Convex
