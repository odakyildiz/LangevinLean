import UnadjustedLangevin.LpDrift
import WassersteinMixing.TransportGeometry
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option linter.style.header false

/-!
# Cocoercivity for smooth convex potentials

Cocoercivity holds pointwise and on the Hilbert space of square-integrable
random variables used for the stationary Euler comparison.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace ULA.Convex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The ordinary convex and quadratic upper models imply cocoercivity. -/
theorem convex_gradient_cocoercive [CompleteSpace H] (U : H → ℝ) (L : ℝ≥0)
    (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (x y : H) :
    ‖gradient U x - gradient U y‖ ^ 2 ≤
      (L : ℝ) * inner ℝ (gradient U x - gradient U y) (x - y) := by
  apply ULA.cocoercive_of_quadratic_models U (gradient U) (L : ℝ) L.coe_nonneg
  · intro a b
    rw [inner_gradient_left]
    exact ULA.convex_first_order hconv hU a b
  · exact ULA.Analysis.smooth_upper_bound U L hU hLip

/-- Cocoercivity also holds for the actual lifted gradient on the space of
square-integrable random variables. -/
theorem lp_convex_gradient_cocoercive [CompleteSpace H] {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (U : H → ℝ) (L : ℝ≥0) (hconv : ConvexOn ℝ univ U) (hU : Differentiable ℝ U)
    (hLip : LipschitzWith L (gradient U)) (X Y : Lp H 2 P) :
    ‖lpDrift P (gradient U) hLip X - lpDrift P (gradient U) hLip Y‖ ^ 2 ≤ (L : ℝ) *
      inner ℝ (lpDrift P (gradient U) hLip X - lpDrift P (gradient U) hLip Y) (X - Y) := by
  let G := lpDrift P (gradient U) hLip X - lpDrift P (gradient U) hLip Y
  change ‖G‖ ^ 2 ≤ (L : ℝ) * inner ℝ G (X - Y)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
  apply integral_mono_ae (L2.integrable_inner G G) ((L2.integrable_inner G (X - Y)).const_mul _)
  filter_upwards [Lp.coeFn_sub (lpDrift P (gradient U) hLip X) (lpDrift P (gradient U) hLip Y),
    lpDrift_coe P (gradient U) hLip X, lpDrift_coe P (gradient U) hLip Y,
    Lp.coeFn_sub X Y] with ω hG hX hY hXY
  simpa only [G, hG, hX, hY, hXY, Pi.sub_apply, real_inner_self_eq_norm_sq] using
    convex_gradient_cocoercive U L hconv hU hLip (X ω) (Y ω)

end ULA.Convex
