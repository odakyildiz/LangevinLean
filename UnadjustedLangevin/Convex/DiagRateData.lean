import UnadjustedLangevin.Convex.ColdUnbounded

set_option linter.style.header false

/-! # Scalar formulas for diagonal Gaussian targets

Every precision is positive.  Each coordinate contributes the squared
mean error plus the squared standard deviation error. -/

noncomputable section

open Filter
open scoped Topology

namespace ULA.Convex.Diagonal

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Finite-time distance from a prescribed point, for a stable step. -/
def error (α : Fin d → ℝ) (c x : E) (h : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (∑ i, (((1 - α i * h) ^ n * (x i - c i)) ^ 2 +
    ((Real.sqrt (1 - ((1 - α i * h) ^ n) ^ 2) * (Real.sqrt (1 - α i * h / 2))⁻¹ - 1) *
      (Real.sqrt (α i))⁻¹) ^ 2))

/-- The long-time standard deviation error. -/
def bias (α : Fin d → ℝ) (h : ℝ) : ℝ :=
  Real.sqrt (∑ i, (((Real.sqrt (1 - α i * h / 2))⁻¹ - 1) * (Real.sqrt (α i))⁻¹) ^ 2)

/-- The first-order stationary coefficient. -/
def slope (α : Fin d → ℝ) : ℝ := Real.sqrt (∑ i, α i) / 4

/-- The first nonzero term is the mean unless the displacement in this
coordinate vanishes, in which case the variance decays twice as fast. -/
def speed (a u : ℝ) : ℝ := if u = 0 then 2 * a else a

/-- The slowest active coordinate of a cold start. -/
def rate [NeZero d] (α : Fin d → ℝ) (c x : E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ speed (α i) (x i - c i))

end ULA.Convex.Diagonal
