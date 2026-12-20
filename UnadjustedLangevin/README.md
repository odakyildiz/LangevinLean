# Unadjusted Langevin in Lean

[Project 1](exposition/index.html) proves Dalalyan’s strongly convex Gaussian ULA
theorem in Lean for both step-size regimes with coefficient **$1.65$**.
The proof constructs the reference
process, proves that its distribution is the normalized Gibbs measure at every
time, and bounds its gradient second moment. These properties follow from the
stated assumptions on the potential.

## Stationary bias and persistent accuracy

Projects 11–13 start from any fixed point $x_0$. They minimize the number of
gradient evaluations $N$ over constant steps $h>0$ subject to the absolute
Euclidean $W_2$ error being at most $\varepsilon$ at **every** iterate $n\ge N$.

The three projects share one preprint, *Matching Wasserstein Bounds for the Unadjusted Langevin Algorithm*
([LaTeX source](exposition/preprint/matching-wasserstein-ula.tex)).

- [Project 11 · Strong convexity](exposition/strong-convex.html)
  · [Section 2 (PDF)](exposition/preprint/matching-wasserstein-ula.pdf#nameddest=section.2)
- [Project 12 · Strict convexity](exposition/strict-convex.html)
  · [Section 3 (PDF)](exposition/preprint/matching-wasserstein-ula.pdf#nameddest=section.3)
- [Project 13 · Convexity](exposition/convex.html)
  · [Section 4 (PDF)](exposition/preprint/matching-wasserstein-ula.pdf#nameddest=section.4)

### Project 11 · Strong convexity

Assumption 1 requires $m$-strong convexity and an $L$-Lipschitz gradient for $m,L>0$.
[These conditions](StrongConvex/Contraction.lean) imply a finite Gibbs
partition function and a unique mode $x_\star$. For $0<h\le\min(1,1/L)$ the
[main bounds](StrongConvex/Counts.lean) give a unique invariant law $\pi_h$ and

$$
\frac{m^{3/2}}{2(m+L)}h\sqrt d
\le W_2(\pi_h,\pi)\le B(m,L)h\sqrt d.
$$

Every [persistently accurate run](StrongConvex/Necessary.lean) must satisfy
$h\le2(m+L)\varepsilon/(m^{3/2}\sqrt d)$, even for an arbitrary initial law.
From a deterministic start, the lower bound for every target is of order
$\sqrt d/\varepsilon$ for sufficiently small $\varepsilon/\sqrt d$.
The [worst-case count](exposition/strong-convex.html#matching) for $m=1/4$
and $L=1$ includes a logarithm and matches the expression below.

### Project 12 · Strict convexity

Assumption 2 requires strict convexity, a Lipschitz gradient and a finite Gibbs
partition function. Assumption 3 requires a uniform positive midpoint gap at
one distance. The [main theorems](StrictConvex/Theorem.lean) in `ULA.StrictConvex`
show that [Assumptions 2 and 3](exposition/strict-convex.html#main-results) recover
the same dimension dependence as strong convexity.
Requiring the same quadratic coefficient at
[every distance](StrictConvex/Gap.lean) is equivalent to strong convexity.
The [worked example](exposition/strict-convex.html#why-weaker) has gap at
least four at distance eight and zero curvature at the origin.
Lean proves [the separation in every positive dimension](StrictConvex/Example.lean).

Fix the mode $x_\star$ and any starting point $x_0$. Under Assumptions 2 and 3,
take a 1-Lipschitz gradient and a midpoint gap of at least 2 at distance 8.
The sharp worst-case count is
$\Theta\!\left(\frac{\sqrt d}{\varepsilon}\log\!\left(\frac{\sqrt d+\lVert x_0-x_\star\rVert}{\varepsilon}\right)\right)$
for $d\ge1$ and $0<\varepsilon\le\sqrt d/32$.
The [step](StrictConvex/Point.lean) works for every start.
A [translated Gaussian](StrictConvex/Translation.lean) forces the logarithmic
dependence on distance. In dimensions $d\ge2$, a
[strictly convex example](StrictConvex/Witness.lean) attains the rate from
its mode with zero curvature along one axis there.
[Rotating the example](StrictConvex/Rotation.lean) gives the same order from
any prescribed starting point.
Under Assumption 2 alone, [Section 3.2](exposition/preprint/matching-wasserstein-ula.pdf#nameddest=subsection.3.2)
shows why the cost can be unbounded even from the mode in fixed dimension.
The [Gaussian example](StrictConvex/Obstruction.lean) forces the gap parameter
to satisfy $\mu\le 1/(2v)$ at every distance as the variance $v$ grows.

### Project 13 · Convexity

Assumption 4 requires convexity, a Lipschitz gradient and a finite Gibbs partition function.
For each fixed dimension, potential and start, the
[main theorem](Convex/ColdTheorem.lean) bounds the invariant bias above
and below by positive multiples of $h$ for all sufficiently small steps.
It gives two-sided estimates for the error over all later iterates and
shows that the least gradient count is
$\Theta_{d,U,x_0}(\varepsilon^{-1}\log(1/\varepsilon))$
as $\varepsilon\downarrow0$. The
[examples](exposition/convex.html#gaussian) illustrate the target dependence.

## Build and inspect

Run from the repository root:

```sh
lake build
lake env lean UnadjustedLangevin/Check.lean
python3 UnadjustedLangevin/exposition/build_document.py
python3 UnadjustedLangevin/exposition/verify_document.py
```

Import `UnadjustedLangevin` to use the library. The pinned toolchain is Lean
4.35.0-rc3 with mathlib v4.35.0-rc3. Kernel audits report only the standard
`propext`, `Classical.choice`, and `Quot.sound` dependencies.

## Public statements

The following two bounds are the Project 1 convergence theorem.

`ULA.Hilbert.dalalyan` proves, for $0<h\le2/(m+L)$,

$$
W_2(\operatorname{ULA}_h^n\mu,\pi)
\le(1-mh)^nW_2(\mu,\pi)+1.65\frac Lm\sqrt{hd}.
$$

`ULA.Hilbert.dalalyan_large_step` proves, for $2/(m+L)\le h$ and $hL<2$,

$$
W_2(\operatorname{ULA}_h^n\mu,\pi)
\le(Lh-1)^nW_2(\mu,\pi)+1.65\frac{Lh}{2-Lh}\sqrt{hd}.
$$

Here $\pi$ is the normalized Gibbs law proportional to $e^{-U}$, $d$ is the
Euclidean dimension, and $\operatorname{ULA}_h$ is the actual product-Gaussian update
$x\mapsto x-h\nabla U(x)+\sqrt{2h}\,\xi$ on laws. The potential assumptions are exactly
`Differentiable ℝ U`, positive $m$-strong convexity of $U$, and a globally
$L$-Lipschitz gradient of $U$. No Hessian or $C^2$ assumption on $U$ is introduced.
The dimension is finite and nonzero. The initial law is a probability measure
with finite initial $W_2$; its finite second moment follows from that hypothesis
and the proved Gibbs second moment.

`ULA.Hilbert.dalalyan_of_gaussian_innovations` and
`dalalyan_large_step_of_gaussian_innovations` in `GaussianULA.lean` give the
same bounds for the defined `lpChain` on any supplied probability space.
They use the actual standard Gaussian law of every innovation coordinate,
independence across all iteration-coordinate pairs, and independence of the
initial state from the whole noise sequence. Grouping coordinates into iid
Gaussian vectors and identifying every algorithm output law are proved.
Finite initial $W_2$ is derived from the actual $L^2$ initialization.

`dalalyan_output_finite` proves finite output transport cost. The real-valued
bounds therefore do not conceal infinite costs behind `ENNReal.toReal`.

## Supporting results

| Modules | Checked content |
| --- | --- |
| `StrongConvexity`, `Analysis/Smooth`, `SharpContraction`, `PotentialAssumptions` | Shared quadratic lower and upper bounds, both sharp Euler contractions, and $m\le L$ in nonzero dimension. |
| `Gibbs`, `GibbsScore`, `StationaryMoments`, `GibbsConcentration` | Finite positive normalization, Gibbs moments, sharp score bound, and mode concentration. |
| `Generator`, `GeneratorDirichlet` | Integration of the generator, absolute integrability, Dirichlet identity, symmetry, and dissipativity for compact $C^2$ tests. |
| `CanonicalBrownian`, `GaussianHilbert`, `LpCharacteristic` | An explicit independent Brownian source from Gaussian series, with its finite-dimensional laws proved. |
| `LangevinIntegral`, `LangevinUniqueness`, `BrownianLangevin` | Finite-horizon continuous $L^2$ integral solutions, uniqueness, and exact Brownian noise moments. |
| `GaussianProposalDensity`, `GaussianProposalPairDensity`, `Metropolis`, `MALAInvariance` | The actual Gaussian proposal density and exact Gibbs invariance of the Metropolis-adjusted step. |
| `MALAError`, `MALACoupling`, `EulerLimit`, `CouplingLimit`, `GibbsStationarity` | Vanishing rejection error, a stationary coupling, matching-noise Euler convergence, and Gibbs stationarity of the actual integral solution. |
| `BrownianSegmentsGlobal`, `ProductBrownian`, `CanonicalULA` | Segment consistency and complete stationary reference construction on every initial-coupling extension. |
| `InitialCoupling`, `InitialExtension`, `TransportMoments` | Exact initial coupling/cost, independent product extension, moment transfer, and the initial transport infimum. |
| `ChainLaw`, `MarkovLaw`, `GaussianInnovationVectors`, `GaussianULA` | Canonical iid recursion law, Markov iteration, scalar-to-vector Gaussian identification, and actual-algorithm convergence. |
| `LocalError`, `Recurrence`, `HilbertDalalyan`, `ReferenceFamily`, `ProductReference` | The checked local error constant and both transport bounds, including the infimum over initial couplings. |

Each table entry abbreviates a `.lean` filename. Older conditional
`L2Reference` and `ReferenceFamily` lemmas remain useful intermediate results;
the public theorems construct their inputs. No optimal coupling is assumed.
The transport development proves the properties used here without claiming a
complete Wasserstein metric theory.

## Integration by parts and Gibbs stationarity

For compactly supported $C^2$ test functions, ordinary integration by parts gives

$$
\begin{aligned}
\int(\Delta\varphi-\langle\nabla U,\nabla\varphi\rangle)\,d\pi&=0,\\
\int\varphi L\psi\,d\pi&=-\int\langle\nabla\varphi,\nabla\psi\rangle\,d\pi.
\end{aligned}
$$

Only $e^{-U}$'s first derivative is used. The $C^2$ condition belongs to the test
functions. These identities alone do not identify the law of a constructed
process, so the formal proof also supplies that identification.

The actual Gaussian Metropolis step preserves Gibbs by detailed balance. Its
expected rejected displacement is bounded by $Ch\sqrt h$ under the original
potential assumptions. A synchronous coupling compares $n$ ULA steps to this
stationary chain with expected distance at most $nCh\sqrt h$. On a fixed horizon,
$h=T/n$, this tends to zero. Deterministic Banach-space Euler convergence
identifies the limit with the constructed $L^2$ Langevin solution, and
characteristic functions identify its Gibbs law. This completes stationarity
without assuming a Dynkin formula or weak-forward-equation uniqueness.

The integral solution is a continuous curve in $L^2$ satisfying a Bochner integral
equation. The convergence theorem uses this representation. It does not require
a separate theorem on continuity of the individual sample paths.

See [the complete hypothesis audit](exposition/hypotheses.md). The IPLA
application additionally proves marginal strong log-concavity and its sharp
concentration radius from the same joint-potential assumptions.

## Reference and constant

The separate [ULA proof under LSI](LSI/exposition/index.html) follows
[Vempala–Wibisono (2019), Theorem 2](https://proceedings.neurips.cc/paper_files/paper/2019/file/65a99bb7a3115fdede20da98b08a370f-Paper.pdf).
For $0<h\le\alpha/(4L^2)$, its published KL bound in dimension $n$ is

$$
H_\nu(\rho_k)\le e^{-\alpha hk}H_\nu(\rho_0)+\frac{8hnL^2}{\alpha}.
$$

`ULA.LSI.ula_kl_bound` proves this bound for the Gaussian ULA distributions
from a normalized Gibbs target satisfying LSI, differentiability of the
potential, a Lipschitz gradient, the stated positive step restriction, and
finite initial relative entropy. The proof constructs and differentiates the
Gaussian interpolation density, bounds the gradient moments, proves the weak
equation and entropy derivative, and derives $\alpha\le L$ in positive
dimension. It then integrates the entropy inequality and sums the discrete
recurrence. In dimension zero the distributions are equal. Finiteness of KL at
each iterate is included in the conclusion. The earlier conditional theorem
`ULA.LSI.ula_kl_bound_of_interpolation` remains available with its explicit
interpolation assumptions. See the [module guide](LSI/README.md) for the proof
and source correspondence.

The coupling estimate follows Section 6 of
[Dalalyan (COLT 2017)](https://proceedings.mlr.press/v65/dalalyan17a.html).
The corrected coefficient from
[Dalalyan–Karagulyan](https://arxiv.org/abs/1710.00095) is derived independently
in Lean: $(7/6)\sqrt2\le33/20=1.65$.

For fixed positive step size, the bound tends to a positive constant as the
iteration count tends to infinity. That constant tends to zero with the step
size.

## Proof document

Open `exposition/dist/index.html` directly in a browser. The offline document
presents mathematical statements with exact Lean source and complete
proof-line coverage. Its generator and verifier check source hashes, displayed
lines, and local links. See `exposition/README.md` for regeneration.
