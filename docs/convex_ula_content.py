"""Last-iterate Wasserstein bounds for smooth convex ULA."""

from build_site import HELPERS, shell
from report_citations import citation_panel


CONVEX_ULA_PAGE = "UnadjustedLangevin/exposition/convex.html"
TITLE = "Unadjusted Langevin under Convexity"


def convex_ula_document():
    body = r"""
<header class="hero">
  <h1>Unadjusted Langevin under Convexity</h1>
  <p class="subtitle">Geometric last-iterate convergence in \(W_2\) with a
  first-order step-size bias, under convexity and a Lipschitz gradient.</p>
  <p class="status">The proof combines weighted synchronous contraction of
  the Gaussian Euler chain with a stationary fourth-moment comparison. The
  Lean audit identifies the checked steps and the inputs to the formal bound.</p>
  <p class="small">Preprint by Omer Deniz Akyildiz ·
  <a href="preprint/convex-ula.pdf">PDF</a> ·
  <a href="preprint/convex-ula.tex" download>LaTeX source</a></p>
</header>
<nav class="jump-nav" aria-label="On this page">
  <a href="#main-results">Main bound</a>
  <a href="#mathematical-proof">Mathematical proof</a>
  <a href="#verification">Lean audit</a>
</nav>

<section class="section" id="main-results">
  <h2>Last-iterate Wasserstein bound</h2>
  <div class="paper-assumption">
    <h3>Assumptions</h3>
    <p>Let \(d\ge1\) and let \(U:\mathbb R^d\to\mathbb R\) be convex and
    differentiable with an \(L\)-Lipschitz gradient for some \(L&gt;0\).
    Assume \(Z=\int e^{-U(x)}\,dx&lt;\infty\) and write
    \(\pi(dx)=Z^{-1}e^{-U(x)}\,dx\). Start at any point \(X_0=x\).</p>
  </div>
  <p>Write \(Q_h\) for the transition of ordinary ULA, with independent standard
  Gaussian vectors \(\xi_k\).</p>
  \[
  X_{k+1}=X_k-h\nabla U(X_k)+\sqrt{2h}\,\xi_{k+1}.
  \]
  <p>Fix a minimizer \(x_*\) of \(U\). There are constants
  \(a,c,C,c_b,h_0&gt;0\) for this target such that for every
  \(0&lt;h\le h_0\), ULA has a unique invariant probability \(\pi_h\), and for
  every \(x\in\mathbb R^d\) and \(n\ge0\),</p>
  \[
  \boxed{\begin{aligned}
  W_2(\operatorname{Law}(X_n),\pi)&amp;\le C e^{a\|x-x_*\|}e^{-cnh}+Ch,\\
  c_bh&amp;\le W_2(\pi_h,\pi)\le Ch.
  \end{aligned}}
  \]
  <p>For an initial law \(\mu\) with \(\int V^2\,d\mu&lt;\infty\), where
  \(V(x)=e^{a\sqrt{1+\|x-x_*\|^2}}\), the same bound holds with
  \((1+\int V^2\,d\mu)^{1/2}\) in place of the point-start factor.
  For a fixed target and point start, take \(h=\varepsilon/(2C)\) for small
  \(\varepsilon\) and choose \(nh\) of order \(\log(1/\varepsilon)\) so the
  transient is at most \(\varepsilon/2\). This gives \(W_2\) error at most
  \(\varepsilon\) in \(O(\varepsilon^{-1}\log(1/\varepsilon))\) iterations.</p>
  <div class="paper-assumption">
    <h3>Example with vanishing curvature</h3>
    <p>For \(U(x)=\sum_{i=1}^d\sqrt{1+x_i^2}\), the Hessian eigenvalues
    \((1+x_i^2)^{-3/2}\) tend to zero as the corresponding coordinates grow.
    The theorem applies with \(L=1\).</p>
  </div>
</section>

<section class="section" id="mathematical-proof">
  <h2>The mathematical proof</h2>
  <article class="proof-step" id="mixing">
    <h3><span class="step-number">01</span>Radial growth and curvature averaged over a ball
    <a class="permalink" href="#mixing" aria-label="Link to radial growth and averaged curvature">§</a></h3>
    <p>A sublevel set of \(U\) containing a ball has finite volume by
    normalizability. Convexity makes it bounded, since the convex hull of a
    ball and a distant point has volume growing with the distance. This gives
    a minimizer \(x_*\) and a linear lower bound outside a ball by extrapolating
    along rays. The supporting-plane inequality then bounds the radial
    component of \(g=\nabla U\) from below away from the ball. For small
    \(a&gt;0\), both \(V\) and \(V^2\) are integrable under \(\pi\). Radial
    decrease in the Euler drift map and a Gaussian exponential moment give
    Lyapunov estimates for both weights, uniformly at small step sizes.
    <a href="https://arxiv.org/abs/1507.05021">Durmus and Moulines (2017), Proposition 13</a>.</p>
    <p>The weak Hessian \(H=Dg\) exists almost everywhere and satisfies
    \(0\preceq H\preceq LI_d\). Along a line in any unit direction through a
    small disk orthogonal to that direction, the linear lower bound forces the
    directional derivative to increase by a definite amount between two
    distant endpoints. Integrating this change over the parallel lines and
    using positivity of \(H\) gives a fixed ball \(B\) and a constant
    \(\alpha&gt;0\) with \(\int_B H(z)\,dz\succeq\alpha I_d\).</p>
  </article>

  <article class="proof-step" id="tangent">
    <h3><span class="step-number">02</span>Weighted contraction with common Gaussian increments
    <a class="permalink" href="#tangent" aria-label="Link to weighted synchronous contraction">§</a></h3>
    <p>Take \(h\le\min\{1/2,1/L\}\) and set \(m=\lceil 1/h\rceil\),
    \(\tau=mh\in[1,2]\), and \(K_h=Q_h^m\).
    On compact endpoint sets, the Gaussian bridge representation of the
    Euler path density gives a uniform positive lower bound for the ULA
    transition density at every grid time \(ih\in[1/2,2]\). The supporting-plane
    inequality bounds the linear term in the path likelihood by the endpoint
    potential difference. The Gaussian bridge has uniformly bounded second
    moments on these sets, so Lipschitz continuity and Jensen's inequality
    bound the remaining likelihood factor from below.</p>
    <p>Where the Euler block map is differentiable, its tangent vector satisfies
    \(u_{i+1}=(I_d-hH(X_i))u_i\). The positive Hessian Euler step dissipates
    at least \(h\,u_i^{\mathsf T}H(X_i)u_i\) in squared norm. Cauchy–Schwarz
    bounds the change of direction by this same dissipation, yielding</p>
    \[
    \begin{gathered}
    h\sum_{i&lt;m} u_0^{\mathsf T}H(X_i)u_0\le C_\tau\mathcal D,\\
    C_\tau=2+2L^2\tau^2,\qquad \mathcal D=\|u_0\|^2-\|u_m\|^2.
    \end{gathered}
    \]
    <p>During the latter half of a block the density lower bound lets the
    expected dissipation see the positive averaged Hessian from any compact
    start. Outside the Lyapunov sublevel, the weight contracts in expectation
    and the tangent norm is nonincreasing pathwise. Combining the two gives
    a uniform factor \(q\in(0,1)\) in weighted mean square with
    \(w=1+\beta V\) for a suitable \(\beta&gt;0\). Iteration and integration
    along translated line segments give, for the actual common-noise
    endpoints \(\Phi_j\) after \(j\) blocks and all input pairs,</p>
    \[
    \begin{gathered}
    \mathbb E\|\Phi_j(x)-\Phi_j(y)\|^2\\
    \le q^j\,\|x-y\|^2\,\frac{w(x)+w(y)}2.
    \end{gathered}
    \]
    <p>The factor \(\|x-y\|^2\) controls the propagation of a small initial
    discrepancy. The line-segment argument uses almost-everywhere
    differentiability, convexity of \(w\), and continuity of the endpoint map.</p>
  </article>

  <article class="proof-step" id="stationary-quadrature">
    <h3><span class="step-number">03</span>One stationary block costs order \(h\)
    <a class="permalink" href="#stationary-quadrature" aria-label="Link to stationary quadrature">§</a></h3>
    <p>The preprint verifies reversibility of the diffusion at the stated
    gradient regularity using a stopped change of measure and smooth
    approximation. Start that diffusion \(Y\) in stationarity and initialize
    ULA at \(Y_0\), sharing its Brownian increments. Write
    \(R_k=\sum_{j&lt;k}\int_{jh}^{(j+1)h}(g(Y_s)-g(Y_{jh}))\,ds\).
    For smooth Lipschitz approximations of \(g\), the forward and reversed
    Itô formulas cancel their generator terms. The remaining martingale
    terms have triangular weights with squared integral \(kh^3/3\).
    The fourth-moment inequality for a stochastic integral with bounded
    quadratic variation, followed by uniform approximation, gives
    \(\|R_k\|_{L^4}\le 3^{1/4}Lh\sqrt{2dkh/3}\).
    <a href="https://www.numdam.org/book-part/AST_1988__157-158__249_0/">Lyons and Zheng (1988)</a>.</p>
    <p>With \(D_k=X_k-Y_{kh}\), apply the nonexpansive Euler map to
    \(X_k\) and \(Y_{kh}+R_k\). The Lipschitz gradient bounds the
    remainder in the shifted error recursion by \(hL\|R_k\|_{L^4}\).
    Summing and restoring \(R_m\) gives \(\|X_m-Y_\tau\|_{L^4}\le C_4 h\).
    Both endpoints have uniformly bounded second moments of \(w\), by
    stationarity of the diffusion and the Lyapunov estimate for \(V^2\).
    Cauchy–Schwarz therefore gives the weighted block estimate</p>
    \[
    \mathbb E\!\left[\|X_m-Y_\tau\|^2
      \frac{w(X_m)+w(Y_\tau)}2\right]\le D^2 h^2.
    \]
  </article>

  <article class="proof-step" id="bias">
    <h3><span class="step-number">04</span>Geometric summation and the last iterate
    <a class="permalink" href="#bias" aria-label="Link to stationary bias">§</a></h3>
    <p>Propagating the stationary block coupling for \(j\) further blocks
    with the same new Gaussian noise yields</p>
    \[
    W_2(\pi K_h^{j+1},\pi K_h^j)\le Dh\,q^{j/2}.
    \]
    <p>The geometric sum makes the block laws Cauchy in \(W_2\) and bounds
    their limit within \(Dh/(1-\sqrt q)\) of \(\pi\). Nonexpansivity of the
    block kernel gives invariance of the limit. The coupling estimate also
    brings every point-start block law geometrically to this limit, which
    implies uniqueness. Since the one-step kernel commutes with its block
    power, the same limit is the unique invariant probability of ULA. The
    Lyapunov estimate bounds its \(V^2\) moment. Coupling a point with this
    invariant law and applying nonexpansivity over the remaining steps gives
    the transient bound at any iteration.</p>
  </article>

  <article class="proof-step" id="bias-lower-bound">
    <h3><span class="step-number">05</span>Matching lower bound for the invariant bias
    <a class="permalink" href="#bias-lower-bound" aria-label="Link to the stationary lower bound">§</a></h3>
    <p>Write \(z=x-x_*\). Expanding the squared norm of the ULA update
    at stationarity and comparing with integration by parts for the Gibbs
    density gives</p>
    \[
    \begin{gathered}
    \int\langle z,g(x)\rangle\,d\pi_h=d+\frac h2\int\|g\|^2\,d\pi_h,\\
    \int\langle z,g(x)\rangle\,d\pi=d.
    \end{gathered}
    \]
    <p>Let \(S_2\) bound the second moments of both laws about \(x_*\)
    uniformly in \(h\). Cauchy–Schwarz and the first identity give
    \(\int\|g\|^2\,d\pi_h\ge d^2/S_2\). Lipschitz continuity of \(g\),
    together with \(g(x_*)=0\), bounds the difference of the two displayed
    expectations by \(2L\sqrt{S_2}\,W_2(\pi_h,\pi)\). Comparing the bounds
    gives \(c_b=d^2/(4LS_2^{3/2})\).</p>
  </article>
</section>

<section class="section" id="verification">
  <h2>Formalization audit</h2>
  <p>The mathematical theorem in the preprint uses convexity, a Lipschitz
  gradient, and a finite Gibbs partition. The Lean first-order endpoint takes
  the geometric bounds on successive block gaps, convergence to a supplied
  invariant law, and a block mixing bound from the initial law as inputs. The entries
  below identify the checked inequalities and the analytic arguments in the preprint.</p>
  <ol>
    <li><strong>Coercivity and Gaussian drift.</strong>
      Lean derives a minimizer, linear radial growth, and an exponential
      Gibbs moment from normalizability. It checks the Gaussian Lyapunov
      inequality used to control the position weights.
      <a href="../../docs/modules/UnadjustedLangevin/Convex/Coercivity.html">Coercivity</a> ·
      <a href="../../docs/modules/UnadjustedLangevin/Convex/Harris.html#decl-convex_gibbs_ula_has_harris_drift">Gaussian ULA drift</a></li>
    <li><strong>Bridge density and averaged curvature.</strong>
      Lean checks the path density lower bound and the independence and
      covariance of the bridge residual at a given index from independent
      Gaussian blocks. The preprint constructs the conditional block density,
      integrates its uniform lower bound, and proves positivity of the
      ball-averaged Hessian.
      <a href="../../docs/modules/UnadjustedLangevin/Convex/Harris.html#decl-convex_gaussian_bridge_density_product_lower">Path density</a> ·
      <a href="../../docs/modules/UnadjustedLangevin/Convex/GaussianBridge.html">Bridge residual</a></li>
    <li><strong>Tangent dissipation and contraction.</strong>
      Lean checks the deterministic curvature inequality for bounded positive
      self-adjoint operators. The preprint obtains random tangent contraction
      and passes from the tangent estimate to the actual synchronous endpoints.
      <a href="../../docs/modules/UnadjustedLangevin/Convex/Tangent.html#decl-tangent_euler_initial_curvature_le_of_positive">Tangent dissipation</a></li>
    <li><strong>Stationary quadrature and one-block comparison.</strong>
      Lean checks the cancellation and shifted recursion in the second-moment
      comparison from supplied integrated identities and stochastic moments.
      The preprint proves diffusion reversibility and the fourth-moment
      quadrature bound used in the weighted comparison.
      <a href="../../docs/modules/UnadjustedLangevin/Convex/StationaryQuadrature.html">Quadrature identities</a></li>
    <li><strong>Final estimate.</strong>
      Lean sums the supplied geometric gaps in extended Wasserstein distance
      and uses supplied convergence and mixing to obtain the last-iterate
      upper bound with first-order bias. The preprint proves stationarity,
      uniqueness, and the lower bound for the invariant bias.
      <a href="../../docs/modules/UnadjustedLangevin/Convex/FirstOrder.html#decl-convex_ula_first_order_uniform_wasserstein2Real_le">First-order last-iterate theorem</a></li>
  </ol>
  <pre class="commands"><code>lake build +UnadjustedLangevin</code></pre>
</section>
"""
    math = HELPERS.render_mathematics([body])
    return shell(CONVEX_ULA_PAGE, TITLE,
                 math(body) + citation_panel(None, None, None, CONVEX_ULA_PAGE))
