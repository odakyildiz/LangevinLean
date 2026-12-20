"""Two-sided error and iteration bounds for fixed-step ULA under Assumption 4."""

from build_site import HELPERS, commands, declaration_header, proof_diagram, shell, toolbar, ula_preprint_details
from report_citations import citation_panel


CONVEX_ULA_PAGE = "UnadjustedLangevin/exposition/convex.html"
TITLE = "Unadjusted Langevin under Convexity"
THEOREM_SOURCE = "UnadjustedLangevin/Convex/ColdTheorem.lean"
THEOREM_NAME = "A1.ula_bounds"


OVERVIEW = r"""
<header class="hero">
  <div class="eyebrow">Project 13 · Absolute Wasserstein error</div>
  <h1>Unadjusted Langevin under Convexity</h1>
  <p>How many gradient evaluations does the unadjusted Langevin algorithm (ULA)
  need to reach a prescribed accuracy and maintain it at every later iterate?
  A large step can leave too much stationary bias, while a small step can slow
  the decay of the initial error. We quantify this trade-off without assuming
  strong convexity.</p>
  <p class="subtitle">For fixed dimension \(d\), potential \(U\) satisfying Assumption 4 and starting point \(x\), ULA needs
  \(\Theta_{d,U,x}(\varepsilon^{-1}\log(1/\varepsilon))\) gradient evaluations to reach
  and maintain absolute Euclidean \(W_2\) error at most \(\varepsilon\).</p>
  <p>The <a href="#finite-bounds">finite bounds</a> preserve both sharp asymptotic constants.
  For a Gaussian and a Huber target with linear tails, the <a href="#unit-gaussian">exact count</a>
  at \(\varepsilon=0.01\) from zero is 150.</p>
  """ + ula_preprint_details(CONVEX_ULA_PAGE, 4, 6) + r"""
</header>
<nav class="jump-nav" aria-label="On this page">
  <a href="#main-results">Main theorem</a>
  <a href="#lean-statements">Exact Lean statement</a>
  <a href="#related-work">Iteration complexity</a>
  <a href="#finite-bounds">Finite bounds</a>
  <a href="#examples">Examples</a>
  <a href="#mathematical-proof">Proof</a>
  <a href="#proof-map">Proof map</a>
  <a href="#verification">Lean audit</a>
  <a href="strong-convex.html">11 · Strong convexity</a>
  <a href="strict-convex.html">12 · Strict convexity</a>
</nav>
"""


STATEMENT = r"""
<p class="paper-assumption" id="assumption-a1"><strong>Assumption 4.</strong> Let \(d\ge1\) and let \(U:\mathbb R^d\to\mathbb R\) be convex
and differentiable with globally \(L\)-Lipschitz gradient for some \(L&gt;0\). Assume
\(Z=\int_{\mathbb R^d}e^{-U(y)}\,dy&lt;\infty\) and write
\(\pi(dy)=Z^{-1}e^{-U(y)}\,dy\).</p>
<p>Fix any starting point \(X_0=x\). With independent standard Gaussian
vectors \(\xi_k\) and one fixed step \(h&gt;0\), let \(Q_h\) be the transition</p>
\[
X_{k+1}=X_k-h\nabla U(X_k)+\sqrt{2h}\,\xi_{k+1}.
\]
<p>Define the error from iteration \(N\) onwards and the least gradient count by</p>
\[
\begin{aligned}
 E_{U,x}(h,N)&=\sup_{n\ge N}W_2(\delta_x Q_h^n,\pi),\\
 N_{U,x}(\varepsilon)&=\min\{N\in\mathbb N_0\mid \exists h&gt;0,\ E_{U,x}(h,N)\le\varepsilon\}.
\end{aligned}
\]
<p><strong>Under Assumption 4</strong>, there are positive constants \(c_b,B,a_1,a_2,r_1,r_2,h_0\)
such that for \(0&lt;h\le h_0\), \(Q_h\) has a unique invariant law \(\pi_h\)
and for every \(N\ge0\),</p>
\[
\begin{gathered}
 c_b h\le W_2(\pi_h,\pi)\le B h,\\
 a_1(h+e^{-r_1Nh})\le E_{U,x}(h,N)\le a_2(h+e^{-r_2Nh}).
\end{gathered}
\]
<p>The minimum exists for every \(\varepsilon&gt;0\). To specify the
<a href="../../docs/modules/UnadjustedLangevin/Convex/ColdWindow.html#decl-convex_ula_cold_window">accuracy interval</a>,
take any minimizer \(x_\star\) of \(U\) and use the bound \(L\) in Assumption 4.
Lean uses <code>ULA.Convex.A1</code> for Assumption 4 and <code>c</code> for this minimizer in
<code>A1.ula_explicit</code>. Set</p>
\[
 \begin{gathered}
 R^2=\int\|y-x_\star\|^2\,\pi(dy),\\
 D=\frac{4LR^3}{d^2},\qquad
 \varepsilon_0=\min\{1,1/(LD)\}.
 \end{gathered}
\]
<p>For \(0&lt;\varepsilon\le\varepsilon_0\), the
<a href="../../docs/modules/UnadjustedLangevin/Convex/ColdTheorem.html#decl-A1.ula_explicit">explicit positive coefficients</a>
in the proof below give</p>
\[
\boxed{c_-\frac{\log(e/\varepsilon)}{\varepsilon}
\le N_{U,x}(\varepsilon)\le c_+\frac{\log(e/\varepsilon)}{\varepsilon}}.
\]
<p>The constants may depend on \(d,U,x\). The minimum ranges over
<strong>all positive fixed steps</strong>, including those above \(h_0\).
For \(0&lt;\varepsilon\le\varepsilon_0\), every step that achieves persistent
accuracy necessarily satisfies \(h\le D\varepsilon\).</p>
"""


RELATED = r"""
<section class="section" id="related-work">
  <h2><a href="preprint/matching-wasserstein-ula.pdf#nameddest=subsection.A.2">Related work and iteration complexity</a></h2>
  <p><strong>Which targets does the lower bound cover?</strong> Fix any \(U\) satisfying Assumption 4 and any
  starting point \(x\), even a minimizer. As \(\varepsilon\) decreases, the step can be chosen
  afresh for each tolerance. The lower bound in Theorem 6 applies to that same \(U,x\)
  for the entire accuracy interval. It therefore includes every strongly convex target satisfying Assumption 1.</p>
  <p><strong>Dimension dependence.</strong> Only \(\varepsilon\) varies in the first row.
  Theorem 6 matches the power of \(\varepsilon\) in the sharp strongly convex bound.
  The constants \(c_-,c_+\) and the threshold \(\varepsilon_0\) may depend on \(d\).
  For \(\pi=N(0,I_d)\) and \(\|x\|=1\), the <a href="#gaussian">leading coefficient</a>
  of \(\log(1/\varepsilon)/\varepsilon\) is \(\sqrt d/4\).
  <a href="strong-convex.html">Project 11</a> and <a href="strict-convex.html">Project 12</a>
  give dimension bounds under common curvature or midpoint gap parameters.
  Under Assumption 4 alone, the <a href="#gaussian">worst case is unbounded</a> even at fixed dimension.</p>
  <p><strong>Why require every later iterate?</strong> For \(\pi=N(0,I_d)\)
  and \(x=0\), take \(h=1/2\). Then \(X_1=\xi_1\) is an exact sample.
  At the next step \(X_2=\xi_1/2+\xi_2\) has covariance \(5I_d/4\).
  The <a href="../../docs/modules/UnadjustedLangevin/Convex/DiagonalPrecision.html#decl-quadratic_error">Gaussian formula</a>
  gives limiting covariance \(4I_d/3\). A lower bound on persistent accuracy can thus hold
  even when a single gradient suffices to hit the target once.</p>
  <h3>Fixed-step ULA in absolute Euclidean \(W_2\)</h3>
  <p>One iteration uses one gradient. Write \(W_0=W_2(\mu_0,\pi)\).
  The cited rates hold for small errors with \(L\) and the stated regularity
  constants fixed across dimensions. \(\widetilde O\) suppresses logarithms
  in \(d+1\) and \(e/\varepsilon\).</p>
  <div class="table-wrap"><table aria-label="Fixed-step ULA iteration counts for absolute Wasserstein error">
    <thead><tr><th scope="col">Source</th><th scope="col">Setting and initialization</th>
      <th scope="col">Gradient evaluations</th></tr></thead>
    <tbody>
      <tr><td><a href="#main-results">This paper, Theorem 6</a></td>
        <td>Assumption 4, <strong>fixed \(d,U,x\)</strong>, every \(n\ge N\)</td>
        <td>\(\Theta_{d,U,x}(\log(e/\varepsilon)/\varepsilon)\)</td></tr>
      <tr><td><a href="#gaussian">This paper, §9.1.2</a></td>
        <td>Assumption 4, worst case over targets at fixed \(d,x,\varepsilon\)</td>
        <td>\(\sup_{U:\,\text{Assumption 4}} N_{U,x}(\varepsilon)=\infty\)</td></tr>
      <tr><td><a href="#exponential-example">This paper, Gaussian family</a></td>
        <td>One variance \(4^d\), all others one, \(L=1\), start at zero</td>
        <td>\(\Theta(4^d\sqrt d\,\log(2^d/\varepsilon)/\varepsilon)\)</td></tr>
      <tr><td><a href="https://arxiv.org/pdf/1605.01559#page=8">Durmus and Moulines (2019)</a></td>
        <td>Strong convexity, Lipschitz gradient, \(W_0=O(\sqrt d)\)</td>
        <td>\(\widetilde O(d/\varepsilon^2)\)</td></tr>
      <tr><td><a href="https://arxiv.org/pdf/1605.01559#page=9">Durmus and Moulines (2019)</a></td>
        <td>Same conditions with a Lipschitz Hessian</td>
        <td>\(\widetilde O(d/\varepsilon)\)</td></tr>
      <tr><td><a href="https://arxiv.org/pdf/2608.02430#page=2">Pedrotti and Whalley (2026)</a></td>
        <td>\(C^2\), strong convexity, \(W_0\) polynomial in \(d\)</td>
        <td>\(\widetilde O(\sqrt d/\varepsilon)\)</td></tr>
      <tr><td><a href="https://arxiv.org/pdf/2109.03839#page=8">Li et al. (2022)</a></td>
        <td>Gaussian lower bound, two fixed precisions, start at the all-ones vector, one iterate</td>
        <td>\(\Omega(\sqrt d\,\log(\sqrt d/\varepsilon)/\varepsilon)\)</td></tr>
      <tr><td><a href="https://arxiv.org/abs/2610.06308">F. Chen et al. (2026), Corollary 6.3</a></td>
        <td>Standard Gaussian lower bound, initial distribution depends on \(h\), one iterate</td>
        <td>\(\Omega(\sqrt d/\varepsilon)\)</td></tr>
      <tr><td><a href="https://arxiv.org/pdf/2112.12662#page=8">Chewi et al. (2025)</a></td>
        <td>Convex, bounded Poincaré constant, prescribed Gaussian start, selected iterate</td>
        <td>\(\widetilde O(d^2/\varepsilon^2)\)</td></tr>
      <tr><td><a href="https://proceedings.mlr.press/v267/yang25al.html">Yang and Wang (2025)</a></td>
        <td>Quadratic dissipativity, log-Sobolev and derivative bounds, \(\mathbb E\|X_0\|^2=O(d)\)</td>
        <td>\(\widetilde O(\sqrt d/\varepsilon)\)</td></tr>
      <tr><td><a href="https://arxiv.org/pdf/2301.09471#page=20">Egéa (2024)</a></td>
        <td>Decaying curvature, lower Hessian bound alone, \(r=1/2\)</td>
        <td>\(O(d^{19/4}/\varepsilon^{3/2})\)</td></tr>
      <tr><td><a href="https://arxiv.org/pdf/2301.09471#page=24">Egéa (2024)</a></td>
        <td>Same conditions with a matching upper Hessian bound</td>
        <td>\(O(d^{19/8}/\varepsilon^{3/2})\)</td></tr>
    </tbody>
  </table></div>
  <h3 id="prior-lower">How earlier lower bounds use the starting law</h3>
  <p><a href="https://arxiv.org/abs/2109.03839">Li et al., Theorem 4.3</a> exploit the initial mean
  displacement to obtain the logarithm for a specific Gaussian. In
  <a href="https://arxiv.org/abs/2610.06308">F. Chen et al., Corollary 6.3</a>, the first \(d-1\)
  coordinates already have the stationary law of the numerical chain and the last starts at one.
  <a href="https://proceedings.mlr.press/v195/mousavi-hosseini23a.html">Mousavi-Hosseini et al.,
  Theorem 10 and Proposition 11</a> work in Rényi divergence with large initial variance and a
  separate step restriction for radial targets. Our <a href="#cold-lower">point-start proof</a>
  recovers the logarithm by tracking the probability near the prescribed \(x\).</p>
  <p>For \(\pi=N(x_\star,H^{-1})\), <a href="https://proceedings.mlr.press/v75/wibisono18a.html">Wibisono,
  Example 2</a> gives the stationary bias coefficient \(\sqrt{\operatorname{tr}H}/4\).
  <a href="https://arxiv.org/abs/2108.00682">Durmus and Eberle, Example 19</a> treat the standard Gaussian.
  <a href="https://arxiv.org/abs/2610.12052">Perbost et al., Theorem 1</a> analyze Gaussian error at
  a prescribed step proportional to \(\log(N)/N\). Our <a href="#gaussian-spectrum">count formula</a>
  optimizes over all positive fixed steps and accounts for the direction of \(x-x_\star\).</p>
  <details><summary>Stationary bias and earlier first-order calculations</summary>
    <p><a href="https://arxiv.org/abs/hep-lat/9205008">Kronfeld, equation (3.8)</a> derives the formal
    first correction to the Euler equilibrium density. For weak expansions of expectations see
    <a href="https://arxiv.org/abs/1308.5814">Leimkuhler et al., §2.6</a>,
    <a href="https://jmlr.org/papers/v17/15-494.html">Vollmer et al., Theorem 6</a> and
    <a href="https://arxiv.org/abs/2408.13115">Y. Chen et al., Proposition 3.1 and Appendix D</a>.
    Such expansions involve smoothness or interchange of limits and integrals, and the first
    coefficient can vanish for a chosen observable.</p>
    <p>Under Assumption 4, the <a href="#stationary-quadrature">radial identity</a> instead gives a
    discrepancy with a fixed sign. Related moment identities appear in
    <a href="https://arxiv.org/abs/1810.00004">Yaida, equation (9)</a> for stochastic gradients
    and <a href="https://arxiv.org/abs/2002.02405">Wenzel et al., Appendix I.2</a> for Gibbs laws.
    A coupling converts the discrepancy into a lower bound on Euclidean \(W_2\).</p>
  </details>
  <details><summary>How the rates are converted to absolute \(W_2\)</summary>
    <p><strong>Pedrotti and Whalley.</strong> Their Corollary 1.1 uses
    \(\sqrt m W_2\) for strong convexity \(m&gt;0\). In absolute units the bias
    is at most \(6Lh\sqrt{d/m}\). Taking \(h=\min\{1/L,\varepsilon\sqrt m/(12L\sqrt d)\}\)
    leaves half the tolerance for the geometric transient.</p>
    <p><strong>Chewi et al.</strong> Their Theorem 6 starts from a Gaussian centered at
    a mode with covariance \(L^{-1}I_d\). By
    <a href="https://arxiv.org/pdf/1902.04196#page=3">Liu’s transport inequality</a>,
    \(W_2^2\le2C_P(e^{R_2}-1)\). It suffices to take Rényi divergence of order
    two at most \(\log(1+\varepsilon^2/(2C_P))\).
    The <a href="https://arxiv.org/pdf/2610.05474#page=2">log-concave Poincaré bound</a>
    relates \(C_P\) to the covariance operator norm up to a universal factor.
    Theorem 6 imposes no uniform bound on either quantity.</p>
    <p><strong>Egéa.</strong> The counts follow from the single-chain estimates
    in Propositions 4.3, 4.6 and 4.7. Use \(r=\delta=1/2\), \(U\in C^3\),
    \(\min U=1\), \(U(x)=O(\bar\Psi)\) and \(\sup_y\|\Delta\nabla U(y)\|^2=O(L^3\bar\Psi)\).
    The bias is \(O(h\bar\Psi^{3/2})\) and the transient is
    \(O(\bar\Psi^{3/4}(\bar\Psi^{1/2}/(nh))^2)\).
    Under \(\nabla^2U\succeq cU^{-1/2}I_d\), \(\bar\Psi=O(d^2)\).
    With a matching upper bound, \(\bar\Psi=O(d)\).</p>
  </details>
  <details id="other-comparisons"><summary>Other metrics and algorithms</summary>
    <p>Each count uses tolerance \(\varepsilon\) in the metric named in its row.
    KL denotes relative entropy. The two modified algorithms use absolute \(W_2\).</p>
    <div class="table-wrap"><table aria-label="Iteration counts for other metrics and algorithms">
      <thead><tr><th scope="col">Source</th><th scope="col">Guarantee and assumptions</th>
        <th scope="col">Iterations</th></tr></thead>
      <tbody>
        <tr><td><a href="https://arxiv.org/pdf/1507.05021#page=15">Durmus and Moulines (2017)</a></td>
          <td>Total variation, convex, fixed linear growth parameters and start offset</td>
          <td>\(\widetilde O(d^5/\varepsilon^2)\)</td></tr>
        <tr><td><a href="https://arxiv.org/pdf/2108.00682#page=13">Durmus and Eberle (2024)</a></td>
          <td>\(W_{p,\rho}\), uniform contraction, bounded second derivative of the drift, polynomial initial distance</td>
          <td>\(\widetilde O(d/\varepsilon)\)</td></tr>
        <tr><td><a href="https://jmlr.org/papers/volume20/18-173/18-173.pdf#page=12">Durmus et al. (2019)</a></td>
          <td>KL of the averaged ULA law, convex, \(W_0=O(\sqrt d)\)</td>
          <td>\(O(d^2/\varepsilon^2)\)</td></tr>
        <tr><td><a href="https://arxiv.org/pdf/2412.17997#page=20">Altschuler and Chewi (2026)</a></td>
          <td>KL of the last iterate, convex \(C^2\), \(W_0=O(\sqrt d)\)</td>
          <td>\(O(d^3/\varepsilon^3)\)</td></tr>
        <tr><td><a href="https://jmlr.org/papers/volume23/20-655/20-655.pdf#page=12">Dalalyan et al. (2022)</a></td>
          <td>Quadratically penalized LMC, \(W_2\), start at zero, \(\int\|y\|^2\pi(dy)=O(d)\)</td>
          <td>\(\widetilde O(d^5/\varepsilon^6)\)</td></tr>
        <tr><td><a href="https://proceedings.mlr.press/v119/rolland20a/rolland20a.pdf#page=6">Rolland et al. (2020)</a></td>
          <td>Double-loop ULA, \(W_2\), projected average, tail bounds on target and initial law</td>
          <td>\(\widetilde O(d^9/\varepsilon^6)\)</td></tr>
      </tbody>
    </table></div>
  </details>
</section>
"""


FINITE = r"""
<section class="section" id="finite-bounds">
  <h2>Sharp bounds from finitely many cold-start laws</h2>
  <article class="proof-step" id="grid">
    <p>Fix \(U,x\) as in Theorem 6. Write \(N(\varepsilon)=N_{U,x}(\varepsilon)\).
    For all sufficiently small \(\varepsilon&gt;0\), the
    <a href="../../docs/modules/UnadjustedLangevin/Convex/FiniteGridCount.html#decl-A1.ula_grid_bounds">finite bounds under Assumption 4</a> are</p>
    \[
       \boxed{G(\varepsilon)\le N(\varepsilon)\le G(\varepsilon-\varepsilon^2)}.
    \]
    <p>To define \(G(s)\), set \(\ell=\log(1/s)\), \(M=\lceil\ell^3/s\rceil\).
    Test each step \(h=j s^4\), \(j\) a positive integer, in
    \([s/\ell,s\ell]\). Take the least \(k\le M\) for which one such step satisfies</p>
    \[
       \max_{k\le n\le M} W_2(\delta_x Q_h^n,\pi)\le s+s^2/2.
    \]
    <p>Both the lower and upper limits of \(\varepsilon N(\varepsilon)/\log(1/\varepsilon)\)
    are unchanged when \(N\) is replaced by \(G\). This holds even if the two
    limits differ. The tests use exact distances between laws. Their evaluation
    may be expensive, and the threshold for sufficiently small tolerances depends on \(U,x\).</p>
    <details><summary>Why the finite tests cover every later iterate</summary>
      <p>Every <a href="../Convex/AsymptoticCountStep.lean">optimal step</a>
      lies between two positive target-dependent multiples of \(s\) for small \(s\).
      Rounding it up to the grid costs at most \(s^2/2\) in \(W_2\) through time \(M\),
      by a <a href="../Convex/StepStability.lean">common-noise coupling</a>.
      This proves the lower bound.</p>
      <p>At any tested step the omitted part of the trajectory increases the maximum
      by at most \(2A e^{-rMh}\). Indeed, both the last tested law and every
      later law are within \(A e^{-rMh}\) of the same invariant law.
      Since \(Mh\ge\ell^2\), the
      <a href="../Convex/FiniteGrid.lean">remainder</a> is at most \(s^2/2\)
      for small \(s\). A passing step gives error at most \(s+s^2\) forever.
      Taking \(s=\varepsilon-\varepsilon^2\) gives the upper bound.
      The <a href="../Convex/FiniteEquivalent.lean">change of tolerance</a>
      preserves both normalized limits.</p>
    </details>
  </article>
  <details class="proof-step" id="score"><summary>A sharper necessary step bound under Assumption 4</summary>
    <p>For any center \(z_0\) put \(I=\int\|\nabla U(y)\|^2\,\pi(dy)\),
    \(S=\int\|y-z_0\|^2\,\pi(dy)\), and</p>
    \[
      b_0=\frac{I}{\sqrt{4I+4Ld+L^2 S}+L\sqrt S}.
    \]
    <p>Every invariant law satisfies
    \(W_2(\pi_h,\pi)\ge b_0\min\{h,1/L\}\). If \(\varepsilon&lt;b_0/L\),
    <a href="../Convex/ScoreBias.lean">every successful fixed step</a>
    satisfies \(h\le\varepsilon/b_0\), including steps outside the range of the
    upper bound. With \(z_0=x_\star\) as in Theorem 6,
    <a href="../Convex/ScoreBiasCount.lean">\(D b_0\ge1\)</a>.</p>
    <p>For a sharper small-step result, set
    \(g_{z_0}(y)=\langle\nabla U(y),y-z_0\rangle\) and
    \(J_{z_0}^2=\int\|Dg_{z_0}(y)\|^2\,\pi(dy)\), using the almost everywhere derivative.
    The <a href="../Convex/ScoreBiasLimit.lean">first variation bound</a> is</p>
    \[
       \liminf_{h\downarrow0}\frac{W_2(\pi_h,\pi)}{h}\ge\frac{I}{2J_{z_0}}.
    \]
    <p>For a quadratic potential, taking \(z_0=x_\star\) in this bound
    <a href="../Convex/ScoreBiasGaussian.lean">attains the exact Gaussian slope</a>.</p>
  </details>
  <details class="proof-step" id="coefficient"><summary>When is there a single leading coefficient?</summary>
    <p>The following sufficient conditions remain to be established in general.
    The Gibbs law in these formulas is an analytical reference. The chain being
    evaluated starts at \(x\). Define</p>
    \[
      F_T(h)=\frac{W_2(\pi Q_h^{\lceil T/h\rceil},\pi)}{h},\qquad
      S_x(h,n)=W_2(\delta_x Q_h^n,\pi Q_h^n).
    \]
    <p>Under Assumption 4, the <a href="../Convex/FiniteResponse.lean">finite-time estimate</a>
    makes \(F_T(h)\) arbitrarily close to \(W_2(\pi_h,\pi)/h\) for all sufficiently
    large \(T\) and small \(h\). Even the existence of fixed-time limits of
    \(F_T\) along arbitrarily large \(T\) implies
    <a href="../Convex/ResponseLimit.lean">existence of a stationary slope</a>.</p>
    <p>Suppose \(W_2(\pi_h,\pi)/h\to b&gt;0\). For \(r&gt;0\) and every
    \(0&lt;\zeta&lt;1\), set
    \(n_\pm=\lceil(1\pm\zeta)\log(1/h)/(rh)\rceil\).
    If \(S_x(h,n_-)/h\to\infty\) and \(S_x(h,n_+)/h\to0\), the
    <a href="../Convex/AsymptoticCountCrossing.lean">two-time criterion</a> gives</p>
    \[
      \lim_{\varepsilon\downarrow0}
        \frac{\varepsilon N(\varepsilon)}{\log(1/\varepsilon)}=\frac br .
    \]
    <p>For arbitrary positive definite Gaussian precision, Lean verifies the
    <a href="../Convex/DiagonalTransientBlock.lean">fixed-time limits</a> and a
    <a href="../Convex/GaussianCriteria.lean">two-sided exponential estimate</a>
    that gives the exact coefficient below.</p>
  </details>
</section>
"""


EXAMPLES = r"""
<section class="section" id="examples">
  <h2><a href="preprint/matching-wasserstein-ula.pdf#nameddest=subsection.9.1">Examples</a></h2>
  <article class="proof-step" id="unit-gaussian">
    <h3>Exactly 150 evaluations, including a target with linear tails</h3>
    <p>Take \(x=0\) and \(\varepsilon=0.01\). Each row gives the
    least count over <em>all</em> positive fixed steps.</p>
    <div class="table-wrap"><table>
      <thead><tr><th>Target potential</th><th>Lower bound</th><th>Upper bound</th><th>Witness step</th></tr></thead>
      <tbody>
        <tr><td><a href="../../docs/modules/UnadjustedLangevin/Convex/ColdCalibration.html#decl-unit_gaussian_from_zero">Gaussian</a> \(\ U(y)=(y-1)^2/2\)</td>
          <td>150</td><td>150</td><td>0.03628</td></tr>
        <tr><td><a href="../../docs/modules/UnadjustedLangevin/Convex/CoreCount.html#decl-huber_from_zero">Huber</a>
          \(\ U(y)=(y-1)^2/2\) for \(|y-1|\le10\), \(10|y-1|-50\) otherwise</td>
          <td>150</td><td>150</td><td>0.03628</td></tr>
      </tbody>
    </table></div>
    <p>The displayed step works at every \(n\ge150\). No step works at every
    \(n\ge149\). The <a href="../Convex/HuberTarget.lean">Huber potential</a>
    is affine on both tails and has no positive strong convexity constant.</p>
    <details><summary>Why changing both tails preserves the exact count</summary>
      <p>The same count holds for every one-dimensional potential satisfying Assumption 4 with
      \(1\)-Lipschitz gradient equal to \(y-1\) on \(|y-1|\le10\).
      For \(0&lt;h\le3/4\), an
      <a href="../Convex/CoreMoment.lean">exponential moment bound</a> gives
      \(\mathbb E e^{\pm5(X_n-1)}\le e^{25}\).
      The <a href="../Convex/CoreResidual.lean">root mean square</a> of
      \(\nabla U(X_n)-(X_n-1)\) is at most \(10^{-6}\) at every iterate.
      The <a href="../Convex/OrbitResidual.lean">comparison of the two errors</a>
      therefore costs at most \(2\cdot10^{-6}\).</p>
      <p>The Gaussian succeeds from 150 at tolerance \(0.009998\), and no
      step succeeds from 149 even at \(0.010002\). These margins cover the
      comparison in both directions. For \(h&gt;3/4\), the fresh noise alone
      contributes \(2h\) to the second moment about 1, ruling out accuracy.</p>
    </details>
    <details><summary>What the coarser Gaussian bounds give</summary>
      <p>For the Gaussian, the <a href="../Convex/RootBenchmark.lean">radial drift bound</a>
      at this tolerance gives 8,291,262,654,903 as a sufficient count.
      The exact result above uses the Gaussian mean and standard deviation.
      On the whole interval \(0&lt;\varepsilon\le0.01\), the
      <a href="../Convex/ColdCalibration.lean">uniform bounds</a> are</p>
      \[
        0.25\le\frac{\varepsilon N_{U,0}(\varepsilon)}{\log(e/\varepsilon)}\le0.27.
      \]
    </details>
  </article>
  <article class="proof-step" id="gaussian-spectrum">
    <h3>Exact leading cost for every positive definite Gaussian precision</h3>
    <p>Let \(U(y)=\tfrac12\langle H(y-x_\star),y-x_\star\rangle\) with \(H\) symmetric
    positive definite. In an orthonormal eigenbasis, let \(\alpha_i\) be
    the eigenvalues and \(u_i\) the coordinates of \(x-x_\star\). Define</p>
    \[
      b=\frac{\sqrt{\operatorname{tr}H}}4,\qquad
      r_x=\min_i\begin{cases}\alpha_i &amp; u_i\ne0,\\2\alpha_i &amp; u_i=0.\end{cases}
    \]
    <p>For every fixed \(H,x_\star,x\), the
    <a href="../../docs/modules/UnadjustedLangevin/Convex/DiagonalPrecision.html#decl-bias_limit">stationary bias</a>
    and <a href="../../docs/modules/UnadjustedLangevin/Convex/DiagonalPrecision.html#decl-count_limit">optimal count</a>
    satisfy</p>
    \[
      \lim_{h\downarrow0}\frac{W_2(\pi_h,\pi)}{h}=b,\qquad
      \lim_{\varepsilon\downarrow0}\frac{\varepsilon N_{U,x}(\varepsilon)}
        {\log(1/\varepsilon)}=\frac{b}{r_x}.
    \]
    <p>A nonzero mean displacement in direction \(i\) decays at rate \(\alpha_i\).
    When it vanishes, the variance error in that direction decays at twice the rate.
    The <a href="../Convex/DiagRateCount.lean">finite bounds</a> and
    <a href="../Convex/DiagRateOptimal.lean">optimal step asymptotics</a>
    are proved in eigenvector coordinates.</p>
  </article>
  <article class="proof-step" id="gaussian">
    <h3>Why the target scale matters</h3>
    <p>For \(H=\alpha I\), \(\|x_\star\|=1\), and \(x=0\), the coefficient is
    \(\sqrt{d/\alpha}/4\). Fixing \(\alpha=1\) recovers the
    \(\sqrt d/4\) coefficient. Allowing \(\alpha\downarrow0\) makes the
    <a href="../Convex/ColdBudgetSup.lean">count unbounded</a> even at fixed
    \(d,x,\varepsilon\) and with common gradient Lipschitz bound 1.
    Normalizing \(Z\) by an additive constant leaves ULA unchanged.</p>
    <details id="exponential-example"><summary>A family with exponential cost in dimension</summary>
      <p>For \(d\ge2\), take mean \(e_2\), covariance
      \(\operatorname{diag}(4^d,1,\ldots,1)\) and \(x=0\).
      For \(0&lt;\varepsilon\le1\), the
      <a href="../Convex/ColdGaussianSharpUpper.lean">matching bounds</a> are</p>
      \[
        F_d/160\le N_{U_d,0}(\varepsilon)\le 11F_d,\qquad
        F_d=\frac{4^d\sqrt d}{\varepsilon}\log\frac{2^d}{\varepsilon}.
      \]
      <p>The variance in the first direction grows as \(4^d\).
      This example concerns a changing target scale.</p>
    </details>
  </article>
  <details class="proof-step" id="inverse-problems"><summary>An inverse problem with linear tails</summary>
    <p>For linear \(A\) and \(\lambda&gt;0\), the potential
    \(U(y)=\tfrac12\|Ay-z\|^2+\lambda\sqrt{1+\|y\|^2}\) satisfies
    <a href="../../docs/modules/UnadjustedLangevin/Convex/InverseProblems.html">Assumption 4</a>
    with gradient Lipschitz bound \(\|A\|_{\rm op}^2+\lambda\).
    It grows linearly along each nonzero null direction of \(A\).</p>
  </details>
</section>
"""


PROOF = r"""
<section class="section" id="mathematical-proof">
  <h2>Proof of Theorem 6</h2>
  <article class="proof-step" id="stationary-quadrature">
    <h3><a href="preprint/matching-wasserstein-ula.pdf#nameddest=subsection.8.1">Stationary bias and upper bounds</a></h3>
    <p>Every positive level \(b\) gives an
    <a href="../../docs/modules/UnadjustedLangevin/Convex/RootRadius.html#decl-convex_ula_root_radius">enclosing radius</a> \(R_b\) for the sublevel
    \(U\le\min U+b\). The slope \(b/R_b\) gives a radial drift estimate.
    <a href="../Convex/RootSetup.lean">Taking a fractional power</a> of the exponential
    weight reduces its second moment bound to \(e^4\).</p>
    <p>Reversibility of the stationary diffusion gives a
    <a href="../../docs/modules/UnadjustedLangevin/Convex/GridQuadrature.html">fourth-moment quadrature estimate</a>.
    <a href="../Convex/RootSecant.lean">Synchronous coupling</a> propagates the
    resulting <a href="../../docs/modules/UnadjustedLangevin/Convex/StationaryBlock.html#decl-convex_ula_gibbs_weighted_block_defect">\(O(h)\) block error</a>.</p>
    <p>For the reverse inequality set \(g_{x_\star}(y)=\langle y-x_\star,\nabla U(y)\rangle\),
    with \(x_\star\) a minimizer. Integration by parts for the
    <a href="../../docs/modules/UnadjustedLangevin/Convex/LowerBias.html#decl-convex_gibbs_integral_radial_score">Gibbs law</a>
    and stationarity of the <a href="../../docs/modules/UnadjustedLangevin/Convex/LowerBias.html#decl-convex_ula_invariant_radial_score">ULA second moment</a>
    give</p>
    \[
      \int g_{x_\star}\,d\pi=d,\qquad
      \int g_{x_\star}\,d\pi_h=d+\frac h2\int\|\nabla U\|^2\,d\pi_h .
    \]
    <p>For small \(h\), the second moment about \(x_\star\) stays bounded under \(\pi_h\).
    Cauchy–Schwarz in the second identity therefore bounds the gradient integral
    away from zero. Under a coupling the difference of the two left sides is at most
    a constant times the root mean square distance, by Lipschitz continuity of \(\nabla U\).
    Minimizing over couplings yields the
    <a href="../../docs/modules/UnadjustedLangevin/Convex/LowerBias.html#decl-convex_ula_invariant_wasserstein2_lower">stationary lower bound</a>
    \(c_bh\).</p>
    <p>For the transient we <a href="../Convex/RootOscillation.lean">contract differences
    of expectations</a> and <a href="../Convex/RootTransport.lean">couple the residual mass</a>.
    The resulting <a href="../../docs/modules/UnadjustedLangevin/Convex/RootMixing.html#decl-convex_ula_sublevel_control">error bound</a> is
    \(Ae^{-rnh}+Bh\). Only \(A\) depends on the prescribed start. For each
    \(0&lt;h\le h_0\) with \(Bh&lt;\varepsilon\), the sufficient count is</p>
    \[
      N(h)=\left\lceil\frac{\max\{0,\log(A/(\varepsilon-Bh))\}}{rh}\right\rceil .
    \]
    <details><summary>Optimizing the sufficient count and computing the upper coefficient</summary>
    <p>For \(0&lt;\varepsilon&lt;A\), the step
    <a href="../Convex/RootOptimalStep.lean">minimizing this bound</a> is
    \(\min\{h_0,h_*\}\), where \(0&lt;h_*&lt;\varepsilon/B\) solves
    \(\log(A/(\varepsilon-Bh_*))=Bh_*/(\varepsilon-Bh_*)\).
    The <a href="../Convex/RootLargeStep.lean">two remaining cases</a> cover
    \(\varepsilon\ge A\).</p>
    <p>For a <a href="../Convex/ColdUpper.lean">single coefficient on an interval</a>,
    fix \(0&lt;u\le\varepsilon_0\) and allocate a fraction \(0&lt;\theta&lt;1\) of the
    tolerance to bias. Write \(\ell(u)=1+\log(1/u)\) and \(J=\max\{u/h_0,B/\theta\}\).
    The step \(h=\varepsilon/J\) gives, including integer rounding,</p>
    \[
      c_+=\frac{u}{\ell(u)}
       +\frac{J}{r}\max\!\left\{1,
       \frac{\log(A/((1-\theta)u))}{\ell(u)}\right\}.
    \]
    <p>Taking \(u=\varepsilon_0\) covers the whole interval in Theorem 6.</p>
    </details>
  </article>
  <article class="proof-step" id="cold-lower">
    <h3><a href="preprint/matching-wasserstein-ula.pdf#nameddest=subsection.8.2">Cold-start lower bounds</a></h3>
    <p>Take \(0&lt;\varepsilon\le\varepsilon_0\). A successful step keeps the second
    moment about \(x_\star\) below \((R+\varepsilon)^2\) from iteration \(N\) onwards.
    Expanding the update gives</p>
    \[
      \mathbb E\|X_{n+1}-x_\star\|^2-\mathbb E\|X_n-x_\star\|^2
      =2h(d-\mathbb E g_{x_\star}(X_n))+h^2\mathbb E\|\nabla U(X_n)\|^2 .
    \]
    <p>Coupling \(X_n\) with the Gibbs law controls the first term.
    For \(h&gt;D\varepsilon\) the positive term forces a uniform increase
    at every later step, contradicting boundedness. Hence
    <a href="../../docs/modules/UnadjustedLangevin/Convex/ColdWindow.html#decl-convex_ula_cold_window">\(h\le D\varepsilon\)</a>.
    The time needed to <a href="../../docs/modules/UnadjustedLangevin/Convex/ColdSpread.html#decl-convex_ula_cold_spread">build up variance</a> gives</p>
    \[
      Nh\ge\frac{(\sqrt{d/L}-\varepsilon)^2}{2d}
       \ge W:=\frac{(\sqrt{d/L}-\varepsilon_0)^2}{2d}.
    \]
    <p><strong>Where does the logarithm come from?</strong>
    At a short fixed time, a chain started near \(x\) still has high probability of being close to \(x\).
    A <a href="../../docs/modules/UnadjustedLangevin/Convex/ColdBump.html#decl-convex_ula_cold_bump_explicit">tent function</a>
    supported in a small ball about \(x\), divided by its Gibbs integral, detects this
    local excess. We follow its correlation over successive blocks of Euler steps.
    The <a href="../../docs/modules/UnadjustedLangevin/Convex/ColdSymmetry.html#decl-cold_ula_symmetry">one-step symmetry estimate</a>
    bounds the cost of interchanging two tests \(u,v\) whose absolute values and
    Lipschitz constants are at most \(M\). For \(0&lt;h\le1\),</p>
    \[
      \left|\int u Q_hv\,d\pi-\int v Q_hu\,d\pi\right|\le C M^2h^{3/2}.
    \]
    <p>Over a block of fixed duration this costs \(O(M^2\sqrt h)\).
    Applying the estimate to the square of the centered test propagated by the chain gives
    a <a href="../../docs/modules/UnadjustedLangevin/Convex/ColdCorrelation.html#decl-cold_correlation">geometric lower bound</a>
    up to the accumulated symmetry error. Choosing the support radius in terms of the
    number of blocks, persistent accuracy forces \(Nh\) to grow at least as
    \(\log(1/\varepsilon)\). This argument also works when \(\nabla U(x)=0\).</p>
    <details><summary>Computing the lower coefficient</summary>
    <p>Let \(\tau&gt;0\) be the <a href="../../docs/modules/UnadjustedLangevin/Convex/ColdStay.html#decl-coldStayTime">short time interval</a>
    used for this test. For \(h\le\tau/99\), each block contains
    \(m=\lceil\tau/h\rceil\) steps. With \(j=\lfloor N/(2m)\rfloor\) we have
    \(2j\tau\le Nh\). The
    <a href="../../docs/modules/UnadjustedLangevin/Convex/ColdNecessary.html#decl-convex_ula_cold_lower_explicit">lower bound proof</a>
    gives explicit \(P,\Lambda&gt;1\) such that \(1\le P\Lambda^j\sqrt{\varepsilon}\).
    For \(h&gt;\tau/99\), the step bound implies \(1/\varepsilon\le99D/\tau\).
    <a href="../../docs/modules/UnadjustedLangevin/Convex/ColdInterpolate.html#decl-cold_interpolate">Combining the two cases</a>
    with \(Nh\ge W\) gives</p>
    \[
      \begin{aligned}
       I&=1+\max\{0,2\log P,\log(99D/\tau)\},\\
       c_-&=\frac{1}{D(I/W+\log(\Lambda)/\tau)}.
      \end{aligned}
    \]
    </details>
    <p>In particular \(Nh\ge Dc_-\log(e/\varepsilon)\). Dividing by \(h\le D\varepsilon\)
    proves the count bound. Conversely, at a fixed small step, any sufficiently small
    successful tolerance must dominate both \(h/D\) and \(e\exp(-Nh/(Dc_-))\).
    This gives the <a href="../../docs/modules/UnadjustedLangevin/Convex/ColdEnvelope.html#decl-cold_tail_lower">lower bound on persistent error</a>
    after adjusting constants for larger tolerances.</p>
  </article>
  <details class="proof-step" id="reference"><summary>Comparing the actual gradient along a cold trajectory</summary>
    <p>Let \(V(y)=\alpha\|y-x_\star^V\|^2/2\) with \(\alpha&gt;0\).
    Its minimizer \(x_\star^V\) need not minimize \(U\). Suppose for every \(0&lt;h\le H\le1/\alpha\) and all \(n\) that</p>
    \[
       \left(\mathbb E\|\nabla U(X_n)-\alpha(X_n-x_\star^V)\|^2\right)^{1/2}\le M .
    \]
    <p>Using <a href="../Convex/ColdComparison.lean">the same noise</a> in both
    chains bounds their distance by \(M/\alpha\). Taking long times and
    small steps gives the same bound on the distance between their targets.
    Thus <a href="../Convex/OrbitResidual.lean">their errors differ by at most
    \(2M/\alpha\)</a> at each iterate. This is how the Huber count is certified.</p>
  </details>
</section>
"""


VERIFICATION = r"""
<section class="section" id="verification">
  <h2>Lean audit</h2>
  <p>The <a href="../Convex/ColdTheorem.lean">main proof</a> combines
  <a href="../Convex/RootData.lean">explicit stationary bounds</a>
  and the <a href="../Convex/RootCount.lean">step and count estimates</a>
  with the <a href="../Convex/ColdMatching.lean">optimal count over all fixed steps</a>.</p>
  <p>The <a href="../Check.lean">axiom audit</a> includes the finite bounds,
  the Gaussian limits, and the exact Huber count.</p>
  <pre class="commands"><code>lake build UnadjustedLangevin
lake env lean UnadjustedLangevin/Check.lean</code></pre>
</section>
"""


NODES = [
    ('RootRadius', 'convex_ula_root_radius', 'Sublevel geometry', 'From a finite integral to linear growth', []),
    ('LowerBias', 'convex_ula_invariant_wasserstein2_lower', 'Stationary lower bound', 'Compare the two radial identities', []),
    ('StationaryBlock', 'convex_ula_gibbs_weighted_block_defect', 'Stationary quadrature', 'Bound the accumulated gradient error', []),
    ('ColdWindow', 'convex_ula_cold_window', 'Necessary step size', 'Use accuracy at every later iterate', ['LowerBias']),
    ('ColdCorrelation', 'cold_correlation', 'A localized test', 'Track its correlation across blocks', []),
    ('RootMixing', 'convex_ula_sublevel_control', 'Convergence from a point', 'Control both transient and bias', ['RootRadius', 'LowerBias', 'StationaryBlock']),
    ('ColdNecessary', 'convex_ula_cold_lower_explicit', 'Necessary elapsed time', 'Recover the logarithmic factor', ['ColdWindow', 'ColdCorrelation']),
    ('ColdTheorem', 'A1.ula_bounds', 'Theorem 6', 'Optimize over every positive fixed step', ['ColdNecessary', 'RootMixing']),
    ('FiniteGridCount', 'A1.ula_grid_bounds', 'Finite tests', 'Preserve the leading constants', ['ColdTheorem']),
]


def convex_ula_document(sources, parsed):
    math = HELPERS.render_mathematics([OVERVIEW, STATEMENT, RELATED, FINITE, EXAMPLES, PROOF, VERIFICATION])
    nodes = [
        dict(id=module, file=f'UnadjustedLangevin/Convex/{module}.lean',
             href=f'docs/modules/UnadjustedLangevin/Convex/{module}.html#decl-{name}',
             row=i//3, col=i%3, title=title, detail=detail, parents=parents, final=module == 'ColdTheorem')
        for i, (module, name, title, detail, parents) in enumerate(NODES)
    ]
    context = (
        "import UnadjustedLangevin.Convex.ColdA1\n"
        "import UnadjustedLangevin.Convex.ColdExplicit\n\n"
        "noncomputable section\n"
        "open MeasureTheory Set\n"
        "open scoped ENNReal NNReal\n\n"
        "namespace ULA.Convex\n\n"
        "variable {d : ℕ} [NeZero d]\n"
        'local notation "E" => EuclideanSpace ℝ (Fin d)'
    )
    body = (
        math(OVERVIEW)
        + '<section class="section" id="main-results">'
        '<h2><a href="preprint/matching-wasserstein-ula.pdf#nameddest=subsection.4.1">Theorem 6 · Upper and lower bounds under Assumption 4</a></h2>'
        '<div id="lean-statements">'
        + toolbar()
        + '<article class="proof-step" id="lean-first-order">'
        '<div class="pair"><div class="math-pane"><div class="pane-label">Mathematical statement</div>'
        + math(STATEMENT)
        + '</div><div class="lean-pane"><div class="pane-label">Exact Lean statement</div>'
        '<details class="statement-context"><summary>Imports and notation</summary>'
        + commands(context, 'lean-first-order-context', 'Copy Lean') + '</details>'
        '<p>Definitions · <a href="../Convex/ColdA1.lean"><code>A1</code></a> · '
        '<a href="../Convex/ColdEnvelope.lean"><code>coldUlaTailError</code></a> · '
        '<a href="../Convex/ColdMatching.lean"><code>coldUlaCounts</code> and <code>coldUlaOptimalCount</code></a></p>'
        '<p><a href="../Convex/ColdTheorem.lean"><code>A1.ula_explicit</code></a> gives the '
        'coefficients and accuracy threshold used in the count bound below.</p>'
        '<p><a href="../../docs/modules/UnadjustedLangevin/Convex/ColdTheorem.html#decl-A1.ula_bounds">Full proof with Lean</a> · '
        '<a href="../Convex/ColdTheorem.lean">Source and notation</a></p>'
        + declaration_header(THEOREM_SOURCE, THEOREM_NAME, sources, parsed, CONVEX_ULA_PAGE)
        + '</div></div></article></div></section>'
        + math(RELATED)
        + math(FINITE)
        + math(EXAMPLES)
        + math(PROOF)
        + '<section class="section" id="proof-map"><h2>Proof map</h2>'
        + proof_diagram(nodes, CONVEX_ULA_PAGE, math, 'Convexity and persistent error')
        + '</section>' + math(VERIFICATION)
        + citation_panel(None, None, None, CONVEX_ULA_PAGE)
    )
    return shell(CONVEX_ULA_PAGE, TITLE, body)
