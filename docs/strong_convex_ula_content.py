"""Project 11. Matching Wasserstein bounds for strongly convex potentials."""

from build_site import HELPERS, commands, declaration_header, proof_diagram, shell, toolbar, ula_preprint_details
from report_citations import citation_panel

STRONG_ULA_PAGE = 'UnadjustedLangevin/exposition/strong-convex.html'
TITLE = 'Unadjusted Langevin under Strong Convexity · Matching Bounds'
SOURCE = 'UnadjustedLangevin/StrongConvex/'
ATLAS = '../../docs/modules/' + SOURCE

INTRO = r"""
<header class="hero">
  <div class="eyebrow">Project 11 · Absolute Wasserstein error</div>
  <h1>Unadjusted Langevin under Strong Convexity</h1>
  <p class="subtitle">How small must the step be, and how many gradient evaluations does ULA need from a given starting point?</p>
  <p>Every target in this class has stationary bias of order \(h\sqrt d\).
  This forces a cost of at least order \(\sqrt d/\varepsilon\) from
  <strong>any point</strong>. In the worst case, for a fixed mode \(x_\star\) and any prescribed
  start \(x_0\), the matching upper and lower bounds have order</p>
  \[\frac{\sqrt d}{\varepsilon}\log\!\left(\frac{\sqrt d+\|x_0-x_\star\|}{\varepsilon}\right).\]
  <p>The logarithm is necessary even when the chain starts at the mode. Its role for a single
  fixed target is treated separately below.</p>
  """ + ula_preprint_details(STRONG_ULA_PAGE, 2, 1, 2) + r"""
</header>
<nav class="jump-nav" aria-label="On this page">
  <a href="#main-results">Theorem 1</a>
  <a href="#lean-statements">Statements</a>
  <a href="#fixed-target">Fixed target</a>
  <a href="#matching">Matching bounds</a>
  <a href="#constants">Constants</a>
  <a href="#mathematical-proof">Proof</a>
  <a href="#related-work">Literature</a>
  <a href="#proof-map">Proof map</a>
  <a href="#verification">Verify in Lean</a>
  <a href="strict-convex.html">12 · Strict convexity</a>
  <a href="convex.html">13 · Convexity</a>
</nav>
<section class="section" id="main-results">
  <h2>Assumptions and results</h2>
  <div class="paper-assumption" id="assumption-a1">
    <p><strong>Assumption 1.</strong> Let \(d\ge1\). The potential \(U:\mathbb R^d\to\mathbb R\) is differentiable.
    For \(m,L\gt0\), the function \(U-m\|\cdot\|^2/2\) is convex and the gradient \(g=\nabla U\) satisfies
    \(\|g(x)-g(y)\|\le L\|x-y\|\) for all \(x,y\).</p>
  </div>
  <p>Quadratic growth gives a unique minimizer \(x_\star\) and a finite positive normalizing constant
  for \(\pi(dy)=Z^{-1}e^{-U(y)}\,dy\).
  <a href="../../docs/modules/UnadjustedLangevin/StrongConvex/Contraction.html#decl-A1.target">Proof of these consequences</a>.
  In dimension comparisons \(m,L\) stay fixed. No bound on the initial distance is needed.</p>
  <h3>What counts as success?</h3>
  <p>Choose \(X_0=x_0\) anywhere in \(\mathbb R^d\), a constant \(h\gt0\) and independent
  standard Gaussian vectors \(\xi_n\). The transition \(Q_h\) costs one gradient evaluation.</p>
  \[X_{n+1}=X_n-hg(X_n)+\sqrt{2h}\,\xi_{n+1}.\]
  <p>Write \(W_2\) for absolute Euclidean Wasserstein distance of order two.
  For \(\varepsilon\gt0\) the optimal count is</p>
  \[N_{U,x_0}(\varepsilon)=\min\left\{N\in\mathbb N:\exists h\gt0,
  \sup_{n\ge N}W_2(\delta_{x_0}Q_h^n,\pi)\le\varepsilon\right\}.\]
  <p>The same step must work at every subsequent iterate. For a standard Gaussian started
  at zero, \(h=1/2\) gives an exact first sample, yet the second has covariance \(5I_d/4\).
  <a href="../../docs/modules/UnadjustedLangevin/StrongConvex/Counts.html#decl-single_hit">Proof of this example</a>.</p>
  <h3>Theorem 1 · Bounds for every target</h3>
  <p>Under <a href="#assumption-a1">Assumption 1</a>, set
  \(b=m^{3/2}/(2(m+L))\) and \(H=\min\{1,1/L\}\).
  The positive constants <a href="#constants">\(B,C\)</a> depend only on \(m,L\).
  For \(0\lt h\le H\) there is a unique invariant law \(\pi_h\) and</p>
  \[b h\sqrt d\le W_2(\pi_h,\pi)\le B h\sqrt d.\]
  <p>Every successful step satisfies \(h\le\varepsilon/(b\sqrt d)\), even for an arbitrary
  initial probability. For every point \(x_0\) and
  \(0\lt\varepsilon\le\sqrt d\min\{1,b/L,1/(2\sqrt L)\}\),</p>
  \[\frac{b\sqrt d}{8L\varepsilon}\le N_{U,x_0}(\varepsilon)\le
  C\frac{\sqrt d}{\varepsilon}\left(1+\log\frac{\sqrt d+\|x_0-x_\star\|}{\varepsilon}\right).\]
  <h3>Theorem 2 · When is the logarithm necessary?</h3>
  <p>For a <a href="#fixed-target">fixed target and start</a>, the exact order as
  \(\varepsilon\downarrow0\) is \(\varepsilon^{-1}\log(1/\varepsilon)\), with constants allowed to depend on the target.
  For the <a href="#matching">worst case</a> at \(m=1/4,L=1\) and prescribed mode,
  the logarithm in the upper bound is necessary with a dimension-independent coefficient.
  These two statements have different quantifiers.</p>
  <p>The Lean statements below use <code>ULA.StrongConvex.A1</code> for Assumption 1
  and <code>c</code> for the minimizer \(x_\star\).</p>
</section>
"""

RESULTS = [
    ('bias', 'Theorem 1 · Stationary bias and convergence', 'Counts', 'A1.point_bounds', r"""
      <p>For \(0\lt h\le H\), the unique stationary law has error between
      \(bh\sqrt d\) and \(Bh\sqrt d\). At each \(n\ge0\) the distance to that law satisfies</p>
      \[W_2(\delta_{x_0}Q_h^n,\pi_h)\le
        \big(\|x_0-x_\star\|+\sqrt{2d/m}\big)e^{-mnh}.\]
      <p>The existence, uniqueness and convergence estimates extend to \(h\le1/L\).
      The <a href="../../docs/modules/UnadjustedLangevin/StrongConvex/Bias.html#decl-stationary_bias_lower">lower bias bound</a>
      applies to any invariant probability at any positive step.</p>"""),
    ('step', 'Theorem 1 · A necessary step size', 'Necessary', 'A1.step_cap', r"""
      <p>Suppose \(\mu\) is any initial probability and all marginals from \(N\) onwards
      are within \(\varepsilon\gt0\) of the target. Then</p>
      \[h\le\frac{2(m+L)\varepsilon}{m^{3/2}\sqrt d}.\]
      <p>No stability restriction is imposed in advance. The proof uses the second moment
      of the accurate marginals and works without a moment assumption on \(\mu\).</p>"""),
    ('count', 'Theorem 1 · The count from any point', 'Counts', 'A1.count_bounds', r"""
      <p>In the tolerance range of Theorem 1, a point mass needs at least \(1/(8Lh)\)
      steps to spread. The step restriction gives</p>
      \[N_{U,x_0}(\varepsilon)\ge\frac{b\sqrt d}{8L\varepsilon}.\]
      <p>The upper bound holds for all \(0\lt\varepsilon\le\sqrt d\).
      With \(D_0=\sqrt d+\|x_0-x_\star\|\) it reads</p>
      \[N_{U,x_0}(\varepsilon)\le C\frac{\sqrt d}{\varepsilon}
        \big(1+\log(D_0/\varepsilon)\big).\]"""),
    ('fixed-target', 'Theorem 2 · Fix the dimension, target and start', 'Counts', 'A1.fixed_target', r"""
      <p>The minimum exists for every \(\varepsilon\gt0\). As \(\varepsilon\downarrow0\),</p>
      \[N_{U,x_0}(\varepsilon)=\Theta_{d,U,x_0}
          \left(\frac{\log(1/\varepsilon)}{\varepsilon}\right).\]
      <p>The constants in this comparison can vary with the target. The uniform
      lower bound in Theorem 1 has a different purpose. It keeps the dependence on
      dimension explicit for every target.</p>"""),
    ('matching', 'Theorem 2 · Fix the mode and take the worst case', 'Counts', 'matching_from_point', r"""
      <p>Let \(\mathcal S_d(x_\star)\) contain all potentials satisfying Assumption 1 with \(m=1/4,L=1\)
      and mode \(x_\star\). For any \(x_\star,x_0\) and \(0\lt\varepsilon\le\sqrt d/32\), put</p>
      \[F=\frac{\sqrt d}{\varepsilon}\log\frac{\sqrt d+\|x_0-x_\star\|}{\varepsilon}.\]
      <p>Then, with \(C\) evaluated at these parameters,</p>
      \[\frac F{32}\le\sup_{U\in\mathcal S_d(x_\star)}N_{U,x_0}(\varepsilon)\le 2CF.\]
      <p>The Gaussian with mean \(x_\star\) and identity covariance supplies the lower bound for every starting point.</p>"""),
]

CONSTANTS = r"""
<section class="section" id="constants">
  <h2>Step size and constants</h2>
  <p>For \(0\lt\varepsilon\le\sqrt d\), set \(D_0=\sqrt d+\|x_0-x_\star\|\) and</p>
  \[\begin{aligned}
  A&=1+\sqrt{2/m},\\
  G&=L\big((3L^2)^{1/4}+\sqrt2\,3^{1/4}\big),\\
  B&=\frac{4\sqrt2(1+2L)G}{1-e^{-m}},\\
  C&=1+\frac{\max\{1/H,2B\}\max\{1,\log(2A)\}}{m}.
  \end{aligned}\]
  <p>One sufficient choice is</p>
  \[h=\min\left\{H,\frac{\varepsilon}{2B\sqrt d}\right\},\qquad
  N=\left\lceil\frac1{mh}\log\frac{A D_0}{\varepsilon-Bh\sqrt d}\right\rceil.\]
  <p>The step uses only \(d,m,L,\varepsilon\). The count includes the actual displacement of
  the prescribed start. Since \(Bh\sqrt d\le\varepsilon/2\), at least half of the tolerance is
  available for convergence to the stationary law.
  <a href="../../docs/modules/UnadjustedLangevin/StrongConvex/Counts.html#decl-A1.sufficient_from_point">Proof of sufficiency and integer rounding</a>.</p>
</section>
"""

PROOF = r"""
<section class="section" id="mathematical-proof">
  <h2>Proof</h2>
  <h3>1. A radial test detects the stationary bias</h3>
  <p>Put \(J(x)=\langle x-x_\star,g(x)\rangle\). Since \(g(x_\star)=0\), strong convexity and
  Cauchy–Schwarz give \(J(x)\ge m\|x-x_\star\|^2\) and \(\|g(x)\|^2\ge mJ(x)\).
  Integration by parts against \(e^{-U}\) gives
  \(\mathbb E_\pi J=d\) and hence \(\mathbb E_\pi\|Y-x_\star\|^2\le d/m\).</p>
  <p>For \(X\sim\nu\) let \(a=\mathbb E J(X)\), \(q^2=\mathbb E\|g(X)\|^2\) and
  \(M=\mathbb E\|X-x_\star\|^2\). Write \(M^+\) for the same moment after one update.
  Expanding the square and using the centered, independent noise gives</p>
  \[M^+-M=2h(d-a)+h^2q^2.\]
  <p>For any coupling with \(Y\sim\pi\), expand \(J(X)-J(Y)\) as the sum of
  \(\langle X-Y,g(X)\rangle\) and \(\langle Y-x_\star,g(X)-g(Y)\rangle\).
  Cauchy–Schwarz and the Lipschitz bound, followed by the infimum over couplings, give</p>
  \[a-d\le (q+L\sqrt{d/m})W_2(\nu,\pi).\]
  <p>At stationarity, \(a-d=hq^2/2\) and \(q^2\ge ma\ge md\).
  The ratio \(q^2/(q+L\sqrt{d/m})\) is increasing for \(q\ge0\).
  Substitution gives \(W_2(\nu,\pi)\ge bh\sqrt d\).
  If the second moment is infinite, the distance to \(\pi\) is infinite.
  <a href="../../docs/modules/UnadjustedLangevin/StrongConvex/Bias.html#decl-radial_gap_le">Coupling argument</a>.</p>

  <h3>2. Persistent accuracy forces the step size</h3>
  <p>A successful tail gives \(\sqrt{M_n}\le\sqrt{d/m}+\varepsilon\) at all times \(n\ge N\).
  Suppose \(h\gt H_\varepsilon=\varepsilon/(b\sqrt d)\). If \(a\le d\), then
  \(0\le a\le d\) and \(q^2\ge ma\) give an increase of at least
  \(h\min\{2d,hmd\}\). If \(a\gt d\), the coupling inequality and
  \(q\ge\sqrt{md}\) give \(2(a-d)\le H_\varepsilon q^2\).
  Either way,</p>
  \[M_{n+1}-M_n\ge h\min\{2d,(h-H_\varepsilon)md\}\gt0.\]
  <p>Summing over the tail contradicts its bounded second moments. This proves the restriction
  without assuming convergence of the chain.
  <a href="../../docs/modules/UnadjustedLangevin/StrongConvex/Necessary.html#decl-moment_growth">The two cases</a>.</p>

  <h3>3. A point needs time to spread</h3>
  <p>In the stated tolerance range the step restriction implies \(h\le1/L\).
  Run the deterministic iteration \(z_{n+1}=T_h(z_n)\), where \(T_h(x)=x-hg(x)\)
  and \(z_0=x_0\). Nonexpansivity and centering of the noise give
  \(\mathbb E\|X_N-z_N\|^2\le2Nhd\).
  At the mean \(\bar y\) of \(\pi\), integration by parts gives
  \(d=\mathbb E_\pi\langle Y-\bar y,g(Y)-g(\bar y)\rangle\le
  L\mathbb E_\pi\|Y-\bar y\|^2\).
  Replacing the mean by \(z_N\) can only increase the second moment.
  Thus the triangle inequality in any coupling gives</p>
  \[\sqrt{2Nhd}\ge\sqrt{d/L}-\varepsilon\ge\tfrac12\sqrt{d/L}.\]
  <p>Combine \(Nh\ge1/(8L)\) with the step restriction.
  <a href="../../docs/modules/UnadjustedLangevin/StrongConvex/Necessary.html#decl-A1.count_lower">Point-start lower bound</a>.</p>

  <h3>4. Contraction and the stationary upper bound</h3>
  <p>For \(0\lt h\le1/L\), the gradient map \(T_h\) has Lipschitz constant at most \(1-mh\).
  Sharing the noise contracts every coupling. Iteration gives a factor at most \(e^{-mnh}\).
  Starting at the mode, the second moment about the mode stays below \(2d/m\).
  Tightness of the time averages and continuity of the kernel give an invariant probability.
  Coupling stationary copies with the same noise gives uniqueness, and coupling to a point
  gives the transient in Theorem 1.
  <a href="../../docs/modules/UnadjustedLangevin/StrongConvex/Mixing.html#decl-A1.invariant">Existence and uniqueness</a>.</p>
  <p>Now \(h\le H\). Take \(k=\lceil1/h\rceil\), so \(1\le kh\le2\).
  Start from the target and use the same Brownian increments as a stationary Langevin
  diffusion \(Y\). The integrated gradient error is</p>
  \[E_j=\sum_{i=0}^{j-1}\int_{ih}^{(i+1)h}\big(g(Y_s)-g(Y_{ih})\big)\,ds.\]
  <p>On a finer grid the gradient increments split into forward and reverse
  martingale differences and a telescoping prediction error. Reversibility supplies the reverse
  prediction. Summing before taking norms gives \(\|E_j\|_{L^4}\le4\sqrt2 Gh\sqrt d\)
  for \(j\le k\). Subtract \(E_j\) from the difference \(X_j-Y_{jh}\).
  Each update increases the norm of this corrected difference by at most \(hL\|E_j\|\).
  Restoring \(E_k\) costs one more copy of the bound. Thus</p>
  \[W_2(\pi Q_h^k,\pi)\le 4\sqrt2(1+2L)Gh\sqrt d.\]
  <p>Using invariance on one side and contraction over the whole block on the other gives</p>
  \[W_2(\pi_h,\pi)\le e^{-m}W_2(\pi_h,\pi)+4\sqrt2(1+2L)Gh\sqrt d.\]
  <p>Move the first term to the left. The resulting bias bound and the transient give the
  <a href="#constants">sufficient count</a>.
  <a href="../../docs/modules/UnadjustedLangevin/Convex/RelativeBias.html#decl-convex_ula_gibbs_unweighted_block_defect">Block estimate</a>
  · <a href="../../docs/modules/UnadjustedLangevin/StrongConvex/Mixing.html#decl-A1.bias_upper">Stationary upper bound</a>.</p>

  <h3>5. The logarithm at one fixed target</h3>
  <p>The <a href="convex.html#cold-lower">localized test in Project 13</a> retains a positive
  correlation with the start. For some \(a,r\gt0\) depending on the target and point,
  the resulting estimate for every \(0\lt h\le H\) is</p>
  \[\sup_{n\ge N}W_2(\delta_{x_0}Q_h^n,\pi)\ge a(h+e^{-rNh}).\]
  <p>For \(\varepsilon\le bH\sqrt d\), the necessary step lies in this range.
  Success therefore requires \(N\ge b\sqrt d\log(a/\varepsilon)/(r\varepsilon)\)
  whenever \(\varepsilon\lt a\). Together with the upper bound this proves the fixed-target order.
  <a href="../../docs/modules/UnadjustedLangevin/StrongConvex/Counts.html#decl-A1.envelope">Two-sided bounds on the tail</a>
  · <a href="../../docs/modules/UnadjustedLangevin/Convex/ColdTheorem.html#decl-A1.ula_bounds">Convex theorem</a>.</p>

  <h3>6. A Gaussian forces the worst-case logarithm</h3>
  <p>Take \(U(z)=\|z-x_\star\|^2/2\). Success forces \(0\lt h\lt2\) because the variance
  otherwise diverges. The mean displacement is \((1-h)^n(x_0-x_\star)\) and the covariance is \(v_n I_d\), with</p>
  \[v_n=\frac{1-(1-h)^{2n}}{1-h/2},\qquad
    W_2^2(\delta_{x_0}Q_h^n,\pi)=(1-h)^{2n}\|x_0-x_\star\|^2+d(\sqrt{v_n}-1)^2.\]
  <p>Taking the limit along a successful tail gives \(h\le4\varepsilon/\sqrt d\le1/8\).
  At step \(N\), the mean term bounds \((1-h)^N\|x_0-x_\star\|\) by \(\varepsilon\).
  The variance term gives \((1-h)^{2N}\le h/2+2\varepsilon/\sqrt d\).
  Consequently \(D_0(1-h)^{2N}\le5\varepsilon\).
  Since \(D_0/\varepsilon\ge32\) and \(-\log(1-h)\le2h\), this yields
  \(N\ge F/32\). Theorem 1 gives the matching upper bound on the entire class.
  <a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Translation.html#decl-translated_lower">Translated Gaussian proof</a>.</p>
</section>
<section class="section" id="related-work">
  <h2>Comparison with the literature</h2>
  <p><a href="https://arxiv.org/abs/2109.03839">Li, Zha and Tao, Theorem 4.3</a>
  force the logarithmic order with two Gaussian blocks and an all-ones start.
  <a href="https://arxiv.org/abs/2610.06308">Chen, Chewi, Lu and Zhang, Corollary 6.3</a>
  use a Gaussian and a selected initial law. Their examples obstruct even a single
  accurate iterate. Here every point start is allowed and the guarantee covers the entire tail.</p>
  <p><a href="https://arxiv.org/abs/1802.08089">Wibisono, Example 2</a> computes the Gaussian
  bias. The coefficient in Theorem 1 agrees with its leading term for \(m=L\).
  <a href="https://arxiv.org/abs/2408.13115">Chen, Cheng, Niles-Weed and Weare</a>
  study first-order bias of observables. Here the quadratic moment identity gives a positive
  discrepancy for every target and the coupling estimate converts it to \(W_2\).</p>
  <p><a href="https://arxiv.org/abs/2608.02430">Pedrotti and Whalley, Theorem 1</a>
  give an upper bound of order \(h\sqrt d\) under continuous Hessian bounds. Assumption 1 requires
  only differentiability, strong convexity and a Lipschitz gradient.
  The <a href="preprint/matching-wasserstein-ula.pdf#nameddest=subsection.A.1">full comparison in Appendix A.1</a>
  also covers weak expansions, moment identities, other initializations and accuracy criteria.</p>
</section>
"""

NODES = [
    ('Contraction', 'Shared noise', 'Target and contraction', []),
    ('Bias', 'A radial test', 'Stationary lower bound', []),
    ('Mixing', 'An invariant law', 'Transient and upper bias', ['Contraction']),
    ('Necessary', 'A necessary step', 'Moment growth and spread', ['Contraction', 'Bias']),
    ('Counts', 'Matching bounds', 'Every target and worst case', ['Mixing', 'Necessary']),
]


def strong_ula_document(sources, parsed):
    math = HELPERS.render_mathematics([INTRO, CONSTANTS, PROOF] + [row[4] for row in RESULTS])
    body = math(INTRO) + '<section class="section" id="lean-statements"><h2>Results and exact statements</h2>' + toolbar()
    for i, (identifier, title, module, name, prose) in enumerate(RESULTS, 1):
        path = SOURCE + module + '.lean'
        body += (f'<article class="proof-step" id="{identifier}"><h3><span class="step-number">{i:02}</span>'
                 f'{title}</h3><div class="pair"><div class="math-pane">'
                 '<div class="pane-label">Mathematical statement</div>' + math(prose) +
                 '</div><div class="lean-pane"><div class="pane-label">Exact Lean statement</div>'
                 f'<p><a href="{ATLAS}{module}.html#decl-{name}">Full proof with Lean</a> · '
                 f'<a href="../StrongConvex/{module}.lean">Source and notation</a></p>'
                 + declaration_header(path, name, sources, parsed, STRONG_ULA_PAGE)
                 + '</div></div></article>')
    nodes = [dict(id=module, file=SOURCE + module + '.lean', row=i//3, col=i%3, title=title,
                  detail=detail, parents=parents, final=module == 'Counts')
             for i, (module, title, detail, parents) in enumerate(NODES)]
    body += ('</section>' + math(CONSTANTS) + math(PROOF)
             + '<section class="section" id="proof-map"><h2>Proof map</h2>'
             + proof_diagram(nodes, STRONG_ULA_PAGE, math, 'Strong convexity and dimension')
             + '</section><section class="section" id="verification"><h2>Verify in Lean</h2>'
             '<p>From the repository root, build the library and run its '
             '<a href="../Check.lean">axiom audit</a>. Project 11 uses the namespace '
             '<code>ULA.StrongConvex</code>. The audit reports only <code>propext</code>, '
             '<code>Classical.choice</code> and <code>Quot.sound</code> for these results.</p>'
             + commands('lake build UnadjustedLangevin\nlake env lean UnadjustedLangevin/Check.lean',
                        'verification-commands')
             + '<p><a href="../../README.md">Installation</a> · '
             '<a href="../StrongConvex/Counts.lean">Main theorem source</a> · '
             '<a href="strict-convex.html">Project 12</a> · <a href="convex.html">Project 13</a></p></section>'
             + citation_panel(None, None, None, STRONG_ULA_PAGE))
    return shell(STRONG_ULA_PAGE, TITLE, body)
