"""Project 12. Dimension dependence of ULA for strictly convex potentials."""

from build_site import HELPERS, commands, declaration_header, proof_diagram, shell, toolbar
from report_citations import citation_panel

STRICT_ULA_PAGE = 'UnadjustedLangevin/exposition/strict-convex.html'
TITLE = 'Unadjusted Langevin under Strict Convexity'
SOURCE = 'UnadjustedLangevin/StrictConvex/'
ATLAS = '../../docs/modules/' + SOURCE

INTRO = r"""
<header class="hero">
  <div class="eyebrow">Project 12 · Absolute Wasserstein error</div>
  <h1>Unadjusted Langevin under Strict Convexity</h1>
  <p class="subtitle">How much curvature does ULA need to match the dimension
  dependence of the strongly convex case?</p>
  <p>Strict convexity alone allows arbitrarily slow convergence, even from the mode.
  A uniform lower bound on the midpoint gap at <strong>one fixed distance</strong>
  suffices for a sharp worst-case count of order</p>
  \[\frac{\sqrt d}{\varepsilon}\log\!\left(\frac{\sqrt d}{\varepsilon}\right).\]
  <p>The lower example has zero curvature in one direction at its minimum.
  In each dimension \(d\ge2\), the same example works for every tolerance up to \(\sqrt d/32\).</p>
  <p class="small">Preprint by Omer Deniz Akyildiz · <a href="preprint/strict-convex-ula.pdf">PDF</a>
  · <a href="preprint/strict-convex-ula.tex" download>LaTeX source</a>
  · <a href="preprint/strict-convex-ula.pdf#nameddest=theorem.1">Main result (Theorem 1)</a></p>
</header>
<nav class="jump-nav" aria-label="On this page">
  <a href="#main-results">Assumptions and results</a>
  <a href="#matching">Matching bounds</a>
  <a href="#obstruction">Counterexample</a>
  <a href="#constants">Step and constants</a>
  <a href="#mathematical-proof">Proof</a>
  <a href="#proof-map">Proof map</a>
  <a href="#verification">Verify in Lean</a>
</nav>
<section class="section" id="main-results">
  <h2>What the count measures</h2>
  <p>In dimension \(d\ge1\), let \(U:\mathbb R^d\to\mathbb R\) be strictly convex and differentiable, with
  \(L\)-Lipschitz gradient, \(L\gt0\), and \(Z=\int e^{-U(z)}\,dz\lt\infty\).
  Write \(\pi(dz)=Z^{-1}e^{-U(z)}\,dz\) and let \(c\) minimize \(U\).
  Start at \(X_0=x\) and use one positive step \(h\) throughout, with independent
  standard Gaussian innovations.</p>
  \[X_{n+1}=X_n-h\nabla U(X_n)+\sqrt{2h}\,\xi_{n+1}.\]
  <p>As in <a href="convex.html#main-results">Project 11</a>, count one gradient evaluation per step.
  The <a href="../Convex/ColdMatching.lean">least count</a> is</p>
  \[N_{U,x}(\varepsilon)=\min\{N:\exists h\gt0,\ \forall n\ge N,\quad
      W_2(\mathcal L(X_n),\pi)\le\varepsilon\}.\]
  <p>The tolerance is absolute Euclidean distance. A single early crossing does
  not suffice. For a <a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Theorem.html#step-1">fixed target and point</a>,
  the count is \(\Theta_{d,U,x}(\varepsilon^{-1}\log(1/\varepsilon))\) as
  \(\varepsilon\downarrow0\). To compare dimensions, hold the indicated constants fixed.</p>
  <div class="table-wrap"><table>
    <thead><tr><th>Class</th><th>Start</th><th>Dependence on dimension and error</th></tr></thead>
    <tbody>
      <tr><td><a href="../../WassersteinMixing/exposition/index.html#main-results">Project 10</a> · \(C^2\) with \(\alpha I\preceq\nabla^2 U\preceq\beta I\) for fixed \(0\lt\alpha\le\beta\)</td>
        <td>\(W_2(\delta_x,\pi)=O(\sqrt d)\)</td>
        <td>\(O\!\left(\frac{\sqrt d}{\varepsilon}\log\!\left(\frac{\sqrt d}{\varepsilon}\right)\right)\)
        for \(0\lt\varepsilon\le\sqrt d/32\)</td></tr>
      <tr><td>Strict convexity alone, \(L\le1\)</td><td>\(x=c\)</td>
        <td><a href="#obstruction">Unbounded</a> even at fixed \(d,\varepsilon\)</td></tr>
      <tr><td>Strict convexity with a uniform midpoint gap at one distance</td>
        <td>\(\|x-c\|\le K\sqrt d\)</td>
        <td>\(O\!\left(\frac{\sqrt d}{\varepsilon}\left(1+\log\!\left(\frac{\sqrt d}{\varepsilon}\right)\right)\right)\)
        for \(0\lt\varepsilon\le\sqrt d\)</td></tr>
      <tr><td>One flat direction and \(d-1\) Gaussian coordinates</td><td>\(x=c=0\)</td>
        <td>\(\Theta\!\left(\frac{\sqrt d}{\varepsilon}\log\!\left(\frac{\sqrt d}{\varepsilon}\right)\right)\)
        for \(d\ge2,\ 0\lt\varepsilon\le\sqrt d/32\)</td></tr>
    </tbody>
  </table></div>
  <p class="small">The comparison concerns powers and logarithms of dimension and accuracy.
  For absolute error \(\varepsilon\), use tolerance \(\sqrt\alpha\,\varepsilon\) in
  <a href="../../WassersteinMixing/Theorem.lean">Project 10</a>. Its bias bound and the triangle
  inequality give \(W_2(\delta_x,\pi_h)=O(\sqrt d)\) for the indicated start.
  That theorem also permits general initial laws with finite second moment.</p>
</section>
"""

# Each result is paired with the header extracted from the compiled source.
RESULTS = [
    ('one-scale', 'A uniform gap at one distance', 'Theorem', 'one_scale', r"""
<p>Strict convexity makes the midpoint gap positive for every distinct pair.
Assume in addition that some fixed \(\mu,R\gt0\) give the same lower bound
at all locations and in all directions at distance \(R\).</p>
\[\|x-y\|=R\quad\Longrightarrow\quad
\frac{U(x)+U(y)}2-U\!\left(\frac{x+y}2\right)\ge\frac{\mu R^2}{4}.\]
<p>For \(\|x-c\|\le K\sqrt d\) and \(0\lt\varepsilon\le\sqrt d\),</p>
\[N_{U,x}(\varepsilon)\le C(L,\mu/2,R,K)\frac{\sqrt d}{\varepsilon}
\left(1+\log\!\left(\frac{\sqrt d}{\varepsilon}\right)\right).\]
<p>The <a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Gap.html">gap implies a gradient bound</a>
with \(m=\mu/2\). For every \(\|u-v\|\ge R\),</p>
\[\langle\nabla U(u)-\nabla U(v),u-v\rangle\ge m\|u-v\|^2.\]
<p>We call this the long-secant condition. In the remaining statements,
<a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Bounds.html#decl-Regular">regular targets</a>
satisfy the initial assumptions and this condition with \(m\gt0,\ R\ge0\).
Conversely, it gives midpoint parameter \(m/4\) at distance \(2R\) when \(R\gt0\).</p>
"""),
    ('matching', 'Matching worst-case counts', 'Theorem', 'matching', r"""
<p>Take \(d\ge2\), \(L=1,\ m=1/2,\ R=4,\ K=1\). For \(0\lt\varepsilon\le\sqrt d/32\),
the supremum over regular targets and starts within \(\sqrt d\) of their modes satisfies</p>
\[\begin{aligned}
\sup_{U,x} N_{U,x}(\varepsilon)&\ge\frac{\sqrt d}{128\varepsilon}
\log\!\left(\frac{\sqrt d}{\varepsilon}\right),\\
\sup_{U,x} N_{U,x}(\varepsilon)&\le 2C(1,1/2,4,1)\frac{\sqrt d}{\varepsilon}
\log\!\left(\frac{\sqrt d}{\varepsilon}\right).
\end{aligned}\]
<p>One <a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Witness.html">lower example</a>
works for every such tolerance. With coordinates indexed from zero it is</p>
\[V(z)=\tfrac12\|z\|^2-\sqrt{1+z_0^2}+1,\qquad x=0.\]
<p>Along the first axis its derivative is \(s-s/\sqrt{1+s^2}\), whose ratio to \(s\)
tends to zero. Thus no positive strong convexity modulus works. Nevertheless the
midpoint gap at distance \(8\) is at least \(2\). Applying the
<a href="#one-scale">one-distance bound</a> with \(\mu=1/8,\ R=8\) gives
the same order for the class defined by that gap, with \(L=K=1\).
Even if we restrict to targets without strong convexity and start at the minimum,
the worst-case order is unchanged.</p>
<p>For a second example, <a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Example.html">the radial potential</a>
\((\sqrt{1+\|z\|^2}-1)^2/2\) has zero curvature in every direction at zero.
The upper bound applies in all positive dimensions.</p>
"""),
    ('bias', 'Stationary bias and convergence from a point', 'Bounds', 'Regular.bounds', r"""
<p>For every regular target and \(0\lt h\le H=\min(1/2,1/(4L))\),
there is a unique invariant probability law \(\pi_h\). Its bias satisfies</p>
\[b h\sqrt d\ \le\ W_2(\pi_h,\pi)\ \le\ B h\sqrt d.\]
<p>For every start with \(\|x-c\|\le K\sqrt d\),</p>
\[W_2(\mathcal L(X_n),\pi_h)\le A\sqrt d\, e^{-rnh}.\]
<p>The triangle inequality therefore gives, for every integer \(N\ge0\),</p>
\[\sup_{n\ge N}W_2(\mathcal L(X_n),\pi)
 \le \sqrt d\left(Ae^{-rNh}+Bh\right).\]
<p>Only \(A\) depends on \(K\). The <a href="#constants">coefficients</a> are
independent of the dimension and the particular target when \(L,m,R,K\) are fixed.</p>
"""),
    ('necessary', 'What every point start requires', 'Count', 'Regular.count_lower', r"""
<p>For each regular target set \(S=R^2+2/m\) and \(D=4L(\sqrt S+1)^3\).
At every \(0\lt\varepsilon\le\sqrt d\), any fixed step achieving persistent
accuracy must satisfy \(h\le D\varepsilon/\sqrt d\).</p>
<p>For any deterministic starting point, if</p>
\[\frac{\varepsilon}{\sqrt d}\le
 \min\!\left(1,\frac{1}{LD},\frac{1}{2\sqrt L}\right),\]
<p>then \(N_{U,x}(\varepsilon)\ge\frac{\sqrt d}{8LD\varepsilon}\).
This lower bound is uniform over the class. The extra logarithm in the
<a href="#matching">sharp worst-case bound</a> comes from an explicit example.</p>
"""),
    ('obstruction', 'Why qualitative strictness is insufficient', 'Obstruction', 'flatAxis_matching', r"""
<p>In dimension \(d=k+2\), take \(v\ge d\), \(x=0\) and</p>
\[U_v(z)=\frac{z_0^2}{2v}+\frac12\sum_{i=1}^{d-1}z_i^2.\]
<p>The optimal gradient Lipschitz constant is one. The smallest precision is \(1/v\).
For \(0\lt\varepsilon\le1/8\), define
\(F=v\sqrt d\log(\sqrt v/\varepsilon)/\varepsilon\). Then</p>
\[F/96\le N_{U_v,0}(\varepsilon)\le F/2+1.\]
<p>Taking \(v=d\) adds a factor of \(d\) even though the initial distance is
\(W_2(\delta_0,\pi)=\sqrt{2d-1}\). Taking \(v=4^d\) gives exponential cost. Each quadratic is
strongly convex individually, but <a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Obstruction.html#decl-flatAxis_secants">every distance cutoff</a>
requires \(m\le1/v\).</p>
<p>At any fixed \(d\ge1,\varepsilon\gt0\), the
<a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Obstruction.html#decl-unbounded_at_mode">worst-case count is infinite</a>
even from the minimizer under a unit smoothness ceiling.</p>
"""),
]

CONSTANTS = r"""
<section class="section" id="constants">
<h2>Choosing a step and a count</h2>
<p>For \(0\lt\varepsilon\le\sqrt d\), reserve at most half the tolerance for
bias. With the following fixed step, every iterate from \(N\) onward meets the tolerance.</p>
\[h=\min\!\left(H,\frac{\varepsilon}{2B\sqrt d}\right),\qquad
N=\left\lceil\frac{1}{rh}\log\!\left(\frac{A\sqrt d}{\varepsilon-Bh\sqrt d}\right)\right\rceil_+.\]
<p>Here \(\lceil z\rceil_+=\max(0,\lceil z\rceil)\).
The <a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Count.html#decl-Regular.sufficient">integer certificate</a>
is sufficient. The optimal count can be smaller.</p>
<details class="statement-context"><summary>Explicit coefficients in the bounds</summary>
<p>For the long-secant parameters \(m,R\), define</p>
\[S=R^2+2/m,\qquad T=1+64R^2+15/m,\qquad
\delta=\frac{1}{4+40L(T+2)/7},\qquad q=1-\frac{3\delta}{5(T+1)}.\]
\[H=\min\{1/2,1/(4L)\},\quad r=-\tfrac14\log q,\quad
 A=\frac{2\sqrt{K^2+S}}{\sqrt q},\qquad b=\frac{1}{4LS^{3/2}}.\]
<p>With \(\beta=4\delta/5\) and \(G=L[(3L^2)^{1/4}+\sqrt2\,3^{1/4}]\), take</p>
\[B=\frac{4\sqrt2(1+2L)G\sqrt{1+\beta e^2}}{1-\sqrt q},
\qquad C(L,m,R,K)=1+\frac{\max(1/H,2B)\max(1,\log(2A))}{r}.\]
<p>These constants are conservative. The proof controls their dimension dependence,
without optimizing their numerical values.</p>
</details>
</section>
"""

PROOF = r"""
<section class="section" id="mathematical-proof">
<h2>How the dimension enters the proof</h2>
<h3>1. Extract a uniform increase of the gradient</h3>
<p>At distance \(R\), apply the two supporting planes to the midpoint. The gap
gives \(\langle\nabla U(x)-\nabla U(y),x-y\rangle\ge\mu R^2\).
Divide a longer segment into pieces of length \(R\) and a remainder.
The full pieces cover at least half the length. The directional gradient is
nondecreasing on the remainder, giving \(m=\mu/2\).</p>
<h3>2. Separate large distances from small ones</h3>
<p>Run two chains with the same noise. Their separation never increases when
\(hL\le1\). While it is at least \(R\), the squared separation decreases by at
least \(hm\) times its current value. After time \(15/m\), the separation is
therefore bounded by one quarter of its initial value plus \(R\).</p>
<p>For \(D=\|x-y\|\) and a block of \(n\) steps with \(nh\ge15/m\), let
\(F(z)=\mathbb E_z\langle x-y,X_n\rangle\). The preceding estimate gives
\(F(u)-F(v)\le D\|u-v\|/4+DR\). Set</p>
\[G_0(u)=\inf_v\{F(v)+D\|u-v\|/4\},\qquad B_0=F-G_0.\]
<p>Then \(G_0\) is \(D/4\)-Lipschitz and \(0\le B_0\le DR\). Prepend \(k\ge1\) steps
with \(kh\ge64R^2\). Two starts at distance \(D\) contribute at most \(D^2/4\)
through \(G_0\). For \(D^2\le kh\), the
<a href="../../docs/modules/UnadjustedLangevin/Convex/ShiftMean.html">Gaussian shift estimate</a>
bounds the difference of expectations of \(B_0\) by \(2D^2R/\sqrt{kh}\le D^2/4\).
For larger \(D\) the path bound suffices directly.</p>
<h3>3. Propagate the stationary defect</h3>
<p>The mean projection now contracts by a half. If \(Z\) is the endpoint difference
and \(v=x-y\), <a href="../../docs/modules/UnadjustedLangevin/Convex/PairDissipation.html">cocoercivity</a>
bounds \(\|Z-v\|^2\) by \(NhL(\|v\|^2-\|Z\|^2)\).
This turns the projection estimate into a dimension-independent loss of squared
distance. Iterate over blocks and sum the
<a href="../../docs/modules/UnadjustedLangevin/Convex/StationaryBlock.html">stationary discretization errors</a>
from Project 11. Their fourth-moment coefficient is bounded by \(G\sqrt d\),
so the geometric sum costs \(Bh\sqrt d\).</p>
<h3>4. Compare the stationary radial identities</h3>
<p>Write \(J(z)=\langle\nabla U(z),z-c\rangle\). The Gibbs identity and one
stationary Euler step give</p>
\[\mathbb E_\pi J=d,\qquad
  \mathbb E_{\pi_h}J=d+\tfrac h2\mathbb E_{\pi_h}\|\nabla U\|^2.\]
<p>Both laws have second moment about \(c\) at most \(Sd\). Cauchy–Schwarz gives
\(\mathbb E_{\pi_h}\|\nabla U\|^2\ge d/S\), and the difference between the
expectations of \(J\) is at most \(2L\sqrt{Sd}\,W_2(\pi_h,\pi)\).
This yields the lower bias. Coupling the start to \(\pi_h\) and using the
same moment estimate gives the transient prefactor \(A\sqrt d\).</p>
<h3>5. The Gaussian coordinates force the logarithm</h3>
<p>For \(V\), project away the first coordinate. With \(a=\sqrt{d-1}\), the
remaining root mean square radius at step \(n\) is
\(a\sqrt{(1-(1-h)^{2n})/(1-h/2)}\) for \(0\lt h\lt2\).
Larger steps have unbounded second moments. Comparing radii at stationarity
forces \(ha\le4\varepsilon\). At the proposed count \(N\), the same comparison
requires \((1-h)^{2N}\le4\varepsilon/a\). These conditions give the
<a href="../../docs/modules/UnadjustedLangevin/StrictConvex/WitnessBlock.html">Gaussian block lower bound</a>.
Since \(a\ge\sqrt d/2\), it gives the stated constant \(1/128\) in full dimension.</p>
<p>For comparison, the <a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Lower.html">unit Gaussian</a>
at unit starting displacement gives a lower bound of
\(\frac{\sqrt d}{32\varepsilon}\log\!\left(\frac{\sqrt d}{\varepsilon}\right)\)
for \(0\lt\varepsilon\le\sqrt d/16\) in every positive dimension.
In the <a href="#obstruction">anisotropic counterexample</a> the same stiff coordinates
limit the step, while the first coordinate needs elapsed time of order
\(v\log(\sqrt v/\varepsilon)\).</p>
</section>
"""

NODES = [
    ('Smoothing', 'Gaussian smoothing', 'Control the mean projection', []),
    ('Moment', 'Two radial identities', 'Bound both second moments', []),
    ('Example', 'A flat minimum', 'Check the radial potential', []),
    ('Contraction', 'Synchronous contraction', 'Uniform loss over a block', ['Smoothing']),
    ('Mixing', 'Convergence from a point', 'Use a constant coupling weight', []),
    ('WitnessTarget', 'One flat coordinate', 'Verify the lower example', ['Example']),
    ('Bounds', 'Stationary and transient errors', 'Extract the dimension factor', ['Contraction', 'Mixing', 'Moment']),
    ('Gap', 'Strictness at one distance', 'From midpoint gaps to long secants', ['Smoothing']),
    ('WitnessBlock', 'Projected radius', 'Necessary time and step', []),
    ('Count', 'Least count', 'Normalize the tolerance before rounding', ['Bounds']),
    ('Obstruction', 'An arbitrarily slow Gaussian', 'Test qualitative strictness alone', []),
    ('Witness', 'A sharp lower bound', 'Start at the mode', ['WitnessTarget', 'WitnessBlock']),
    ('Lower', 'The isotropic Gaussian', 'Compare with a unit displacement', []),
    ('Theorem', 'Matching orders', 'Fix the regularity constants', ['Count', 'Gap', 'Witness']),
]


def strict_ula_document(sources, parsed):
    math = HELPERS.render_mathematics([INTRO, CONSTANTS, PROOF] + [row[4] for row in RESULTS])
    body = math(INTRO) + '<section class="section" id="lean-statements"><h2>Results and exact statements</h2>' + toolbar()
    for i, (identifier, title, module, name, prose) in enumerate(RESULTS, 1):
        path = SOURCE + module + '.lean'
        body += (f'<article class="proof-step" id="{identifier}"><h3><span class="step-number">{i:02}</span>'
                 f'{title}</h3><div class="pair"><div class="math-pane">'
                 '<div class="pane-label">Mathematical statement</div>' + math(prose) +
                 '</div><div class="lean-pane"><div class="pane-label">Exact Lean statement</div>'
                 f'<p><a href="{ATLAS}{module}.html#decl-{name}">Full proof with Lean</a> · '
                 f'<a href="../StrictConvex/{module}.lean">Source and notation</a></p>'
                 + declaration_header(path, name, sources, parsed, STRICT_ULA_PAGE)
                 + '</div></div></article>')
    nodes = [dict(id=module, file=SOURCE + module + '.lean', row=i//3, col=i%3, title=title,
                  detail=detail, parents=parents, final=module == 'Theorem')
             for i, (module, title, detail, parents) in enumerate(NODES)]
    body += ('</section>' + math(CONSTANTS) + math(PROOF)
             + '<section class="section" id="proof-map"><h2>Proof map</h2>'
             + proof_diagram(nodes, STRICT_ULA_PAGE, math, 'Strict convexity and dimension')
             + '</section><section class="section" id="verification"><h2>Verify in Lean</h2>'
             '<p>From the repository root, build the library and run its '
             '<a href="../Check.lean">axiom audit</a>. Project 12 uses the namespace '
             '<code>ULA.StrictConvex</code>. The audit reports only <code>propext</code>, '
             '<code>Classical.choice</code> and <code>Quot.sound</code> for these results.</p>'
             + commands('lake build UnadjustedLangevin\nlake env lean UnadjustedLangevin/Check.lean',
                        'verification-commands')
             + '<p><a href="../../README.md">Installation</a> · '
             '<a href="../StrictConvex/Theorem.lean">Main theorem source</a> · '
             '<a href="convex.html">Project 11</a></p></section>'
             + citation_panel(None, None, None, STRICT_ULA_PAGE))
    return shell(STRICT_ULA_PAGE, TITLE, body)
