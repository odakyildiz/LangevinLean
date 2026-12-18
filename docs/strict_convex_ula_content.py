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
  Fix the mode \(c\) and choose <strong>any starting point</strong> \(x_0\).
  A uniform midpoint gap at one fixed distance gives a sharp worst-case count of order</p>
  \[\frac{\sqrt d}{\varepsilon}\log\!\left(\frac{\sqrt d+\|x_0-c\|}{\varepsilon}\right).\]
  <p>The distance to the mode enters only through the logarithm. A translated Gaussian
  shows why this distance matters. At the mode, the dimension dependence is sharp
  even for a potential with zero curvature in one direction.</p>
  <p class="small">Preprint by Omer Deniz Akyildiz · <a href="preprint/strict-convex-ula.pdf">PDF</a>
  · <a href="preprint/strict-convex-ula.tex" download>LaTeX source</a>
  · <a href="preprint/strict-convex-ula.pdf#nameddest=theorem.1">Main result (Theorem 1)</a></p>
</header>
<nav class="jump-nav" aria-label="On this page">
  <a href="#main-results">Assumptions and results</a>
  <a href="#why-weaker">Why A2 is weaker</a>
  <a href="#matching">Matching bounds</a>
  <a href="#obstruction">Counterexample</a>
  <a href="#constants">Step and constants</a>
  <a href="#mathematical-proof">Proof</a>
  <a href="#proof-map">Proof map</a>
  <a href="#verification">Verify in Lean</a>
</nav>
<section class="section" id="main-results">
  <h2>Assumptions and results</h2>
  <div class="paper-assumption" id="assumption-a1">
    <p><strong>A1.</strong> Let \(d\ge1\). The potential \(U:\mathbb R^d\to\mathbb R\) is strictly convex and
    differentiable. Its gradient is \(L\)-Lipschitz for some \(L\gt0\), and
    \(Z=\int_{\mathbb R^d}e^{-U(z)}\,dz\lt\infty\). Write \(c\) for its minimizer.</p>
  </div>
  <div class="paper-assumption" id="assumption-a2">
    <p><strong>A2.</strong> There are constants \(R\gt0\) and \(\mu\gt0\) such that
    for all \(y,z\in\mathbb R^d\) with \(\|y-z\|=R\), the midpoint gap satisfies</p>
    <div style="font-size: min(1em, 3.95vw)">
    \[\frac{U(y)+U(z)}2-U\!\left(\frac{y+z}2\right)\ge\frac{\mu R^2}{4}.\]
    </div>
  </div>
  <div id="why-weaker">
    <h3>Why A2 is weaker than strong convexity</h3>
    <p>Strict convexity gives a positive gap for each chord. A2 picks <strong>one length</strong>
    \(R\) and requires the same positive lower bound for every chord of that length,
    wherever it lies and in every direction. For uniform bounds we fix \(L,\mu,R\)
    across targets and dimensions.</p>
    <p><a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Gap.html#decl-strongConvex_iff_all_midpointGaps">Strong convexity</a>
    requires a single \(m\gt0\) giving a midpoint gap of at least
    \(mR^2/8\) at <strong>every length</strong> \(R\gt0\), including arbitrarily small lengths.
    With \(m=2\mu\) the two numerical bounds agree. The difference is which lengths
    must satisfy the inequality.</p>
    <p>In one dimension, consider</p>
    \[U(x)=\tfrac12 x^2-\sqrt{1+x^2}+1.\]
    <p>Its second derivative \(U''(x)=1-(1+x^2)^{-3/2}\) is positive except at zero.
    Thus \(U'\) increases strictly on every interval and \(U\) is strictly convex.
    Since \(U''(0)=0\), no positive strong convexity modulus works.
    Also \(U''\le1\) and \(U(x)\ge x^2/2-|x|\), so A1 holds with \(L=1\).</p>
    <p>Now take any \(x,y\) with \(|x-y|=8\). The quadratic contributes
    \(8^2/8=8\) to the gap. The function \(f(x)=\sqrt{1+x^2}\) satisfies
    \(|f'(x)|=|x|/\sqrt{1+x^2}\le1\). Each endpoint lies four units from the
    midpoint, so the average of the two endpoint values of \(f\) exceeds its
    midpoint value by at most \(4\). Subtracting \(f\) leaves a
    <a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Example.html#decl-flatCore_midpoint">midpoint gap</a>
    of at least \(8-4=4\ge2\). Thus
    <a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Example.html#decl-flatCore_separates">A2 holds without strong convexity</a>
    for \(\mu=1/8,\ R=8\).</p>
    <p>On a shorter interval \([-a,a]\), divide the midpoint gap by the squared distance \(4a^2\).
    The ratio is \(a^2/(8(\sqrt{1+a^2}+1)^2)\), which tends to zero as \(a\) tends to zero.
    A single positive lower bound on this ratio therefore cannot hold at all distances.</p>
  </div>
  <p id="gap-class">For the <a href="#matching">main comparison</a>, \(\mathcal G_d(c)\)
  consists of the potentials satisfying A1 and A2 with mode \(c\) and
  \(L=1,\ \mu=1/8,\ R=8\). The required gap is then at least \(2\).</p>
  <h3>What the count measures</h3>
  <p>Write \(\pi(dz)=Z^{-1}e^{-U(z)}\,dz\), so \(c\) is the mode of \(\pi\).
  Start at \(X_0=x_0\in\mathbb R^d\) and use one positive step \(h\) throughout, with independent
  standard Gaussian innovations.</p>
  \[X_{n+1}=X_n-h\nabla U(X_n)+\sqrt{2h}\,\xi_{n+1}.\]
  <p>As in <a href="convex.html#main-results">Project 11</a>, count one gradient evaluation per step.
  The <a href="../Convex/ColdMatching.lean">least count</a> is</p>
  \[N_{U,x_0}(\varepsilon)=\min\{N:\exists h\gt0,\ \forall n\ge N,\quad
      W_2(\mathcal L(X_n),\pi)\le\varepsilon\}.\]
  <p>The tolerance is absolute Euclidean distance. A single early crossing does
  not suffice. Under <a href="#assumption-a1">A1 alone</a> the minimum exists. For a
  <a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Theorem.html#step-1">fixed target and point</a>,
  the count is \(\Theta_{d,U,x_0}(\varepsilon^{-1}\log(1/\varepsilon))\) as
  \(\varepsilon\downarrow0\). Its constants can depend on the target.
  Combining A1 with <a href="#assumption-a2">A2</a> gives the uniform upper bound
  below and the matching worst-case order on \(\mathcal G_d(c)\).</p>
  <div class="table-wrap"><table>
    <thead><tr><th>Class</th><th>Start</th><th>Dependence on dimension and error</th></tr></thead>
    <tbody>
      <tr><td><a href="../../WassersteinMixing/exposition/index.html#main-results">Project 10</a> · \(C^2\) with \(\alpha I\preceq\nabla^2 U\preceq\beta I\) for fixed \(0\lt\alpha\le\beta\)</td>
        <td>Any \(x_0\)</td>
        <td>\(O\!\left(\frac{\sqrt d}{\varepsilon}\log\!\left(\frac{\sqrt d+\|x_0-c\|}{\varepsilon}\right)\right)\)
        for \(0\lt\varepsilon\le\sqrt d/32\)</td></tr>
      <tr><td>A1 alone, \(L\le1\)</td><td>\(x_0=c\)</td>
        <td><a href="#obstruction">Unbounded</a> even at fixed \(d,\varepsilon\)</td></tr>
      <tr><td>A1 and A2, fixed \(L,\mu,R\)</td>
        <td>Any \(x_0\)</td>
        <td>\(O\!\left(\frac{\sqrt d}{\varepsilon}\left(1+\log\!\left(\frac{\sqrt d+\|x_0-c\|}{\varepsilon}\right)\right)\right)\)
        for \(0\lt\varepsilon\le\sqrt d\)</td></tr>
      <tr><td><a href="#matching">Worst case</a> over \(\mathcal G_d(c)\)</td>
        <td>Any \(x_0\)</td>
        <td>\(\Theta\!\left(\frac{\sqrt d}{\varepsilon}\log\!\left(\frac{\sqrt d+\|x_0-c\|}{\varepsilon}\right)\right)\)
        for \(0\lt\varepsilon\le\sqrt d/32\)</td></tr>
      <tr><td><a href="#flat-mode">One flat direction</a> and \(d-1\) Gaussian coordinates</td><td>\(x_0=c=0\)</td>
        <td>\(\Theta\!\left(\frac{\sqrt d}{\varepsilon}\log\!\left(\frac{\sqrt d}{\varepsilon}\right)\right)\)
        for \(d\ge2,\ 0\lt\varepsilon\le\sqrt d/32\)</td></tr>
    </tbody>
  </table></div>
  <p class="small">The comparison concerns powers and logarithms of dimension and accuracy.
  For absolute error \(\varepsilon\), use tolerance \(\sqrt\alpha\,\varepsilon\) in
  <a href="../../WassersteinMixing/Theorem.lean">Project 10</a>. The lower Hessian bound
  and the Gibbs identity \(\mathbb E_\pi\langle\nabla U(Y),Y-c\rangle=d\) give
  \(\mathbb E_\pi\|Y-c\|^2\le d/\alpha\). Its bias estimate and the triangle inequality
  then give \(W_2(\delta_{x_0},\pi_h)=O(\sqrt d+\|x_0-c\|)\).
  That theorem also permits general initial laws with finite second moment.</p>
</section>
"""

# Each result is paired with the header extracted from the compiled source.
RESULTS = [
    ('one-scale', 'A uniform gap at one distance', 'Theorem', 'one_scale_from_point', r"""
<p>Under <a href="#assumption-a1">A1</a> and <a href="#assumption-a2">A2</a>,
for every \(x_0\in\mathbb R^d\) and \(0\lt\varepsilon\le\sqrt d\),</p>
\[N_{U,x_0}(\varepsilon)\le C\frac{\sqrt d}{\varepsilon}
\left(1+\log\!\left(\frac{\sqrt d+\|x_0-c\|}{\varepsilon}\right)\right).\]
<p>The <a href="#constants">constant</a> \(C=C(L,\mu/2,R)\) is independent of
the dimension, mode and starting point.</p>
<p id="long-secants">From A1 and A2 we
<a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Gap.html">derive the long-secant inequality</a>
with \(m=\mu/2\). For every \(\|u-v\|\ge R\),</p>
\[\langle\nabla U(u)-\nabla U(v),u-v\rangle\ge m\|u-v\|^2.\]
<p>The bias, convergence and count bounds also hold directly under A1 and this
inequality for any \(m\gt0,\ R\ge0\), with \(C=C(L,m,R)\). We call these
<a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Bounds.html#decl-Regular">regular targets</a>.
At \(R=0\) the inequality is strong convexity. For \(R\gt0\) it implies A2
with midpoint parameter \(m/4\) at distance \(2R\).</p>
"""),
    ('matching', 'Matching worst-case counts from any point', 'Theorem', 'matching_from_point', r"""
<p>Fix \(d\ge1\) and any \(c,x_0\in\mathbb R^d\). Take the supremum over the
<a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Theorem.html#decl-gapClass">class \(\mathcal G_d(c)\)</a>
defined by A1 and A2 with \(L=1,\ \mu=1/8,\ R=8\), so every chord of length
\(8\) has midpoint gap at least \(2\).
For \(0\lt\varepsilon\le\sqrt d/32\),</p>
\[\begin{aligned}
\sup_{U\in\mathcal G_d(c)} N_{U,x_0}(\varepsilon)&\ge\frac{\sqrt d}{32\varepsilon}
\log\!\left(\frac{\sqrt d+\|x_0-c\|}{\varepsilon}\right),\\
\sup_{U\in\mathcal G_d(c)} N_{U,x_0}(\varepsilon)&\le C_*\frac{\sqrt d}{\varepsilon}
\log\!\left(\frac{\sqrt d+\|x_0-c\|}{\varepsilon}\right).
\end{aligned}\]
<p>Here \(C_*=2C(1,1/16,8)\). The
<a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Translation.html#decl-translated_lower">translated Gaussian</a>
with potential \(U_c(z)=\|z-c\|^2/2\) gives the lower bound for every start and tolerance
in this range. Its midpoint gap at distance \(8\) equals \(8\).</p>
<p>Holding \(x_0\) fixed while moving \(c\) arbitrarily far away makes the lower
bound diverge. Thus taking the supremum over all modes would give
<a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Translation.html#decl-unbounded_from_point">infinite cost</a>
even with these fixed smoothness and gap parameters.</p>
"""),
    ('flat-mode', 'Sharpness at a flat minimum', 'Witness', 'data', r"""
<p>For \(d\ge2\), set \(x_0=c=0\). With coordinates indexed from zero, let</p>
\[V(z)=\tfrac12\|z\|^2-\sqrt{1+z_0^2}+1.\]
<p>For every \(0\lt\varepsilon\le\sqrt d/32\),</p>
\[N_{V,0}(\varepsilon)\ge\frac{\sqrt d}{128\varepsilon}
\log\!\left(\frac{\sqrt d}{\varepsilon}\right).\]
<p>On the first axis this is the <a href="#why-weaker">one-dimensional example</a>
above, so no positive strong convexity modulus works. The long-secant condition
holds with \(m=1/2,\ R=4\), so the midpoint gap at distance
\(8\) is at least \(2\). Thus \(V\) satisfies A1 and A2 with the parameters of
\(\mathcal G_d(0)\), and the <a href="#matching">upper bound</a> applies.
At the mode the worst-case order therefore remains sharp even when we exclude
all strongly convex potentials.</p>
<p>For a second example, <a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Example.html">the radial potential</a>
\((\sqrt{1+\|z\|^2}-1)^2/2\) has zero curvature in every direction at zero.
The upper bound applies in all positive dimensions.</p>
"""),
    ('bias', 'Stationary bias and convergence from a point', 'Point', 'Regular.point_bounds', r"""
<p>For every <a href="#long-secants">regular target</a> and \(0\lt h\le H=\min(1/2,1/(4L))\),
there is a unique invariant probability law \(\pi_h\). Its bias satisfies</p>
\[b h\sqrt d\ \le\ W_2(\pi_h,\pi)\ \le\ B h\sqrt d.\]
<p>For every \(x_0\in\mathbb R^d\) and \(n\ge0\),</p>
\[W_2(\mathcal L(X_n),\pi_h)\le A(\sqrt d+\|x_0-c\|)\,e^{-rnh}.\]
<p>The triangle inequality therefore gives, for every integer \(N\ge0\),</p>
\[\sup_{n\ge N}W_2(\mathcal L(X_n),\pi)
 \le A(\sqrt d+\|x_0-c\|)e^{-rNh}+Bh\sqrt d.\]
<p>The <a href="#constants">coefficients</a> depend only on \(L,m,R\).
The starting point affects only the decaying term.</p>
"""),
    ('necessary', 'What every point start requires', 'Count', 'Regular.count_lower', r"""
<p>For each <a href="#long-secants">regular target</a> set \(S=R^2+2/m\) and \(D=4L(\sqrt S+1)^3\).
At every \(0\lt\varepsilon\le\sqrt d\), any fixed step achieving persistent
accuracy must satisfy \(h\le D\varepsilon/\sqrt d\).</p>
<p>For any deterministic starting point, if</p>
\[\frac{\varepsilon}{\sqrt d}\le
 \min\!\left(1,\frac{1}{LD},\frac{1}{2\sqrt L}\right),\]
<p>then \(N_{U,x_0}(\varepsilon)\ge\frac{\sqrt d}{8LD\varepsilon}\).
This lower bound is uniform over the class. The extra logarithm in the
<a href="#matching">sharp worst-case bound</a> comes from an explicit example.</p>
"""),
    ('obstruction', 'Why qualitative strictness is insufficient', 'Obstruction', 'flatAxis_matching', r"""
<p>Under <a href="#assumption-a1">A1 alone</a>, the cost can be arbitrarily large
even from the mode. In dimension \(d=k+2\), take \(v\ge d\), \(x_0=0\) and</p>
\[U_v(z)=\frac{z_0^2}{2v}+\frac12\sum_{i=1}^{d-1}z_i^2.\]
<p>Every \(U_v\) satisfies A1 with optimal gradient Lipschitz constant one.
Its smallest precision is \(1/v\). For any \(R\gt0\), the chord from \(0\)
to \(Re_0\) along the first coordinate has gap</p>
\[\frac{U_v(0)+U_v(Re_0)}2-U_v(Re_0/2)=\frac{R^2}{8v}.\]
<p>Thus <a href="#assumption-a2">A2</a> would require
<a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Obstruction.html#decl-flatAxis_gap_cap">\(\mu\le1/(2v)\)</a>
at <em>every</em> choice of distance. Each potential is strongly convex, yet
no common positive \(\mu\) works as \(v\) grows. Likewise,
<a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Obstruction.html#decl-flatAxis_secants">every distance cutoff</a>
requires \(m\le1/v\).</p>
<p>For \(0\lt\varepsilon\le1/8\),</p>
\[\begin{aligned}
N_{U_v,0}(\varepsilon)&\ge\frac{v\sqrt d}{96\varepsilon}
 \log\!\left(\frac{\sqrt v}{\varepsilon}\right),\\
N_{U_v,0}(\varepsilon)&\le\frac{v\sqrt d}{2\varepsilon}
 \log\!\left(\frac{\sqrt v}{\varepsilon}\right)+1.
\end{aligned}\]
<p>Taking \(v=d\) adds a factor of \(d\) even though the initial distance is
\(W_2(\delta_0,\pi)=\sqrt{2d-1}\). Taking \(v=4^d\) gives exponential cost at
fixed accuracy. Both families lose the uniform gap required by A2.</p>
<p><a href="preprint/strict-convex-ula.pdf#nameddest=section.2">Section 2 of the preprint</a>
also gives a single potential satisfying A1 but failing A2 at every distance.
In dimension \(d\ge3\), use \(U_v\) on \(d-1\) coordinates and add
\(\sqrt{1+s^2}\) on the last. Its curvature \((1+s^2)^{-3/2}\) tends to zero,
so chords of any fixed length along this axis have gaps tending to zero.
Projection onto the Gaussian coordinates preserves the lower bound with \(d-1\) in place of \(d\).</p>
<p>At any fixed \(d\ge1,\varepsilon\gt0\), the
<a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Obstruction.html#decl-unbounded_at_mode">worst-case count is infinite</a>
even from the minimizer under a unit smoothness ceiling.</p>
"""),
]

CONSTANTS = r"""
<section class="section" id="constants">
<h2>Choosing a step and a count</h2>
<p>Under A1 and A2 use \(m=\mu/2\). For a direct
<a href="#long-secants">long-secant bound</a> use its \(m,R\) instead.
For \(0\lt\varepsilon\le\sqrt d\), reserve at most half the tolerance for
bias. The same step works for every starting point. Only the count depends on \(x_0\).
Every iterate from \(N\) onward meets the tolerance with</p>
\[h=\min\!\left(H,\frac{\varepsilon}{2B\sqrt d}\right),\qquad
N=\left\lceil\frac{1}{rh}\log\!\left(\frac{A(\sqrt d+\|x_0-c\|)}{\varepsilon-Bh\sqrt d}\right)\right\rceil_+.\]
<p>Here \(\lceil z\rceil_+=\max(0,\lceil z\rceil)\).
The <a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Point.html#decl-Regular.sufficient_from_point">integer certificate</a>
is sufficient. The optimal count can be smaller.</p>
<details class="statement-context"><summary>Explicit coefficients in the bounds</summary>
<p>For the long-secant parameters \(m,R\), define</p>
\[S=R^2+2/m,\qquad T=1+64R^2+15/m,\qquad
\delta=\frac{1}{4+40L(T+2)/7},\qquad q=1-\frac{3\delta}{5(T+1)}.\]
\[H=\min\{1/2,1/(4L)\},\quad r=-\tfrac14\log q,\quad
 A=\frac{2\sqrt{1+S}}{\sqrt q},\qquad b=\frac{1}{4LS^{3/2}}.\]
<p>With \(\beta=4\delta/5\) and \(G=L[(3L^2)^{1/4}+\sqrt2\,3^{1/4}]\), take</p>
\[B=\frac{4\sqrt2(1+2L)G\sqrt{1+\beta e^2}}{1-\sqrt q},
\qquad C(L,m,R)=1+\frac{\max(1/H,2B)\max(1,\log(2A))}{r}.\]
<p>These constants are conservative. The proof controls their dimension dependence,
without optimizing their numerical values.</p>
</details>
</section>
"""

PROOF = r"""
<section class="section" id="mathematical-proof">
<h2>How the dimension enters the proof</h2>
<h3>1. Extract a uniform increase of the gradient</h3>
<p>At distance \(R\), apply the two supporting planes from A1 to the midpoint. The gap in A2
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
This yields the lower bias.</p>
<h3>5. Keep the initial distance explicit</h3>
<p>Couple the chain from \(x_0\) to one starting in \(\pi_h\).
The second moment bound and the contraction estimate give the transient prefactor</p>
\[\frac{2}{\sqrt q}\sqrt{\|x_0-c\|^2+Sd}
\ \le\ A(\sqrt d+\|x_0-c\|).\]
<p>Solving the <a href="#bias">error bound</a> for \(N\) gives the
<a href="#constants">step and count</a>. Since \(\varepsilon-Bh\sqrt d\ge\varepsilon/2\)
and \(1/h\le\max(1/H,2B)\sqrt d/\varepsilon\),
<a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Rounding.html">rounding up</a>
adds at most one step to the positive part of the real-valued bound.
This gives the <a href="../../docs/modules/UnadjustedLangevin/StrictConvex/Point.html#decl-Regular.count_from_point">count from any point</a>.</p>
<h3>6. A translated Gaussian forces the distance term</h3>
<p>For \(U_c(z)=\|z-c\|^2/2\), steps \(h\ge2\) have unbounded second moments.
For \(0\lt h\lt2\), the mean displacement and covariance at step \(N\) are</p>
\[(1-h)^N(x_0-c),\qquad \frac{1-(1-h)^{2N}}{1-h/2}\,I_d.\]
<p>The limiting standard deviation \((1-h/2)^{-1/2}\) exceeds one by at least
\(h/4\), so persistent accuracy requires \(h\sqrt d\le4\varepsilon\).
When \(\varepsilon\le\sqrt d/32\), this gives \(h\le1/8\).
At step \(N\), the mean and the centered root mean square radius must each
be within \(\varepsilon\) of their target values. Thus</p>
\[\|x_0-c\|(1-h)^N\le\varepsilon,\qquad \sqrt d(1-h)^{2N}\le4\varepsilon.\]
<p>Adding gives \((\sqrt d+\|x_0-c\|)(1-h)^{2N}\le5\varepsilon\).
Since \(-\log(1-h)\le2h\) and \((\sqrt d+\|x_0-c\|)/\varepsilon\ge32\gt5^2\),</p>
\[8hN\ge\log\!\left(\frac{\sqrt d+\|x_0-c\|}{\varepsilon}\right).\]
<p>Combining this with the step restriction proves the
<a href="#matching">lower bound</a>. The upper bound follows from
<a href="#one-scale">the midpoint gap</a> because the logarithm is at least one.</p>
<h3>7. Sharpness when the curvature vanishes at the mode</h3>
<p>For \(V\), project away the first coordinate. With \(a=\sqrt{d-1}\), the
remaining root mean square radius at step \(n\) is
\(a\sqrt{(1-(1-h)^{2n})/(1-h/2)}\) for \(0\lt h\lt2\).
Larger steps have unbounded second moments. Comparing radii at stationarity
forces \(ha\le4\varepsilon\). At the proposed count \(N\), the same comparison
requires \((1-h)^{2N}\le4\varepsilon/a\). These conditions give the
<a href="../../docs/modules/UnadjustedLangevin/StrictConvex/WitnessBlock.html">Gaussian block lower bound</a>.
Since \(a\ge\sqrt d/2\), it gives the stated constant \(1/128\) in full dimension.</p>
<p>For arbitrary \(x_0,c\) in dimension \(d\ge2\), choose a unit vector \(e\) perpendicular to
\(x_0-c\). Rotate and translate the example to</p>
\[V_{c,e}(z)=\tfrac12\|z-c\|^2-\sqrt{1+\langle e,z-c\rangle^2}+1.\]
<p>Its Gaussian block on \(e^\perp\) carries the full initial displacement. The preceding
mean and variance estimates give \(h\le 8\varepsilon/\sqrt d\) and
\((\sqrt d+\|x_0-c\|)(1-h)^{2N}\le9\varepsilon\). Since \(9^3\le32^2\),
for \(0\lt\varepsilon\le\sqrt d/32\) this yields</p>
\[N_{V_{c,e},x_0}(\varepsilon)\ge\frac{\sqrt d}{96\varepsilon}
\log\!\left(\frac{\sqrt d+\|x_0-c\|}{\varepsilon}\right).\]
<p>The <a href="preprint/strict-convex-ula.pdf#nameddest=subsection.7.2">preprint proves this rotation argument in §7.2</a>.
Lean verifies the flat example at its mode and the Gaussian bound for every displacement.</p>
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
    ('WitnessBlock', 'Projected radius', 'Necessary time and step', []),
    ('Contraction', 'Synchronous contraction', 'Uniform loss over a block', ['Smoothing']),
    ('Mixing', 'Convergence from a point', 'Use a constant coupling weight', []),
    ('Gap', 'Strictness at one distance', 'From midpoint gaps to long secants', ['Smoothing']),
    ('Bounds', 'Stationary and transient errors', 'Extract the dimension factor', ['Contraction', 'Mixing', 'Moment']),
    ('Lower', 'The isotropic Gaussian', 'Compare with a unit displacement', []),
    ('Example', 'A flat minimum', 'Verify A2 without strong convexity', ['Gap']),
    ('Count', 'Necessary step and count', 'Use the second moment bound', ['Bounds']),
    ('Rounding', 'Integer count', 'Keep the distance in the logarithm', []),
    ('WitnessTarget', 'One flat coordinate', 'Verify the lower example', ['Example']),
    ('Point', 'Any starting point', 'Separate bias and initial distance', ['Count', 'Rounding']),
    ('Translation', 'Translated Gaussian', 'Track both mean and variance', ['Bounds', 'Gap', 'Lower']),
    ('Witness', 'A sharp lower bound', 'Start at a flat minimum', ['WitnessTarget', 'WitnessBlock']),
    ('Obstruction', 'An arbitrarily slow Gaussian', 'Test qualitative strictness alone', ['Gap']),
    ('Theorem', 'Matching orders', 'Fix the mode and starting point', ['Point', 'Gap', 'Translation']),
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
