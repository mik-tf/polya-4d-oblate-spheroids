---
title: "Pólya's Conjecture for Four-Dimensional Oblate Spheroids: Lifted Prüfer Bounds, Carlson Elliptic Certification and a Lean 4 Assembly"
description: "An unconditional computer-assisted proof of Pólya's Dirichlet eigenvalue inequality for every four-dimensional oblate spheroid and every spectral parameter, with directed-rounding C99 certificates and a standalone Lean 4 assembly."
author: "Michaël Perreault"
date: "2026-12-19"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "Pólya's conjecture on 4D oblate spheroids"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Pólya conjectured in 1954 that the Dirichlet Laplacian eigenvalue counting function of every bounded Euclidean domain never exceeds the leading Weyl term. We prove this inequality unconditionally for every four-dimensional oblate spheroid $E_\gamma = \{(x_1^2 + x_2^2 + x_3^2)/a^2 + x_4^2/c^2 < 1\}$ ($a = \gamma^{-1/4}$, $c = \gamma^{3/4}$, $\gamma = c/a \in (0, 1]$) and every $\lambda = k^2 > 0$: $N_D(E_\gamma, k^2) \le W_4(k) = k^4/64$. Separating variables in 4D oblate spheroidal coordinates reduces each $\mathrm{SO}(3)$ sector $\ell \ge 0$ (multiplicity $2\ell + 1$) to the 3D oblate meridian ODEs at half-integer order $\mu = \ell + 1/2$, while an $S^3$ Fourier-Helmholtz lift yields the exact phase identity $I(t_n) = n + 2 e(t_n)$ on both branches. Combining opposite-parity pairing, self-certified Airy phase tables, zero-subtraction curvature identities, and Vaaler majorants certifies an unconditional all-$k$ tail across 28 contiguous bands on $[0.0055, 0.9700]$ ($R_{\mathrm{tail}} \le 720$). The interior $[0.1000, 0.9700]$ is closed by a zero-`libm` Carlson elliptic-integral bridge (891 strips, 260,332 adaptive backward $k$-march steps, global normalized slack floor $+0.01501$), joined without gap to a thin-pancake pillar on $(0, 1/180]$, 52 low-frequency strips, and a 4D ball-transfer and near-ball pillar on $[0.9450, 1]$. The interior tail, bridge, low-frequency strips, pancake floor and slicing, and ball transfer are certified in pure directed-rounding C99 with zero FMA instructions; the thin-pancake and four-band near-ball asymptotic tails are hybrid certificates combining directed-rounding C99 evaluation of all 4D terms with transferred 3D oblate interval constants from [Per26c]. All six compiled `-O0`/`-O2` output pairs are byte-identical, and a 36-point exact-spectrum check verifies 4,637,656 eigenvalues with zero violations. A standalone zero-Mathlib Lean 4 (v4.36.0) development proves the algebraic lifted-Prüfer lemmas, checks the 34-breakpoint seam cover and certificate digests, and verifies the global case-split assembly with zero `sorry` and standard axioms only.

**Keywords.** Pólya's conjecture; Dirichlet Laplacian; eigenvalue counting function; four-dimensional oblate spheroid; lifted Prüfer phase; Carlson symmetric elliptic integrals; Vaaler majorant; interval arithmetic; Lean 4.

*Version 1.0.1, 2026-12-19. DOI: [doi:10.5281/zenodo.25419222](https://doi.org/10.5281/zenodo.25419222). This work is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

# Introduction {#sec.intro}

Let $\Omega \subset \mathbb{R}^d$ be a bounded open domain and let $0 < \lambda_1 \le \lambda_2 \le \cdots$ be the eigenvalues of the Dirichlet Laplacian $-\Delta$ on $\Omega$, counted with multiplicity. The counting function is $N_D(\Omega, \lambda) = \#\{j : \lambda_j \le \lambda\}$. Weyl's asymptotic law [Wey11] gives $N_D(\Omega, \lambda) \sim W_d(\Omega, \lambda)$ as $\lambda \to \infty$, where
$$W_d(\Omega, \lambda) = \frac{\omega_d \, |\Omega|}{(2\pi)^d} \, \lambda^{d/2},$$
and $\omega_d = \pi^{d/2}/\Gamma(d/2 + 1)$ is the volume of the unit ball $B^d \subset \mathbb{R}^d$. Pólya [Pol54] conjectured that the leading Weyl term is a universal upper bound at every energy:
$$N_D(\Omega, \lambda) \le W_d(\Omega, \lambda) \qquad \text{for all } \lambda > 0. \tag{P}$$
Pólya proved (P) for plane-tiling domains [Pol61]. Filonov, Levitin, Polterovich and Sher settled Euclidean balls in every dimension [FLPS23] and planar annuli [FLPS26a], while Tang and Wang proved a strict inequality for all bounded simply connected planar domains [TW26]. Recent companion works establish (P) for three-dimensional prolate spheroids [Per26a], four-dimensional prolate spheroids [Per26b], three-dimensional oblate spheroids [Per26c], and continuous families of confocal elliptic annuli [Per26d].

In dimension $d = 4$, scale every oblate spheroid of revolution to the volume of the unit four-ball, $|\Omega| = \omega_4 = \pi^2/2$. Since $\omega_4^2 / (2\pi)^4 = (\pi^4/4)/(16\pi^4) = 1/64$, the Weyl ceiling becomes rational in $k = \sqrt{\lambda}$:
$$W_4(k) = \frac{\lambda^2}{64} = \frac{k^4}{64}.$$
For each aspect ratio $\gamma = c/a \in (0, 1]$, define the volume-normalized four-dimensional oblate spheroid
$$E_\gamma = \Big\{(x_1, x_2, x_3, x_4) \in \mathbb{R}^4 : \frac{x_1^2 + x_2^2 + x_3^2}{a^2} + \frac{x_4^2}{c^2} < 1\Big\}, \qquad a = \gamma^{-1/4}, \quad c = \gamma^{3/4},$$
so that $a^3 c = 1$ and $|E_\gamma| = \omega_4$. Every four-dimensional oblate spheroid is similar to a unique $E_\gamma$, and (P) is scale-invariant. At $\gamma = 1$, $E_1 = B^4$ is the unit four-ball; as $\gamma \to 0^+$, $E_\gamma$ flattens into a thin four-dimensional pancake of equatorial 3-ball radius $\gamma^{-1/4}$ and half-thickness $\gamma^{3/4}$.

```{=latex}
\renewcommand{\thetheorem}{A}
\begin{theorem}[pillars and all-$k$ lifted-Prüfer tail]\label{thm:A}
```

*(i) For every $\gamma \in (0, 1/180] \cup [97/100, 1]$ and every $k > 0$, $N_D(E_\gamma, k^2) \le k^4/64$.*
*(ii) For every $\gamma \in [11/2000, 97/100]$ and every $k \ge R_{\mathrm{tail}}(\gamma)$, $N_D(E_\gamma, k^2) \le k^4/64$, where $R_{\mathrm{tail}}$ is the 28-band step function of Table 1; in particular, the inequality holds unconditionally for every $k \ge 720$.*

```{=latex}
\end{theorem}
\renewcommand{\thetheorem}{\arabic{theorem}}
```

<!-- statement
id: thm-A
label: PROVED
-->

```{=latex}
\begin{proof}
```

Part (i) combines the thin-pancake pillar on $(0, 1/180]$ (ball-plus-slab floor $\chi = \gamma^{3/2}k^2 \le 11.488$, Neumann cylinder slicing up to $\chi = 79$ on $(0, 1/190]$ and $\chi = 72.5$ on $[1/190, 1/180]$, a 41-step finite-$k$ cover of $[1/190, 1/180]$ across $\chi \in [72.5, 500]$, and the uniform thin-pancake asymptotic tail starting at $\chi_0 = 79$ on $(0, 1/190]$ and $\chi_0 = 500$ on $(0, 1/180]$) with the near-ball pillar on $[97/100, 1)$ (where the four-dimensional ball transfer $k_{\mathrm{cov}}(\gamma)$ directly matches or exceeds the near-ball asymptotic tail threshold $R_0$ on all four contiguous sub-bands $[0.97, 0.98]$, $[0.98, 0.99]$, $[0.99, 0.995]$, and $[0.995, 1]$) and the unit-ball theorem [FLPS23] at $\gamma = 1$ (Section 6). Part (ii) is the analytic all-$k$ lifted-Prüfer tail theorem certified across 28 contiguous bands in Section 4.

```{=latex}
\end{proof}
```

```{=latex}
\renewcommand{\thetheorem}{M}
\begin{theorem}[main theorem]\label{thm:main}
```

*For every $\gamma \in (0, 1]$ and every $k > 0$,*
$$N_D(E_\gamma, k^2) \le \frac{k^4}{64}.$$
*Equivalently, every four-dimensional oblate spheroid satisfies Pólya's Dirichlet inequality (P).*

```{=latex}
\end{theorem}
\renewcommand{\thetheorem}{\arabic{theorem}}
\setcounter{theorem}{0}
```

<!-- statement
id: thm-main
label: PROVED
-->

```{=latex}
\begin{proof}
```

We partition $(0, 1] \times (0, \infty)$ across six certified regime families: the thin pancake $(0, 11/2000] \subset (0, 1/180]$ (Theorem A(i)), the 40 low- and mid-$\gamma$ finite-$k$ strips closing $[11/2000, 1/10] \times (0, R_{\mathrm{tail}}(\gamma)]$ (Section 6), the 12 initial low-frequency interior strips closing $[1/10, 189/200] \times (0, 20]$ together with the 881 interior Carlson lifted-Prüfer bridge strips closing $[1/10, 189/200] \times [20, R_{\mathrm{tail}}(\gamma)]$ (Section 5), the ball-transfer floor ($k \le 61.149$) and 10 near-ball Carlson bridge strips closing $[189/200, 97/100] \times (0, 420]$ (Section 5), the 28-band unconditional lifted-Prüfer tail on $[11/2000, 97/100]$ (Theorem A(ii)), and the four-band near-ball pillar on $[97/100, 1]$ (Theorem A(i)). The exact-rational seam verifier (`code/verify_all_seams.py`) and the standalone Lean 4 assembly (Section 7) confirm that every $\gamma$ and $k$ boundary meets with zero gaps.

```{=latex}
\end{proof}
```

**Why lifted Prüfer outperforms direct four-dimensional box counting.** In three dimensions, direct interval Prüfer box certification on a GPU required over 58 hours to close 28 regions up to $R_{\mathrm{tail}} = 1021$ [Per26c]. In four dimensions, the phase-space volume grows as $k^4$, so direct finite-$k$ marching up to a classical asymptotic threshold becomes prohibitively costly. The present proof combines a four-dimensional lifted-Prüfer reduction, inspired by the three-dimensional lifted-Prüfer phase framework of Wu and Peng [WP26], with pointwise algebraic $u$-monotonicity and monotonicity-bounded Carlson symmetric elliptic integrals [Car95]. This lowers the peak interior tail threshold to $R_{\mathrm{tail}} \le 720$ and closes the entire 891-strip interior bridge in 19.2 minutes at `-O0` (5.0 minutes at `-O2`) on a four-core CPU, with zero `libm` calls in the tail and bridge certifiers and zero GPU compute.

Figure 1 maps the global proof architecture across every aspect ratio $\gamma \in (0, 1]$ and spectral parameter $k = \sqrt{\lambda} > 0$, with panel (b) expanding the near-ball region $0.935 \le \gamma \le 1$.

\begin{figure}[H]
\centering
\includegraphics[width=0.96\linewidth]{figures/fig1_region_map.pdf}
\caption{Complete zero-gap cover of the $(\gamma, k)$ plane for four-dimensional oblate spheroids, with translucent fills and borders drawn on top. Panel (a): global cover on $(0, 1] \times (0, \infty)$; the red dashed boundary at $\gamma = 0.945$ marks the near-ball region enlarged in panel (b). Gray: thin-pancake floor on $(0, 0.0055]$ and 12 initial low-frequency interior strips on $[0.10, 0.945] \times (0, 20]$. Teal: 40 low- and mid-$\gamma$ finite-$k$ strips on $[0.0055, 0.10]$. Green: 891 Carlson lifted-Prüfer bridge strips covering $[0.10, 0.97]$ up to $R_{\mathrm{tail}}(\gamma)$. Blue: 28 unconditional lifted-Prüfer all-$k$ tail bands together with the thin-pancake and four-band near-ball asymptotic tails. Orange: four-dimensional ball-transfer pillar.}
\end{figure}

In panel (a) of Figure 1, on the far left ($\gamma \le 0.0055 < 1/180$), the gray thin-pancake floor meets the blue thin tail directly. Across $[0.0055, 0.10]$, 40 teal finite-$k$ strips march from the blue tail boundary all the way down to a zero eigenvalue upper bound $N_{\mathrm{ub}} = 0$ (where $N_{\mathrm{ub}}$ denotes the certified integer upper bound on $N_D(E_\gamma, k^2)$). Across the broad interior $[0.10, 0.945]$, 12 gray initial interior strips close $(0, 20]$ and 881 green Carlson lifted-Prüfer bridge strips (separated by dotted band guides at $k = 140$ and $k = 320$) step up to the blue 28-band tail curve, which peaks at $R_{\mathrm{tail}} = 720$ on $[0.40, 0.50]$. Panel (b) zooms into $0.935 \le \gamma \le 1$: on $[0.945, 0.970]$, the orange ball-transfer floor ($k \le 61.149$) overlaps 10 green bridge strips on $[50, 420]$, meeting the 28th lifted-Prüfer tail band at $k = 420$; above $\gamma = 0.970$, the four orange ball-transfer steps directly overlap the blue four-band near-ball tail all the way to the unit ball $\gamma = 1$.

# Separation of variables and the four-dimensional lifted Prüfer theorem {#sec.lifted}

Set $f = \sqrt{a^2 - c^2} > 0$, $s_0 = c/f = \gamma / \sqrt{1 - \gamma^2}$, and $W_0 = a^2 / f^2 = 1 + s_0^2 = (1 - \gamma^2)^{-1}$. Scaling space by $k = \sqrt{\lambda}$ gives semi-axes $A = a k$, $B = c k$, focal radius $F = f k$, and $D(r) = r^2 + F^2$. Introduce four-dimensional oblate spheroidal coordinates on $E_\gamma$ by writing $(x_1, x_2, x_3) = \sqrt{r^2 + F^2} \sin v \, \omega$ ($\omega \in S^2$, $v \in [0, \pi]$) and $x_4 = r \cos v$, with $r \in [0, B]$ and $\eta = \cos v \in [-1, 1]$.

## Exact reduction to the three-dimensional meridian ODE at half-integer order {#sec.reduction}

Decompose $L^2(S^2)$ into $\mathrm{SO}(3)$ spherical harmonics $Y_\ell$ of degree $\ell \ge 0$, with eigenvalue $\ell(\ell + 1)$ and multiplicity $2\ell + 1$. Substituting $u(r, v, \omega) = R_4(r) S_4(v) Y_\ell(\omega)$ into $-\Delta u = u$ (in rescaled coordinates) separates the problem into:
$$-\frac{1}{\sin^2 v}\big(\sin^2 v \, S_4'\big)' + \Big(\frac{\ell(\ell+1)}{\sin^2 v} - F^2 \cos^2 v\Big) S_4 = \Lambda_4 S_4, \tag{2.1}$$
$$\big(D^{3/2} R_4'\big)' + D^{1/2}\Big(r^2 - \Lambda_4 + \frac{\ell(\ell+1)F^2}{D}\Big) R_4 = 0, \qquad R_4(B) = 0, \tag{2.2}$$
with parity boundary conditions $(R_4(0), R_4'(0)) = (1, 0)$ for even angular index $n$ and $(0, 1)$ for odd $n$.

```{=latex}
\begin{lemma}[exact half-integer meridian reduction]\label{lem:reduction}
```

*Set $\mu = \ell + 1/2$ (so $\mu^2 - 1/4 = \ell(\ell+1)$) and $t = \Lambda_4 + 3/4$. Under the transformations $g(v) = \sqrt{\sin v}\,S_4(v)$ and $R(r) = D(r)^{1/4} R_4(r)$, equations (2.1) and (2.2) become identically*
$$-\frac{1}{\sin v}\big(\sin v \, g'\big)' + \Big(\frac{\mu^2}{\sin^2 v} - F^2 \cos^2 v\Big) g = t \, g, \tag{2.3}$$
$$\big(D(r) R'(r)\big)' + \frac{Q(r)}{D(r)} R(r) = 0, \qquad Q(r) = (r^2 - t) D(r) + \mu^2 F^2, \tag{2.4}$$
*with identical parity data at $r = 0$ and identical zeros on $(0, B)$. Every eigenvalue $t$ of (2.3) satisfies $t > t_*$, where $t_* = \mu^2 - (F - \mu)_+^2$ is the minimum of the angular potential $\mu^2/\sin^2 v - F^2 \cos^2 v$ on $(0, \pi)$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-reduction
label: PROVED
-->

```{=latex}
\begin{proof}
```

On the angular side, writing $\psi = \sin v \, S_4 = \sqrt{\sin v}\,g$ puts both (2.1) and (2.3) into the same Liouville normal form $-\psi'' + (\ell(\ell+1)/\sin^2 v - F^2 \cos^2 v)\psi = (\Lambda_4 + 1)\psi = (t + 1/4)\psi$. Near $v = 0$, $S_4(v) \sim v^\ell$ implies $g(v) \sim v^{\ell + 1/2}$, so $|g'|^2 \sin v \sim v^{2\ell}$ is integrable and $\sin v \, g'(v) g(v) \sim v^{2\ell + 1} \to 0$ for every $\ell \ge 0$. Minimizing $\mu^2/\sin^2 v - F^2 \cos^2 v = \mu^2 - F^2 + \mu^2 \cot^2 v + F^2 \sin^2 v$ over $\sin^2 v \in (0, 1]$ yields the lower bound $t_* = \mu^2 - (F - \mu)_+^2$, and the Rayleigh quotient of (2.3) strictly exceeds $t_*$. On the radial side, direct differentiation yields
$$\big(D^{3/2} R_4'\big)' = D^{1/4}\Big[\big(D R'\big)' - \Big(\frac{1}{2} + \frac{r^2}{4 D}\Big) R\Big] = D^{1/4}\Big[\big(D R'\big)' - \Big(\frac{3}{4} - \frac{F^2}{4 D}\Big) R\Big].$$
Dividing (2.2) by $D^{1/4} > 0$ and substituting $\Lambda_4 = t - 3/4$ and $\ell(\ell+1) = \mu^2 - 1/4$ gives (2.4) identically. Because $(D^{1/4})'(0) = 0$ and $D(r)^{1/4} > 0$, $R$ shares both the parity data at $r = 0$ and the exact zero set of $R_4$ on $(0, B)$.

```{=latex}
\end{proof}
```

## Four-dimensional $S^3$ lifted phase identity {#sec.lift}

Define the angular and radial action integrals
$$I(t) = \frac{1}{\pi} \int_0^\pi \Big(t + F^2 \cos^2 v - \frac{\mu^2}{\sin^2 v}\Big)_+^{1/2} dv, \qquad Y(t) = \frac{1}{\pi} \int_0^B \frac{\sqrt{Q(r)_+}}{D(r)} \, dr,$$
and write $s_{\mathrm{join}} = I(\mu^2)$ for the separatrix value separating the double-well left branch ($t_* < t < \mu^2$) from the single-turning-point right branch ($t \ge \mu^2$). Since $I$ is strictly increasing on $[t_*, \infty)$, we write $t^*(x)$ for its inverse and view $Y(x) = Y(t^*(x))$ as a function of $x = I(t)$.

On the right branch ($t \ge \mu^2$), the radial polynomial satisfies $Q(0) = (\mu^2 - t) F^2 \le 0$ and $Q(-F^2) = \mu^2 F^2 > 0$, so it factors uniquely as
$$Q(r) = (r^2 - r_0^2)(r^2 + d), \qquad r_0 \ge 0, \quad 0 < d < F^2,$$
with unique turning point $r_0$ on $[0, \infty)$ and Airy parameter $\varepsilon(t) = ((r_0^2 + F^2)^2 / (2 r_0^4 (r_0^2 + d)))^{1/3} = k^{-2/3}\tilde{\varepsilon}(\tau; u, \gamma)$ (where $u = \mu/k$ and $\tau = t/k^2$). Let $e_{\mathrm{up}}(\varepsilon) \in (0, 1/2]$ denote the startup self-certified monotone 30-entry upper bound on the right-branch asymptotic phase defect constructed in the proof of Theorem 1 below. On the left branch ($t_* < t < \mu^2$), $Q(r) > 0$ on $[0, \infty)$ and factors as $Q(r) = (r^2 + q_1)(r^2 + q_2)$ with $0 < q_1 \le q_2 < F^2$, $K = (\mu^2 - t)/F = q_1 q_2 / F^3$, $\nu_q = \sqrt{q_2}/F$, and $\rho_q = q_1/q_2$, with total-variation phase loss integral $L(K)$ defined in the proof below.

In the oscillatory zone $Q(r) > 0$, introduce the Liouville-Green arc length $s = \mathrm{arc}(r) = \int \sqrt{Q(r)}/D(r)\,dr$, the Prüfer angle $\theta(r)$ satisfying $\tan \theta = \sqrt{Q}\,R / (D R')$, and the phase defect $E(r) = \theta(r) - \mathrm{arc}(r)$, with asymptotic limit $\pi e(t) = \lim_{r \to \infty} E(r)$ and zero-crossing value $E_{R=0}$ at each Dirichlet zero $R(r_J) = 0$.

```{=latex}
\begin{theorem}[four-dimensional lifted Prüfer identity and row bounds]\label{thm:lifted}
```

*For every $\ell \ge 0$, every $n \ge 0$, and every $F > 0$, let $t_n$ be the $n$-th angular eigenvalue of (2.3) at order $\mu = \ell + 1/2$, and let $C_D(n)$ be the number of zeros of $R(r)$ on $(0, B]$ (inclusive of $r = B$, equal to the right limit $\lim_{\tilde k \to k^+} C_D^{\mathrm{open}}(n; \tilde k)$ since radial zeros move strictly inward as $k$ increases, so upper bounds at $\tilde k > k$ pass to $C_D$ by right-continuity of $W_4(k)$):*
*(i) **Exact lifted phase identity:** $I(t_n) = n + 2 e(t_n)$, and $J(t) = I(t) - 2 e(t)$ is strictly increasing in $t$ for fixed parity.*
*(ii) **Unconditional right-branch cap:** For every $n \ge s_{\mathrm{join}}$, one has $t_n \ge \mu^2$, $0 < E(r_J) < \pi e(t_n) < \pi/2$ at every zero $r_J$, and $e(t_n) \le e_{\mathrm{up}}(\varepsilon(t^*(n))) \le 1/2$. For every $e_* \in [e(t_n), 1/2]$,*
$$C_D(n) \le \max\big(0, \lceil Y(n + 2 e_*) + e_* \rceil - 1\big). \tag{2.5}$$
*(iii) **Unconditional left-branch pairing and join caps:** For each even-odd pair $(2j, 2j+1)$ with $2j < s_{\mathrm{join}}$ centered at $x = 2j + 1$, whenever $t_p < \mu^2$ satisfies $I(t_p) \ge x + z$ with $z \ge \sup_{K' \ge (\mu^2 - t_p)/F} 2 L(K')/\pi$ (sharpened by the exact sector factor $\nu_q < \nu_{\max} = \sqrt{1 - \mu^2/F^2}$),*
$$C_D(2j) \le \max\big(0, \lceil Y(x) + \tfrac{1}{2} + \tfrac{z}{2} \rceil - 1\big), \qquad C_D(2j+1) \le \max\big(0, \lceil Y(x) + \tfrac{z}{2} \rceil - 1\big). \tag{2.6}$$
*Unconditionally for any $2j < s_{\mathrm{join}}$ (including rows straddling $t = \mu^2$), the sharpened Dirichlet join caps give $C_D(2j) = 0$ if $Y(\max(0, 2j - 2/\pi^2)) \le 1/2$, else $C_D(2j) \le \max(1, \lceil Y(x) + 1/2 + 2/\pi^2 \rceil - 1)$, and $C_D(2j+1) \le \max(0, \lceil Y(x) + 1/2 \rceil - 1)$.*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-lifted
label: PROVED
-->

```{=latex}
\begin{proof}
```

For part (i), let $A_r = \mathrm{diag}(\sqrt{D}, \sqrt{D}, \sqrt{D}, r)$ on $\mathbb{R}^4$ and let $Y_{\ell,n}(\omega) = S_{4,\ell,n}(\omega_4) Y_\ell(\omega'/|\omega'|)$ be the normalized angular eigenfunction on $S^3$ with antipodal parity $Y_{\ell,n}(-\omega) = (-1)^{\ell+n} Y_{\ell,n}(\omega)$. Consider the $S^3$ Fourier-Helmholtz transform for $\xi \in S^3$,
$$\Phi(r, \xi) = \int_{S^3} \exp(i \xi \cdot A_r \omega) Y_{\ell,n}(\omega) \, dS_{S^3}(\omega).$$
For $h(\xi) = \exp(i \xi \cdot \eta_0)$ on $S^3$, $-\Delta_{S^3,\xi} h = (|\eta_0|^2 + 3i (\xi \cdot \eta_0) - (\xi \cdot \eta_0)^2) h$, and $|A_r \omega|^2 = D - F^2 \omega_4^2$, so $(-\Delta_{S^3,\xi} - F^2 \xi_4^2)\exp(i \xi \cdot A_r \omega)$ is symmetric in $\xi$ and $\omega$. Integration by parts, $\mathrm{SO}(3)$ equivariance, simplicity of the $n$-th angular eigenvalue, Helmholtz invariance in $y = A_r \xi$, and reflection $r \mapsto -r$ imply $\Phi(r, \xi) = \mathrm{const} \cdot R_4(r) Y_{\ell,n}(\xi)$. Stationary phase at the antipodal poles $\omega = \pm \xi$ on $S^3$ ($dS_{S^3} = \sin^2 \theta \, d\theta \, dS_{S^2}$) gives
$$\Phi(r, \xi) = \Big(\frac{2\pi}{r}\Big)^{3/2} Y_{\ell,n}(\xi)\Big[e^{i(r - 3\pi/4)} + (-1)^{\ell+n} e^{-i(r - 3\pi/4)}\Big] + O(r^{-5/2}),$$
whose leading zeros lie at $r - (\mu + n)\pi/2 \equiv 0 \pmod{\pi}$. Comparing with $\theta(r) = \mathrm{arc}(r) + \pi e + o(1)$ and $\lim_{r \to \infty}(r - \mathrm{arc}(r)) = \frac{\pi}{2}(I(t) + \mu)$ gives $I(t_n) \equiv n + 2 e(t_n) \pmod{2}$. As $F \to 0^+$, $\Lambda_4 \to (\ell+n)(\ell+n+2)$, so $t \to (\mu + n + 1/2)^2 - 1/4 = (\mu + n)(\mu + n + 1) \ge \mu^2 + \mu > \mu^2$ for every $\ell \ge 0$ and $n \ge 0$ (since $\mu = \ell + 1/2 > 0$). Hence $t > \mu^2$ for small $F$, giving $0 < e < 1/2$ (proved independently in part (ii) below) and $I(t) \to \sqrt{(\mu + n + 1/2)^2 - 1/4} - \mu \in (n, n + 1/2)$, so $I(t_n) - 2 e(t_n) - n \in (-1, 1/2)$ forces the even-integer ambiguity to vanish identically by continuity in $F$. Wronskian differentiation of (2.4) shows $J'(t) > 0$.

For part (ii), on $t \ge \mu^2$ write the Prüfer equation (2.4) in arc-length variable $s = \mathrm{arc}(r)$:
$$\frac{d\theta}{ds} = 1 + G(s) \sin(2\theta), \qquad G(s) = \frac{D Q'}{4 Q^{3/2}}.$$
Setting $\zeta = r^2 - r_0^2 > 0$, $c_0 = r_0^2 \ge 0$, $A_0 = c_0 + d > 0$, and $B_0 = c_0 + F^2 > A_0$, we have $G = \sqrt{\zeta + c_0}(\zeta + B_0)(2\zeta + A_0)/(2[\zeta(\zeta + A_0)]^{3/2})$. Differentiating $\ln G$ with respect to $\zeta$ and multiplying by $-4 \zeta(\zeta+A_0)/(2\zeta+A_0)$ yields the exact identity
$$-\frac{\dot{G}}{G^2} = 6 - \frac{4 \zeta(\zeta + A_0)}{2 \zeta + A_0}\Big(\frac{2}{2\zeta + A_0} + \frac{1}{\zeta + B_0} + \frac{1}{2(\zeta + c_0)}\Big),$$
where $\dot{G} = dG/ds$. Because every term in parentheses is positive, $-\dot{G}/G^2 < 6$. Since $B_0 > A_0$ and $c_0 \ge 0$, we have $1/(\zeta + B_0) < 1/(\zeta + A_0)$ and $1/(2(\zeta + c_0)) \le 1/(2\zeta)$, so the subtracted expression is strictly bounded above by
$$\frac{8 \zeta(\zeta + A_0)}{(2\zeta + A_0)^2} + \frac{6\zeta + 2 A_0}{2\zeta + A_0} = 5 - \frac{A_0(3 A_0 + 2\zeta)}{(2\zeta + A_0)^2} < 5,$$
proving $1 < -\dot{G}/G^2 < 6$ identically for all $r > r_0$ (the core algebraic inequality is also formalized in Lean 4 in Section 7). Now pass to the Liouville normal form $w(s) = Q(r)^{1/4} R(r)$, which satisfies $w''(s) + (1 + q(s)) w(s) = 0$ with $q(s) = -\dot{G}(s) - G(s)^2 = G(s)^2(-\dot{G}/G^2 - 1) > 0$. By Sturm comparison against $z''(s) + z(s) = 0$ (using $w(s) \to 0^+$ as $s \to 0^+$), the arc-length locations $0 < \sigma_1 < \sigma_2 < \cdots$ of the Dirichlet zeros $r_J$ satisfy $\sigma_1 < \pi$ (so $E(r_1) = \pi - \sigma_1 > 0$) and $\sigma_{J+1} - \sigma_J < \pi$ (so $E(r_{J+1}) - E(r_J) = \pi - (\sigma_{J+1} - \sigma_J) > 0$). Thus $0 < E(r_1) < E(r_2) < \cdots < \pi e$, giving $e > 0$ and $E_{R=0} < \pi e$. For the upper bound $e < 1/2$, let $\sigma_j^*$ be the consecutive peaks where $\theta(\sigma_j^*) = (j + 1/2)\pi$ ($j \ge 0$). Since $(\cos^2\theta)' = -\sin(2\theta)(1 + G\sin(2\theta))$ and $\cos^2\theta$ vanishes at both endpoints of $[\sigma_j^*, \sigma_{j+1}^*]$, integrating $G\sin(2\theta)$ by parts yields
$$E(\sigma_{j+1}^*) - E(\sigma_j^*) = \int_{\sigma_j^*}^{\sigma_{j+1}^*} \big(\dot{G}(s)\cos^2\theta(s) - G(s)^2\sin^2(2\theta(s))\big)\,ds < 0.$$
Hence $\pi e < E(\sigma_0^*) = \pi/2 - \sigma_0^* < \pi/2$ and $0 < e < 1/2$. At $t = \mu^2$, $J(\mu^2) \le s_{\mathrm{join}}$, so $n \ge s_{\mathrm{join}}$ forces $t_n \ge \mu^2$. Changing variable to $dy = dr/D(r)$ converts (2.4) to $R_{yy} + Q(r(y)) R = 0$ with $dQ/dy|_{r_0} = D(r_0) Q'(r_0) =: \dot z_0^3 > 0$, so scaling $r = r_0 \mp x \ell_A$ at $r_0 > 0$ corresponds to $y_0 - y \approx \pm x / \dot z_0$ with exact Airy length $\ell_A = (D(r_0)^2/Q'(r_0))^{1/3}$ and relative scale $\varepsilon = \ell_A / r_0 = k^{-2/3}\tilde{\varepsilon}(\tau; u, \gamma)$. Using $\tilde y(r) = \ell_A^{-1}\int_{r_0}^r (D_0/D(u))\,du$ with $D_0 = D(r_0)$ cancels $D(r)$ in $R_{\tilde y \tilde y} + (\ell_A^2 Q/D_0^2) R = 0$. Setting $\tilde D(x) = D(r_0 \mp x\ell_A)/D_0$, the identity $D_0 - D_0(1-\varepsilon x)^2 - (D_0 - D(r)) = F^2(1 - (1-\varepsilon x)^2) \ge 0$ for $\varepsilon x \in [0, 2]$ yields $(1 - \varepsilon x)^2 \le \tilde D(x) \le 1$ on the forbidden side ($r = r_0 - x\ell_A$) along with the potential lower bound $q_{\mathrm{pot}}(x) = -\ell_A^2 Q(r)/D_0^2 \ge x(1 - \frac{\varepsilon x}{2})(1 - 2\varepsilon x)$; on the allowed side ($r = r_0 + x\ell_A$), $\tilde D(x) \le (1 + \varepsilon x)^2$ and $x(1 + \frac{\varepsilon x}{2}) \le q_{\mathrm{pot}}(x) \le x(1 + \frac{\varepsilon x}{2})(1 + \varepsilon x)^2$. Integrating the Riccati lower bound and oscillatory bounds across the turning point self-certifies at startup into the 30-entry monotone upper table $e_{\mathrm{up}}(\varepsilon)$ (with $e_{\mathrm{up}}(0) \le 0.2830$ and $e_{\mathrm{up}}(0.45) \le 0.4445$). Since $-1/2 < Y'(I) \le 0$, the algebraic shift inequality gives $Y(n + 2 e_n) + e_n \le Y(n + 2 e_*) + e_*$, yielding (2.5).

For part (iii), on $t_* < t < \mu^2$ factor $Q(r) = (r^2 + q_1)(r^2 + q_2)$ with $0 < q_1 \le q_2 < F^2$, $K = (\mu^2 - t)/F = q_1 q_2 / F^3$, $\nu_q = \sqrt{q_2}/F$, and $\rho_q = q_1/q_2$. Writing $e_0 = 1/2$ for even $n = 2j$ and $e_0 = 0$ for odd $n = 2j + 1$, integrating (2.4) against the WKB amplitude $Q^{-1/4}$ bounds $E_{R=0}/\pi - e_0$, $E_{R=0}/\pi - e$, and $|e - e_0|$ by $L(K)/\pi$, where $K L(K)$ is the Sturm-Liouville phase-variation integral: substituting $w = 1 - \eta^2$, $\Lambda_q(\eta) = w + \rho_q \eta^2$, and $\delta_q(\eta) = (1 - \nu_q^2)\rho_q \eta^2 / \Lambda_q(\eta)$ for $\eta = r/\sqrt{r^2+q_2} \in (0, 1)$, we obtain $K L(K) = \frac{\nu_q}{4}\int_0^1 \sqrt{w/\Lambda_q}[(1 - \delta_q)(5 \Lambda_q - 3 + \rho_q + \rho_q/\Lambda_q) - 4\delta_q(1 + \rho_q/\Lambda_q)]_+\,d\eta$, whose integrand is nonincreasing in $\eta$. Differentiating $q_2(t) = \frac{1}{2}[(F^2 - t) + \sqrt{(F^2 + t)^2 - 4\mu^2 F^2}]$ gives $q_2'(t) > 0$ on $(t_*, \mu^2)$, hence $\nu_q < \nu_{\max} = \sqrt{1 - \mu^2/F^2}$; combined with $K/F = \rho_q \nu_q^4$, we obtain $\nu_q \le \min(1, ((K/F)/\rho_q)^{1/4})$ and $2 K L/\pi \le \nu_{\max} C_{\mathrm{tab}}(\min(1, (K/F)/\nu_{\max}^4))$ with factor $K$ retained on the left, where $C_{\mathrm{tab}}$ is the 23-point upper-bound table self-certified in zero-`libm` outward-rounded C99 at startup. Applying the opposite-parity midpoint pairing inequality around $x = 2j + 1$ yields (2.6). For the unconditional join caps, on every quarter-turn $\theta \in [(m-1/2)\pi, m\pi]$ we have $\sin(2\theta) \le 0$, so $d\theta/ds \le 1$ and $\mathrm{arc}(r_J) \ge J\pi/2$ for every Dirichlet zero $r_J$ ($J \ge 1$). Integrating by parts on $[\sigma_J, \infty)$ with the unimodal bound $G(s) \le 1/s$ (yielding $E(r_J) - \pi e \le 2/\mathrm{arc}(r_J) \le 4/(J\pi)$ and $e \ge -1/\pi^2$) sharpens the even join constant to $2/\pi^2$ for $J \ge 2$ and gives $C_D(2j) = 0$ whenever $Y(\max(0, 2j - 2/\pi^2)) \le 1/2$, while both caps remain valid when $t_n \ge \mu^2$.

```{=latex}
\end{proof}
```

# Pointwise algebraic $u$-monotonicity and Carlson elliptic integrals {#sec.carlson}

Because $I(k^2 \tau; k u, k f) = k I_1(\tau; u)$ and $Y(k^2 \tau; k u, k f, k c) = k Y_1(\tau; u)$ are homogeneous of degree one in $k$ (with $u = (\ell + 1/2)/k$ and $\tau = t / k^2$), precomputing the meridian curves once per $\gamma$-strip turns finite-$k$ certification from per-mode bisection into an $O(1)$-per-row evaluation. For any fixed oblate spheroid $E^*$ with equatorial semi-axis $a^*$ and polar semi-axis $c^*$ (used in Section 5 to dominate a strip of spheroids), let $I_{\max}(u) = I_1(\tau_{\max}(u); u)$ be the maximal angular action at which the radial integral $Y_1(\tau; u)$ vanishes (where $\tau_{\max}(u) = f^2 s_0^2 + u^2 / W_0$), and let $z_1(\tau, u) < 1 < z_2(\tau, u)$ denote the two roots of the quadratic $(z - z_1)(z - z_2) = z^2 - (1 + \tau/f^2) z + u^2/f^2$ on the right branch ($\tau > u^2$).

```{=latex}
\begin{lemma}[pointwise $u$-monotonicity and Airy parameter monotonicity]\label{lem:umono}
```

*For any fixed oblate spheroid $E^*$ and any $0 \le u_a \le u_b$, set $h_a = u_a^2$, $h_b = u_b^2$, and $\delta = h_b - h_a \ge 0$. Then:*
*(i) $I_1(\tau + \delta; u_b) \le I_1(\tau; u_a)$ for every $\tau$; in particular $s_{\mathrm{join}}(u_b) \le s_{\mathrm{join}}(u_a)$ and $I_1(u_b^2 - \sigma; u_b) \le I_1(u_a^2 - \sigma; u_a)$ for every $\sigma > 0$.*
*(ii) $Y_1(I; u_b) \le Y_1(I; u_a)$ and $I_{\max}(u_b) \le I_{\max}(u_a)$ for every $I \ge 0$.*
*(iii) On the right branch, for any $\tau_m > u_a^2$, every $u \ge u_a$, and every $I \ge I_1(\tau_m; u_a)$, the scaled Airy parameter satisfies $\tilde{\varepsilon}(I; u) \le \tilde{\varepsilon}(\tau_m; u_a)$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-umono
label: PROVED
-->

```{=latex}
\begin{proof}
```

Part (i) follows pointwise from $1/\sin^2 v \ge 1$:
$$(\tau + \delta) + f^2 \cos^2 v - \frac{h_a + \delta}{\sin^2 v} = \Big(\tau + f^2 \cos^2 v - \frac{h_a}{\sin^2 v}\Big) - \delta \cot^2 v \le \tau + f^2 \cos^2 v - \frac{h_a}{\sin^2 v}.$$
Solving $I_1(\tau_a; u_a) = I = I_1(\tau_b; u_b)$ then gives $I_1(\tau_a + \delta; u_b) \le I_1(\tau_a; u_a) = I_1(\tau_b; u_b)$, so strict monotonicity of $I_1(\cdot; u_b)$ implies $\tau_b \ge \tau_a + \delta$. Since $1/(1 + s^2) \le 1$, we obtain $f^2 s^2 - \tau_b + (h_a + \delta)/(1 + s^2) \le f^2 s^2 - \tau_a + h_a/(1 + s^2)$ pointwise for all $s \in [0, s_0]$, proving part (ii). For part (iii), write $\sigma_0 = (\tau - u^2)/f^2 > 0$ and $\xi_2 = z_2(\tau, u) - 1 > 0$, where $(z_2 - 1)(1 - z_1) = \sigma_0$. Then $\tilde{\varepsilon}^3 = (1 + \xi_2)^2 / (2 f^2 \xi_2 (\xi_2^2 + \sigma_0))$. By part (i), $\sigma_0 \ge \sigma_{\min} = (\tau_m - u_a^2)/f^2$ and $\xi_2 \ge \xi_{\min} = \sigma_{\min} / (1 - z_1(\tau_m, u_a)) > \sigma_{\min}$. The $\xi_2$-derivative numerator of $(1+\xi_2)^2/(\xi_2(\xi_2^2 + \sigma_{\min}))$ is $-\xi_2^3 - 3 \xi_2^2 + \sigma_{\min}(\xi_2 - 1)$, which is strictly negative for all $\xi_2 > \sigma_{\min} > 0$, yielding part (iii). All three core algebraic inequalities are also formalized in Lean 4 (Section 7).

```{=latex}
\end{proof}
```

**Zero-`libm` monotonicity-bounded Carlson elliptic integrals.** Every scale-invariant meridian integral $s_{\mathrm{join}}(q)$, $Y_1(u^2; u)$, left- and right-branch $I_1, Y_1, I_{\max}$, and the left-branch slope $S = -Y_1'(I_1)$ reduces algebraically to Carlson's symmetric elliptic integrals $R_C, R_F, R_D, R_J$ [Car95]. Because each of $R_C, R_F, R_D, R_J$ is strictly decreasing in every argument and satisfies an exact algebraic duplication law using only $+, -, \times, \div, \sqrt{\ }$, rounding duplication arguments strictly downward (upward) yields a provable upper (lower) bound by induction, terminating purely by elementary monotonicity ($m_{\mathrm{hi}}^{-1/2} \le R_F \le m_{\mathrm{lo}}^{-1/2}$, $m_{\mathrm{hi}}^{-3/2} \le R_D, R_J \le m_{\mathrm{lo}}^{-3/2}$) at approximately $10^{-11}$ outward-rounded precision with zero Taylor-remainder proofs and zero `libm` calls.

# Unconditional all-$k$ lifted-Prüfer tail theorem {#sec.tail}

For fixed $\gamma \in (0, 1)$, let $A(u) = \int_0^{I_{\max}(u)} Y_1(I; u) \, dI$ be the meridian phase-space area in sector $u$.

```{=latex}
\begin{lemma}[exact 4D Weyl cancellation, midpoint bound, and curvature signs]\label{lem:tail_core}
```

*For every $\gamma \in (0, 1)$ and $k > 0$:*
*(i) **Exact 4D Weyl cancellation:** $2 \int_0^a u A(u) \, du = 1/64$ identically in $\gamma$.*
*(ii) **Midpoint $\ell$-sum bound:** With $\mathcal{G}(u) = 2 u A(u)$ extended by $0$ for $u > a$ and $u_\ell = (\ell + 1/2)/k$,*
$$k^4 \Big(\frac{1}{k} \sum_{\ell \ge 0} \mathcal{G}(u_\ell) - \int_0^a \mathcal{G}(u)\,du\Big) \le \frac{3}{32}\sqrt{\gamma}\,k^2.$$
*(iii) **Zero-subtraction convexity and concavity:** On the right branch ($t > \mu^2$), writing $H(\tau) = \frac{1}{2} I'(\tau) + Y'(\tau) = \frac{1}{4\pi f}\int_{W_0}^\infty \big((z - z_1)(z - 1)(z - z_2)\big)^{-1/2} dz > 0$ via the elliptic half-period identity gives*
$$Y''(I) = \frac{H'(\tau) I'(\tau) + H(\tau)(-I''(\tau))}{I'(\tau)^3} > 0,$$
*where every factor is strictly positive with zero subtractions. On the left branch ($t_* < t < \mu^2$), for any constant left-branch phase-loss bound $z_m \ge 0$ (as in (2.6)), the paired function $\mathcal{F}(j) = 2 Y(2j + 1) + z_m$ is strictly concave ($\mathcal{F}''(j) < 0$), certified by intersecting the direct formula with the half-period complement.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-tail-core
label: PROVED
-->

```{=latex}
\begin{proof}
```

Using $I_1'(\tau; u) = \frac{1}{2\pi}\int (\tau + f^2\cos^2 v - u^2/\sin^2 v)_+^{-1/2}\,dv$ and exchanging the $\tau$-integration via $\int_A^B \sqrt{B - \tau}/(2\sqrt{\tau - A})\,d\tau = \frac{\pi}{4}(B - A)_+$ yields the exact representation
$$A(u) = \frac{1}{4\pi} \int_0^{s_0} \frac{ds}{\sqrt{1+s^2}} \int_0^\pi (s^2 + \cos^2 v)\Big(f^2 - \frac{u^2}{(1+s^2)\sin^2 v}\Big)_+ dv.$$
For each fixed $(s, v)$, define $u_{\max} = f\sqrt{1+s^2}\sin v$ and $g_{s,v}(u) = 2 u \big(f^2 - u^2/((1+s^2)\sin^2 v)\big)_+$. Integrating $g_{s,v}(u)$ over $[0, u_{\max}]$ gives $\frac{1}{2} f^4 (1 + s^2)\sin^2 v$; multiplying by $\frac{1}{4\pi}(s^2 + \cos^2 v)/\sqrt{1+s^2}$, integrating over $v \in [0, \pi]$ (yielding $\pi(s^2/2 + 1/8)$), and using $\int_0^{s_0}\sqrt{1+s^2}(s^2/2 + 1/8)\,ds = \frac{1}{8} s_0 (1+s_0^2)^{3/2} = c a^3/(8 f^4)$ gives $2\int_0^a u A(u)\,du = \frac{1}{64} a^3 c = 1/64$, proving (i).

For (ii), set $h = 1/k$. On $(0, u_{\max})$ we have $g_{s,v}''(u) = -12 u / ((1+s^2)\sin^2 v) < 0$, while at $u = u_{\max}$ the slope jumps from $-4 f^2$ to $0$, contributing a positive Dirac delta $+4 f^2 \delta(u - u_{\max})$ to the distributional second derivative $dg'_{s,v}$. On each midpoint cell $I_\ell = [\ell h, (\ell+1)h]$ centered at $u_\ell = (\ell + 1/2)h$, the exact Peano kernel identity gives
$$h \, g_{s,v}(u_\ell) - \int_{\ell h}^{(\ell+1)h} g_{s,v}(u)\,du = -\int_{\ell h}^{(\ell+1)h} K_\ell(u)\,dg'_{s,v}(u),$$
where $K_\ell(u) = \frac{1}{2}\min(u - \ell h, (\ell+1)h - u)^2$ satisfies $0 \le K_\ell(u) \le h^2/8$ everywhere. Because $K_\ell \ge 0$, the positive Dirac delta at $u_{\max}$ contributes a nonpositive term and drops out of the upper bound; bounding $K_\ell(u) \le h^2/8$ on the smooth negative part gives
$$h \sum_{\ell \ge 0} g_{s,v}(u_\ell) - \int_0^{u_{\max}} g_{s,v}(u)\,du \le \frac{h^2}{8}\int_0^{u_{\max}} \frac{12 u}{(1+s^2)\sin^2 v}\,du = \frac{h^2}{8}\cdot 6 f^2 = \frac{3}{4} f^2 h^2.$$
Integrating against $\frac{1}{4\pi}(s^2 + \cos^2 v)/\sqrt{1+s^2}$ using $\int_0^\pi (s^2 + \cos^2 v)\,dv = \pi(s^2 + 1/2)$ and the exact antiderivative $\int_0^{s_0} (s^2 + 1/2)/\sqrt{1+s^2}\,ds = \frac{1}{2} s_0 \sqrt{1+s_0^2} = a c / (2 f^2)$ yields
$$\frac{1}{k}\sum_{\ell \ge 0} \mathcal{G}(u_\ell) - \int_0^a \mathcal{G}(u)\,du \le \frac{1}{4\pi}\cdot \pi \cdot \frac{a c}{2 f^2}\cdot \frac{3}{4} f^2 h^2 = \frac{3}{32} a c \, k^{-2} = \frac{3}{32}\sqrt{\gamma}\,k^{-2}.$$
Multiplying by $k^4$ proves (ii).

For (iii), $(z - z_1)(z - z_2) = z^2 - (1 + \tau/f^2)z + u^2/f^2$ is linear in $\tau$ with derivative $-z/f^2$, so $H'(\tau) > 0$ directly; substituting $Y' = H - \frac{1}{2} I'$ cancels the $1/(z_2 - 1)$ singularity identically.

```{=latex}
\end{proof}
```

**Vaaler majorant, Fresnel exponential sums, and exact all-$k$ dominance.** On each sector $\ell$, the exact Raabe pairing identity $\max(0, \lceil u + 1/2 \rceil - 1) + \max(0, \lceil u \rceil - 1) = \max(0, \lceil 2 u \rceil - 1)$ pairs left-branch rows $(2j, 2j+1)$ with zero $+1/2$ loss, extracting a negative second-Weyl surplus $-\frac{1}{4} s_{\mathrm{join}}(u)$. On the right branch, choosing a lower cutoff $I_0 \ge s_{\mathrm{join}}$ and a split point $I_{\mathrm{split}} \in [I_0, I_{\max}]$ separating the steep and flat right-branch blocks (checked over all admissible $(I_0, I_{\mathrm{split}})$ segments by dynamic programming), Theorem 1(ii) extracts $-(1/2 - e_*)(I_{\max} - I_{\mathrm{split}}) - (2 e_* - 1/2) Y(I_0) - (1 - 2 e_*)(Y(I_0) - Y(I_{\mathrm{split}}))$. Bounding $\lceil t \rceil - 1 \le t - 1/2 + V_H(t)$ via Vaaler's trigonometric polynomial [Vaa85, Theorem 18] produces harmonic exponential sums $\sum_{n \in [a,b] \cap \mathbb{Z}} e(h f(n))$ weighted by $A_{H,h}$. Splitting $[h f'(a), h f'(b)]$ into unit cells $[m - \frac{1}{2}, m + \frac{1}{2}]$ and substituting $f_m(t) = f(t) - m t$: on one-sided cells ($a \ge m$ or $b \le m$, gap $d = \mathrm{dist}(\cdot, m) > 0$), Kuzmin-Landau yields $\cot(\pi d) + 1$, while partial summation against the alternating Fresnel integral yields $\sum \le C_1 \sqrt{k/(h\tilde\rho)} + 1 + 2/\pi$, where $C_1 = \sup_{u \in [0, 1/2]}\sqrt{2}\int_0^{\sqrt u}\sin(2\pi(u-t^2))\,dt \le 0.6740$ is certified at startup and $1 + 2/\pi$ bounds boundary terms via Poisson-Gauss summation; on interior two-sided stationary-phase cells ($a < m < b$), splitting at $d_{\mathrm{opt}} = \min(\frac{1}{2}, \sqrt{h\tilde\rho/(\pi k)})$ gives the transition bound and summing both sides yields $2 C_1 \sqrt{k/(h\tilde\rho)} + 1 + 4/\pi$. Canceling the focal scale $f$ and $\pi$ before interval division and parameterizing $\gamma$-adaptive $(q, p)$ boxes gives a per-box normalized excess upper bound $\bar{E}_i(k)$ for every sector $u_\ell$ in box $i$.

In `code/polya_4d_oblate_tail_cert.c`, all transcendental trig operations (`sin`, `cos`, `cot`) and `sqrt` use zero-`libm` software IEEE-754 SSE2 directed-rounding interval Taylor polynomials and bit-level verified Heron iterations (`FMA = 0`, hardware `sqrtsd = 0`, `x87 = 0`, `libm = 0`), with no empirical floating-point padding.

To extend a single finite check at $k = R_0$ unconditionally to **all** $k \in [R_0, \infty)$, observe term by term that every contribution to $\bar{E}_i(k)$ is bounded above by its fixed $k = R_0$ evaluation $\bar{E}_i(R_0)$:

1. Because $e_{\mathrm{up}}(\cdot)$ is nondecreasing and $k^{-2/3} \le R_0^{-2/3}$ for all $k \ge R_0$, the fixed constant $e_r = e_{\mathrm{up}}(R_0^{-2/3}\tilde{\varepsilon}_r) \in [e(t_n), 1/2]$ remains a valid right-branch phase bound in Theorem 1(ii) for every $k \ge R_0$, so every leading $O(1)$ integral and Vaaler constant coefficient is independent of $k$.
2. For each Vaaler harmonic $h \in \{1, \dots, H\}$ and slope subinterval $[a, b] \subset [m - 1/2, m + 1/2]$, let $\tilde{\rho} > 0$ be the scale-invariant lower bound on $|Y_1''(I_1)|$ over the subinterval, so that $|Y''(I)| = k^{-1}|Y_1''(I_1)| \ge \tilde{\rho}/k$. Then every candidate in the Titchmarsh exponential-sum bound divided by $k$ has the form $c_0 + c_1 / \sqrt{h \tilde{\rho} k} + c_2 / k$, where $c_0, c_1, c_2 \ge 0$ depend only on $h$, the subinterval geometry, and any fixed Titchmarsh slope-splitting parameter $d_0 > 0$ chosen at $k = R_0$; this expression is monotonically nonincreasing for $k \ge R_0$.
3. On a left-branch block at scaled separatrix distance $\tilde{K} = (\mu^2 - t_p)/(k F) = (u^2 - \tau_p)/f > 0$, the phase-loss cap $z_m(k)$ satisfies $z_m(k) \le \nu_{\max} C_{\mathrm{tab}}(\min(1, (\tilde{K}/f)/\nu_{\max}^4)) / (k \tilde{K})$ (with $C_{\mathrm{tab}}$ the 23-point startup table of Theorem 1(iii)), so $z_m(k)$ and every per-block integer rounding constant scale as $1/k$ and decrease strictly for $k \ge R_0$.
4. Replacing each per-sector excess $E_{\mathrm{sector}}(\ell; k)/k \le \bar{E}_i(k)$ by the **$k$-independent** constant upper bound $\bar{E}_i(R_0)$ *before* Abel summation over $i$ (valid since $2\ell + 1 > 0$) yields
$$\frac{B_{\mathrm{tail}}(k, \gamma) - W_4(k)}{k^3} \le \sum_{i} w_i \bar{E}_i(R_0) + \sum_{i} \Big(\frac{u_i}{k} + \frac{1}{4 k^2}\Big)|\bar{E}_i(R_0) - \bar{E}_{i-1}(R_0)| + \frac{3\sqrt{\gamma}}{32 k},$$
in which every $k$-dependent coefficient is positive and strictly decreasing for $k \ge R_0$.

Consequently, certifying a strictly positive normalized margin at $k = R_0$ in `code/polya_4d_oblate_tail_cert.c` proves $N_D(E_\gamma, k^2) \le k^4/64$ for **all** $k \in [R_0, \infty)$ and all $\gamma$ in the band. Table 1 lists all 28 contiguous bands covering $[0.0055, 0.9700]$, all certified with zero `libm`, zero FMA, passing startup self-certification, and byte-identical `-O0` and `-O2` outputs (`results/tail_28_O0.txt`, peak $R_{\mathrm{tail}} = 720$).

| Band $[\gamma_{\mathrm{lo}}, \gamma_{\mathrm{hi}}]$ | $R_{\mathrm{tail}}$ | min margin | Band $[\gamma_{\mathrm{lo}}, \gamma_{\mathrm{hi}}]$ | $R_{\mathrm{tail}}$ | min margin |
|---|---:|---:|---|---:|---:|
| $[0.0055, 0.0100]$ | 190 | $2.477 \times 10^{-2}$ | $[0.2000, 0.2500]$ | 655 | $9.7 \times 10^{-5}$ |
| $[0.0100, 0.0200]$ | 170 | $1.908 \times 10^{-2}$ | $[0.2500, 0.3000]$ | 675 | $1.42 \times 10^{-4}$ |
| $[0.0200, 0.0400]$ | 185 | $5.196 \times 10^{-3}$ | $[0.3000, 0.3500]$ | 700 | $1.71 \times 10^{-4}$ |
| $[0.0400, 0.0600]$ | 210 | $1.030 \times 10^{-3}$ | $[0.3500, 0.4000]$ | 705 | $4.0 \times 10^{-5}$ |
| $[0.0600, 0.0700]$ | 235 | $2.737 \times 10^{-3}$ | $[0.4000, 0.4500]$ | 720 | $1.16 \times 10^{-4}$ |
| $[0.0700, 0.0800]$ | 255 | $9.18 \times 10^{-4}$ | $[0.4500, 0.5000]$ | 720 | $1.47 \times 10^{-4}$ |
| $[0.0800, 0.0850]$ | 265 | $6.08 \times 10^{-4}$ | $[0.5000, 0.5500]$ | 700 | $1.8 \times 10^{-5}$ |
| $[0.0850, 0.0900]$ | 280 | $1.410 \times 10^{-3}$ | $[0.5500, 0.6000]$ | 670 | $2.7 \times 10^{-5}$ |
| $[0.0900, 0.0950]$ | 290 | $1.412 \times 10^{-3}$ | $[0.6000, 0.6500]$ | 635 | $2.2 \times 10^{-5}$ |
| $[0.0950, 0.1000]$ | 305 | $1.038 \times 10^{-3}$ | $[0.6500, 0.7200]$ | 590 | $3.1 \times 10^{-5}$ |
| $[0.1000, 0.1050]$ | 320 | $6.53 \times 10^{-4}$ | $[0.7200, 0.8000]$ | 520 | $9.7 \times 10^{-5}$ |
| $[0.1050, 0.1250]$ | 395 | $1.370 \times 10^{-3}$ | $[0.8000, 0.8700]$ | 470 | $1.31 \times 10^{-4}$ |
| $[0.1250, 0.1500]$ | 455 | $1.97 \times 10^{-4}$ | $[0.8700, 0.9450]$ | 420 | $3.2 \times 10^{-5}$ |
| $[0.1500, 0.2000]$ | 590 | $7.4 \times 10^{-5}$ | $[0.9450, 0.9700]$ | 420 | $5.751 \times 10^{-3}$ |

Table 1: Certified unconditional lifted-Prüfer all-$k$ tail radii $R_{\mathrm{tail}}(\gamma)$ across 28 contiguous bands covering $[0.0055, 0.9700]$ (`results/tail_28_O0.txt`, byte-identical to `tail_28_O2.txt`).

Across all 28 bands of Table 1, every certified normalized margin stays strictly positive, ranging from $1.8 \times 10^{-5}$ on $[0.5000, 0.5500]$ up to $2.477 \times 10^{-2}$ at the thin end $[0.0055, 0.0100]$. Because $R_{\mathrm{tail}}(\gamma)$ never exceeds $720$, the entire finite-$k$ interior beneath this step curve remains well within reach of the Carlson lifted-Prüfer bridge developed next.

# Carlson lifted-Prüfer interior bridge and exact-spectrum cross-check {#sec.bridge}

On each strip $[g_a, g_b] \subset [0.1000, 0.9700]$, `code/polya_4d_oblate_bridge_cert.c` widens endpoints outward by 1 ulp, constructs the exact dominating spheroid $E^*$ with semi-axes $A = a_{\mathrm{up}}(g_{a,\mathrm{lo}})$ and $C = c_{\mathrm{up}}(g_{b,\mathrm{hi}})$ (so $E_\gamma \subset E^*$ for all $\gamma \in [g_a, g_b]$, giving $N_D(E_\gamma, k^2) \le N_D(E^*, k^2)$ by Dirichlet domain monotonicity), and precomputes the scale-invariant Carlson meridian curves once per strip on a partition $0 = u_0 < u_1 < \cdots < u_{N_u} = A$.

By Lemma 2 and Lemma 3(iii), on every sector $u \in [u_a, u_b]$:

- **Right branch ($M_R = 26$ nodes):** strict convexity of $Y_1(\cdot; u_a)$ makes the piecewise linear secant between outward-rounded nodes $(I_{\mathrm{up}}[r], Y_{\mathrm{up}}[r])$ a rigorous upper bound on $Y_1(x; u_a)$, combined with $e_{\mathrm{use}} = e_{\mathrm{up}}(k^{-2/3}\tilde{\varepsilon}_{\mathrm{up}})$.
- **Left branch ($M_L = 18$ nodes):** strict concavity of $Y_1(\cdot; u_a)$ on $[0, s_{\mathrm{join}}(u_a)]$ makes both left and right tangents rigorous upper bounds up to $s_{\mathrm{join},\mathrm{dn}}$, switching to pure monotonicity on the sliver $(s_{\mathrm{join},\mathrm{dn}}, s_{\mathrm{join},\mathrm{up}})$.
- **Adaptive backward $k$-march:** Starting from $k_{\mathrm{cur}} = k_{\mathrm{hi}}$, each step computes the certified integer upper bound $B_{\mathrm{cert}}(k_{\mathrm{cur}})$ (verifying exact `double` representability) and advances to $k_{\mathrm{next}} \ge (64 B_{\mathrm{cert}})^{1/4}$ via an intermediate threshold $\lambda_{\mathrm{next}} > 0$ satisfying the explicit downward-rounded checks $\lambda_{\mathrm{next}}^2 \ge 64 B_{\mathrm{cert}}$ and $k_{\mathrm{next}}^2 \ge \lambda_{\mathrm{next}}$, proving $N_D(E_\gamma, k^2) \le B_{\mathrm{cert}} \le k_{\mathrm{next}}^4/64 \le k^4/64$ on $[k_{\mathrm{next}}, k_{\mathrm{cur}}]$.

| Bridge band | $\gamma$ coverage | $k$ interval | $N_u$ | Strips | March steps | $\min \Delta k$ | $\min \mathrm{slack}/k^3$ |
|---|---|---|---:|---:|---:|---:|---:|
| Band I | $[0.1000, 0.9450]$ | $[20, 140]$ | 512 | 123 | 17,734 | 0.2443 | $+0.01501$ |
| Band II | $[0.1000, 0.9450]$ | $[140, 320]$ | 1024 | 265 | 56,330 | 0.4899 | $+0.03055$ |
| Band III (16 sub-bands) | $[0.1050, 0.9450]$ | $[320, R_{\mathrm{tail}}]$ | 1536 to 2048 | 493 | 181,950 | 0.4645 | $+0.02898$ |
| Near-ball bridge | $[0.9450, 0.9700]$ | $[50, 420]$ | 1536 | 10 | 4,318 | 0.6489 | $+0.04046$ |
| **Total bridge** | **$[0.1000, 0.9700]$** | **see bands above** | | **891** | **260,332** | **0.2443** | **$+0.01501$** |

Table 2: Summary of the 891 certified Carlson lifted-Prüfer bridge strips (`results/bridge_891_O0.txt`, byte-identical to `bridge_891_O2.txt`). Band $[0.1000, 0.1050]$ has $R_{\mathrm{tail}} = 320$ and is closed directly by Band II.

Table 2 summarizes the four certified bridge bands across $[0.1000, 0.9700]$: 891 strips and 260,332 adaptive backward $k$-march steps close the entire interior up to $R_{\mathrm{tail}}(\gamma)$ with a minimum step size of $\Delta k = 0.2443$ and a global normalized safety margin of $+0.01501$. Increasing the angular partition from $N_u = 512$ in Band I to $N_u = 2048$ in the highest sub-bands of Band III keeps the discretization overhead smaller than the second-Weyl surplus throughout the upper frequency range. Figure 2 plots the resulting all-$k$ tail profile alongside the per-strip normalized slack across all 891 bridge strips.

\begin{figure}[H]
\centering
\includegraphics[width=0.96\linewidth]{figures/fig2_tail_and_margins.pdf}
\caption{Left: certified all-$k$ tail threshold $R_{\mathrm{tail}}(\gamma)$ across all 28 lifted-Prüfer bands (solid navy step curve, peaking at 720) and the four near-ball tail bands on $[0.97, 1]$ (dashed navy steps), together with the four-dimensional ball-transfer ceiling $k_{\mathrm{cov}}(\gamma)$ (orange). Right: minimum certified normalized safety margin $\min(W_4 - B_{\mathrm{cert}})/k^3$ for every one of the 891 bridge strips, staying strictly above the global floor $+0.01501$.}
\end{figure}

Figure 2 displays the quantitative margins across the full interior. In panel (a), the 28-band step curve $R_{\mathrm{tail}}(\gamma)$ starts at $190$ on $[0.0055, 0.0100]$, dips to $170$ on $[0.0100, 0.0200]$, steps upward to its peak $720$ on $[0.40, 0.50]$, and drops to $420$ on $[0.87, 0.97]$; on $[0.97, 1]$, the orange ball-transfer curve rises past $k = 156.73$ at $\gamma = 0.97$, $226.57$ at $0.98$, $473.11$ at $0.99$, and $925.41$ at $0.995$, matching or exceeding every dashed near-ball tail step. In panel (b), every strip of the 891-strip bridge stays cleanly above zero, with Band I touching the global minimum $+0.01501$ near $\gamma \approx 0.37$, Bands II and III lying between $+0.029$ and $+0.107$, and the 10 near-ball strips on $[0.945, 0.970]$ sitting above $+0.040$.

**Exact-eigenvalue cross-check (36 points, 4,637,656 eigenvalues, 0 violations).** To verify the certified lifted-Prüfer upper bound $B_{\mathrm{cert}}$ directly against the true Dirichlet spectrum, `code/polya_4d_oblate_exact_probe.c` computes exact eigenvalues via Gegenbauer tridiagonal Sturm bisection and scaled Prüfer integration at all 36 grid points $(\gamma, k) \in \{0.05, 0.10, 0.25, 0.50, 0.70, 0.90\} \times \{10, 20, 30, 40, 60, 80\}$. Across all 36 points (`results/probe36_O0.txt`, byte-identical to `probe36_O2.txt`), $B_{\mathrm{cert}} \ge N_{\mathrm{exact}}$ holds with **zero violations** across a total of 4,637,656 counted exact eigenvalues, and $B_{\mathrm{cert}}$ tracks the exact count tightly (for example, at $k = 80$ and $\gamma = 0.50$: $N_{\mathrm{exact}} = 594{,}503$, $B_{\mathrm{cert}} = 610{,}161$, $W_4 = 640{,}000$; at $\gamma = 0.90$: $N_{\mathrm{exact}} = 597{,}781$, $B_{\mathrm{cert}} = 609{,}451$).

\begin{figure}[H]
\centering
\includegraphics[width=0.96\linewidth]{figures/fig3_exact_spectrum_check.pdf}
\caption{Exact-eigenvalue cross-check across 36 test points. Left: exact Weyl margin $(W_4 - N)/k^3$ (blue) versus certified Carlson lifted-Prüfer margin $(W_4 - B_{\mathrm{cert}})/k^3$ (teal) at $k = 80$. Right: certified normalized margin versus $k$ for all six aspect ratios, showing zero violations and stable positive $O(k^3)$ behavior.}
\end{figure}

Figure 3 confirms that the certified lifted-Prüfer bound captures a large fraction of the true second-Weyl margin without decaying as $k$ grows. In panel (a), at $k = 80$, the certified teal bars sit strictly below the exact blue bars at every $\gamma$ (confirming $B_{\mathrm{cert}} \ge N_{\mathrm{exact}}$) while preserving between $65\%$ and $94\%$ of the true margin. In panel (b), all six curves remain strictly positive across $k \in \{10, 20, 30, 40, 60, 80\}$ and level off to positive constants, consistent with the negative surface-area second term of Weyl's law.

# Boundary pillars and low-frequency closure {#sec.pillars}

Four boundary pillars complete the zero-gap partition of $(0, 1] \times (0, \infty)$:

1. **Thin pancake pillar $(0, 1/180]$.** Setting $\chi = \gamma^{3/2}\lambda = c^2 k^2$, matching the three-dimensional ball bound [FLPS23] with the exact Dirichlet slab spectrum gives the $\gamma$-independent floor $\Phi_{\mathrm{thin}}(\chi) = \frac{128}{9\pi} \sum_{n \ge 1} (\chi - n^2\pi^2/4)_+^{3/2} / \chi^2 < 1$, certified on $(0, 11.488]$ over $2 \times 10^6$ outward-rounded cells ($\sup \Phi_{\mathrm{thin},\mathrm{up}} = 0.9999807$, via the pancake floor certifier in `code/`). Neumann cylinder slicing ($K = 24$, via the pancake slice certifier in `code/`) extends the floor to $\chi = 79$ on $(0, 1/190]$ (`results/thin_slice_190.txt`, max ratio $0.999187$) and $\chi = 72.5$ on $(0, 1/180]$ (`results/thin_slice_180.txt`, max ratio $0.999703$). On $(0, 1/190]$ ($\chi_0 = 79$, margin $+1.924 \times 10^{-3}$) and $[1/190, 1/180]$ (41-step finite-$k$ cover bridging $\chi \in [72.5, 500]$ to $\chi_0 = 500$, margin $+2.830 \times 10^{-5}$), `results/thin_tail_cert.json` transfers the 3D oblate constants from [Per26c] by writing $N_D^{(4)}(E_\gamma, k^2) = \sum_{\ell \ge 0} 2(\ell + 1/2)\,C_D^{(3)}(\ell + 1/2; k)$: substituting continuous weight $2\mu = 2\ell + 1$ on the half-integer grid shifts the 3D azimuthal trapezoidal sum into a midpoint-rule sum over $\mu = \ell + 1/2$, trading the $\mu = 0$ axis term for $2\varepsilon_1 / X_0^2$ and scaling the remaining separation and bottom losses across adjacent grid cells by the factor $Q = (1 + 1/X_0)^2$, while computing the 4D turning-point cost $v_{\mathrm{tv},4}$ directly in outward-rounded C99. Since $0.0055 = 11/2000 < 1/180 = 0.005555\dots$, this overlaps the lifted-Prüfer regime strictly.
2. **Low- and mid-$\gamma$ finite-$k$ strips $[0.0055, 0.1000]$.** The low-frequency finite-$k$ certifier (`code/polya_4d_oblate_lowk_cert.c`, Gegenbauer spectrum slicing with Weyl backward-error Sturm shift plus two-stage interval Prüfer slabs using zero-`libm`, zero-`hwsqrt`, zero-`x87`, zero-`FMA` SSE2 software `sqrt` and directed-rounding Taylor series for `sin`/`cos`/`atan2`/`tanh`, byte-identical `-O0 == -O2`) closes 24 contiguous strips on $[0.0055, 0.0600]$ (`results/lowg_O0.jsonl`, marching down from $k_{\mathrm{end}} \in [220, 305] \ge R_{\mathrm{tail}}$) and 16 contiguous strips on $[0.0600, 0.1000]$ (`results/midg_O0.jsonl`, marching down from $k_{\mathrm{end}} = R_{\mathrm{tail}} \in [235, 305]$), all 40 reaching $N_{\mathrm{ub}} = 0$.
3. **Initial low-frequency interior $[0.1000, 0.9450] \times (0, 20]$.** The same certifier closes 12 contiguous strips covering $[0.1000, 0.9450]$ from $k = 20$ down to $N_{\mathrm{ub}} = 0$ in 0.173\ s at `-O0` (`results/lowk_interior_O0.jsonl`).
4. **Ball transfer and near-ball pillar $[0.9450, 1]$.** Using $E_\gamma \subset B^4(0, a)$ and $W_4(E_\gamma, \lambda) = \gamma W_4(B^4, a^2\lambda)$ with the four-dimensional Bessel zero upper bound $U(\mu)$ of [FLPS23] ($\nu = \ell + 1$, multiplicity $(\ell + 1)^2$), whenever $U(\mu) \le \gamma_{\mathrm{lo}} W_4(B^4, \mu)$ holds for all $\mu \in (0, \mu_{\mathrm{cert}}(\gamma_{\mathrm{lo}})]$, monotonicity in $\gamma$ gives immediately that for **every** $\gamma \in [\gamma_{\mathrm{lo}}, 1]$ and every $\lambda \le \lambda_{\mathrm{cov}}(\gamma_{\mathrm{lo}}) = \gamma_{\mathrm{lo}}^{1/2} \mu_{\mathrm{cert}}(\gamma_{\mathrm{lo}})$, we have $a(\gamma)^2 \lambda = \gamma^{-1/2}\lambda \le \gamma_{\mathrm{lo}}^{-1/2}\lambda \le \mu_{\mathrm{cert}}(\gamma_{\mathrm{lo}})$, whence
$$N_D(E_\gamma, \lambda) \le N_D(B^4, a^2\lambda) \le U(a^2\lambda) \le \gamma_{\mathrm{lo}} W_4(B^4, a^2\lambda) \le \gamma W_4(B^4, a^2\lambda) = W_4(E_\gamma, \lambda).$$
Evaluating 55,651 geometric cells (`results/ball_transfer_cert.json`) certifies $k_{\mathrm{cov}}(0.93) = 61.149$ (covering all of $[0.945, 0.970]$ strictly past the $k = 50$ bridge start), $k_{\mathrm{cov}}(0.97) = 156.73 \ge 156$, $k_{\mathrm{cov}}(0.98) = 226.57 \ge 226$, $k_{\mathrm{cov}}(0.99) = 473.11 \ge 473$, and $\lambda_{\mathrm{cov}}(0.995) = 856{,}390.839 > 925.41^2 = 856{,}383.6681$ (so $k_{\mathrm{cov}}(0.995) = 925.41387 > 925.41$). On $[0.97, 1)$, all four contiguous sub-bands $[0.97, 0.98]$ ($R_0 = 156$, margin $+2.436 \times 10^{-3}$), $[0.98, 0.99]$ ($R_0 = 226$, margin $+1.824 \times 10^{-2}$), $[0.99, 0.995]$ ($R_0 = 473$, margin $+1.107 \times 10^{-2}$), and $[0.995, 1]$ ($R_0 = 925.41$, margin $+3.540 \times 10^{-2}$) are closed for all $k \ge R_0$ by `results/nearball_tail_cert.json` (hybrid directed-rounding C99 for all 4D terms and turning-point term $v_{\mathrm{tv},4}$ combined with transferred 3D oblate `mpmath.iv` constants from [Per26c]), strictly below $k_{\mathrm{cov}}(\gamma_{\mathrm{lo}})$ on every sub-band. The endpoint $\gamma = 1$ holds by [FLPS23].

# Lean 4 formal assembly {#sec.lean}

The standalone Lean 4 (`v4.36.0`) development in `lean/` [dMU21] uses zero external libraries (no Mathlib), totals 1,370 lines across seven `.lean` files, and compiles cleanly with `lake build` in 8.0 seconds with zero warnings, zero `sorry`, zero `native_decide`, and zero custom axioms:

```text
OrderedField.lean    OrderedField class, ExactRat model
WeylCounting.lean    fourth_mono, dominating_spheroid_step,
                     backward_march_chain
LiftedPrufer.lean    angular_integrand_u_mono,
                     radial_integrand_u_mono,
                     right_branch_shift_bound,
                     left_pair_midpoint_bound,
                     airy_eps_derivative_neg,
                     right_branch_prufer_g_bound_core
TailBands.lean       28 lifted-Prufer + 4 near-ball bands
StripCover.lean      34 breakpoints, 33 intervals, 891 strips,
                     260,332 steps, 18 SHA-256 digests
MasterAssembly.lean  polya_4d_oblate_master_assembly,
                     consistency witness
Polya4DOblate.lean   root module importing all six submodules
```

The case-split assembly theorem over any ordered field $R$ states that if `Cs : Polya4DOblateCertificates R` supplies the six regime bounds and `h_ball : forall k : R, 0 < k -> Cs.N 1 k <= Cs.C * fourth k` holds at the unit ball, then `Cs.N g k <= Cs.C * fourth k` holds for all `0 < g <= 1` and all `0 < k`. Checking all 30 exported theorems via `#print axioms` (archived in `lean/axioms_check.txt`) reports only standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`), with 16 of the 30 theorems depending on no axioms at all.

**Trust boundary.** The Lean development formally proves the algebraic lifted-Prüfer monotonicity, shift, pairing, Airy derivative, and right-branch Prüfer derivative-ratio lemmas (`LiftedPrufer.lean`), the backward-march induction (`WeylCounting.lean`), the 34-breakpoint exact rational seam cover and 18-file SHA-256 digest table (`StripCover.lean`), the 28-band lifted-Prüfer and 4-band near-ball tables (`TailBands.lean`), and the global case-split assembly (`MasterAssembly.lean`, with an abstract breakpoint map `Cs.bp` whose consistency is witnessed on `ExactRat`). It does not formalize PDE separation of variables, special-function integrals, C99 directed-rounding execution, or the imported three-dimensional oblate `mpmath.iv` constants from [Per26c]; those are established analytically in Sections 2 to 6 and verified by the C99 binaries and `code/verify_all_seams.py`.

# Reproducibility and verification {#sec.repro}

All nine C99 programs in `code/` (eight certifiers and one exact-spectrum probe) are compiled at both `-O0` and `-O2` with `-std=c99 -D_XOPEN_SOURCE=700 -frounding-math -fno-fast-math -ffp-contract=off -mno-fma -fno-builtin` (adding `-fopenmp` for `polya_4d_oblate_lowk_cert.c`). Disassembly via `objdump -d` confirms zero fused multiply-add instructions across all 18 compiled binaries (`code/build_certs.sh`, archived in `code/build_certs.txt`). All six compiled `-O0`/`-O2` output pairs (`tail_28`, `bridge_891`, `lowk_interior`, `lowg`, `midg`, `probe36`) are byte-identical, and `code/build_certs.sh` fully regenerates and byte-matches `nearball_tail_cert.json`, `thin_tail_cert.json`, `thin_slice_190.txt`, and `thin_slice_180.txt` in `results/` at both `-O0` and `-O2` alongside live `-O0 == -O2` spot checks of `pancake_floor`, `ball_transfer`, `tail`, `bridge`, and `lowk`. Total verification wall time for the entire 891-strip interior bridge on a four-core CPU is 19.2 minutes at `-O0` (5.0 minutes at `-O2`), with zero GPU compute required.

```text
bash code/build_certs.sh build_work
python3 code/verify_all_seams.py
cd lean && lake build
```

The independent verifier `code/verify_all_seams.py` recomputes all 18 SHA-256 digests (covering 12 distinct byte contents, including six byte-identical `-O0`/`-O2` pairs) against `results/SHA256SUMS.txt` and `lean/Polya4DOblate/StripCover.lean`, verifies `-O0 == -O2` byte identity on all six pairs, checks every boundary seam across Pillar 1 (thin slicing, 41-step cover, and thin asymptotic tail), Pillar 2 (52 low-frequency strips), Pillar 3 (891 bridge strips and 28 tail bands), and Pillar 4 (ball transfer and all four near-ball asymptotic tail sub-bands on $[0.97, 1]$), verifies `0` violations across all 36 exact-spectrum probe points (4,637,656 eigenvalues), cross-checks all 28 lifted-Prüfer and 4 near-ball rows in `lean/Polya4DOblate/TailBands.lean`, and writes `results/seam_coverage.json`.

# Prior work {#sec.prior}

A search of arXiv, OpenAlex, Crossref, Zenodo, GitHub, and Hexagon (19 December 2026) and the Lean Zulip archive (to 25 October 2026) found no earlier proof or Lean formalization of Pólya's conjecture for four-dimensional oblate spheroids. Foundational results include Weyl's eigenvalue law [Wey11], Pólya's conjecture and plane-tiling theorem [Pol54, Pol61], the Euclidean ball theorem in all dimensions by Filonov, Levitin, Polterovich and Sher [FLPS23], their planar annulus theorem [FLPS26a], and the strict planar simply-connected theorem of Tang and Wang [TW26]. Companion papers in this series settle three-dimensional prolate spheroids [Per26a], four-dimensional prolate spheroids [Per26b], three-dimensional oblate spheroids [Per26c], and confocal elliptic annuli [Per26d]. The lifted Prüfer phase architecture was inspired by the three-dimensional spheroid work of Wu and Peng [WP26], adapted here with self-contained proofs of the four-dimensional half-integer meridian reduction, the $S^3$ Fourier-Helmholtz lift, the right-branch Prüfer derivative bounds, pointwise $u$-monotonicity, and zero-`libm` Carlson elliptic integrals [Car95]. Recent preprints on related Pólya inequalities study higher-dimensional Neumann balls [FLPS26b, Li26c], Neumann annuli and annular sectors [DS26a, DS26b], spherical shells and Aharonov-Bohm annuli [Li26a, Li26b], and hyperbolic balls [DZ26]. Exponential-sum and trigonometric-majorant tools come from Titchmarsh [Tit86] and Vaaler [Vaa85], and the formal assembly uses Lean 4 [dMU21].

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/polya-4d-oblate-spheroids (DOI: 10.5281/zenodo.25419222). The repository contains:

- `code/`: nine directed-rounding C99 programs (eight certifiers for the interior tail, Carlson bridge, low-frequency strips, pancake floor, pancake slicing, thin tail, near-ball tail, and ball transfer, plus the exact-spectrum probe), the build and FMA-audit script `build_certs.sh`, the independent seam and SHA-256 verifier `verify_all_seams.py`, and the figure generator `make_figures.py`.
- `results/`: all 18 certified result files (12 distinct byte contents, including six byte-identical `-O0`/`-O2` pairs, ball transfer, thin pancake slicing/tail/cover, four-band near-ball tail, and the 36-point exact-spectrum check), `SHA256SUMS.txt`, and `seam_coverage.json`.
- `lean/`: the standalone Lean 4 (`v4.36.0`) development (`Polya4DOblate`, 1,370 lines, 0 `sorry`, 0 `native_decide`) and archived axiom check `axioms_check.txt`.
- `intro/`: a plain-language companion introduction with figures.

# Acknowledgements {#sec.acknowledgements .unnumbered}

We are grateful to Nikolay Filonov, Michael Levitin, Iosif Polterovich and David Sher for their Euclidean ball theorem and Bessel zero bounds [FLPS23], and to P. Wu and Q. Peng [WP26] whose lifted Prüfer phase architecture for three-dimensional spheroids inspired the four-dimensional lifted reduction developed here.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for exploratory computation, derivations, C99 and Lean 4 code, checks, figures, literature search and drafting.

# References {#sec.references .unnumbered}

\setlength{\parskip}{0.45\baselineskip}

[Car95] B. C. Carlson, "Numerical computation of real or complex elliptic integrals", Numer. Algorithms 10 (1995), 13-26. https://doi.org/10.1007/BF02198293

[dMU21] L. de Moura, S. Ullrich, "The Lean 4 theorem prover and programming language", in: Automated Deduction, CADE 28, Lecture Notes in Computer Science 12699, Springer, 2021, 625-635. https://doi.org/10.1007/978-3-030-79876-5_37

[DS26a] G. Dai, Y. Sun, "Pólya's conjecture for Neumann eigenvalues of annuli", arXiv:2610.05146 (2026).

[DS26b] G. Dai, Y. Sun, "Quantitative Pólya inequalities for annular sectors", arXiv:2610.19461 (2026).

[DZ26] G. Dai, L. Zhao, "Pólya's conjecture for hyperbolic balls and Berezin-Li-Yau type inequalities", arXiv:2611.13910 (2026).

[FLPS23] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Euclidean balls", Invent. Math. 234 (2023), 129-169; arXiv:2203.07696. https://doi.org/10.1007/s00222-023-01198-1

[FLPS26a] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Dirichlet eigenvalues of annuli", J. London Math. Soc. 113 (2026), e70425; arXiv:2505.21737. https://doi.org/10.1112/jlms.70425

[FLPS26b] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for higher-dimensional Neumann balls", arXiv:2607.29305 (2026).

[Li26a] Y. Li, "Pólya's conjecture for Dirichlet eigenvalues of spherical shells and Aharonov-Bohm annuli", arXiv:2610.27707 (2026).

[Li26b] Y. Li, "Pólya's conjecture for Neumann eigenvalues of spherical shells", arXiv:2610.31464 (2026).

[Li26c] Y. Li, "Pólya's Conjecture for the Neumann Eigenvalues on Euclidean Balls", arXiv:2607.25958 (2026).

[Per26a] M. Perreault, "Pólya's Conjecture for the Dirichlet Laplacian on Three-Dimensional Prolate Spheroids", Zenodo, 2026. https://doi.org/10.5281/zenodo.25026359

[Per26b] M. Perreault, "Pólya's Conjecture for the Dirichlet Laplacian on Four-Dimensional Prolate Spheroids", Zenodo, 2026. https://doi.org/10.5281/zenodo.25105974

[Per26c] M. Perreault, "Pólya's Conjecture for Three-Dimensional Oblate Spheroids: Certified Pillars, Compact Closure and a Lean 4 Assembly", Zenodo, 2026. https://doi.org/10.5281/zenodo.25262622

[Per26d] M. Perreault, "Dirichlet Pólya's Conjecture for Continuous Families of Confocal Elliptic Annuli", Zenodo, 2026. https://doi.org/10.5281/zenodo.25392296

[Pol54] G. Pólya, "Mathematics and Plausible Reasoning", Princeton University Press, Princeton, 1954.

[Pol61] G. Pólya, "On the eigenvalues of vibrating membranes", Proc. London Math. Soc. (3) 11 (1961), 419-433. https://doi.org/10.1112/plms/s3-11.1.419

[Tit86] E. C. Titchmarsh, "The Theory of the Riemann Zeta-Function", 2nd ed., Oxford University Press, Oxford, 1986.

[TW26] Q. Tang, Z. Wang, "Strict Dirichlet Pólya Inequality for Simply Connected Planar Domains", arXiv:2610.13139 (2026).

[Vaa85] J. D. Vaaler, "Some extremal functions in Fourier analysis", Bull. Amer. Math. Soc. (N.S.) 12 (1985), 183-216. https://doi.org/10.1090/S0273-0979-1985-15349-2

[Wey11] H. Weyl, "Über die asymptotische Verteilung der Eigenwerte", Nachr. Kgl. Ges. Wiss. Göttingen, Math.-Phys. Kl. (1911), 110-117.

[WP26] P. Wu, Q. Peng, "Pólya's Conjecture for Dirichlet and Neumann Eigenvalues of All Three-Dimensional Spheroids", v1.1.0, GitHub repository, 2026. \
https://github.com/zxcipo753/polya-conjecture-3d-spheroids-dirichlet-neumann
