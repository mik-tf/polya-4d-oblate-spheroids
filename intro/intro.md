---
title: "Can a flattened four-dimensional drum outrun its volume? An introduction to Pólya's conjecture on 4D oblate spheroids"
description: "A plain-language companion introduction to Pólya's Conjecture for Four-Dimensional Oblate Spheroids."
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
header_title: "Can a flattened 4D drum outrun its volume?"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** This companion introduction explains the ideas behind the computer-assisted, hybrid proof of *Pólya's Conjecture for Four-Dimensional Oblate Spheroids*: what happens when a four-dimensional ball is squashed along one axis into a flat pancake, why direct numerical grids hit a wall in four dimensions, how a lifted-Prüfer phase identity and Carlson elliptic integrals close the interior in under twenty minutes on an ordinary processor, and how a standalone Lean 4 assembly checks the algebraic lemmas and seam cover while the directed-rounding C99 certificates and transferred three-dimensional constants are verified externally.

**Keywords.** Pólya's conjecture; Dirichlet eigenvalues; four-dimensional oblate spheroids; Weyl volume law; lifted Prüfer phase; Carlson elliptic integrals; certified computation; Lean 4.

*Version 1.0.1, 2026-12-19. DOI: [doi:10.5281/zenodo.25419222](https://doi.org/10.5281/zenodo.25419222). This text is licensed under CC BY 4.0.*

# The question {#sec.question}

Every bounded cavity or drumhead, held fixed at its boundary, vibrates at a discrete sequence of squared frequencies
$$0 < \lambda_1 \le \lambda_2 \le \lambda_3 \le \cdots,$$
the Dirichlet eigenvalues of the Laplacian $-\Delta u = \lambda u$. Write $N_D(\lambda)$ for the number of eigenvalues at most $\lambda$. Weyl proved in 1911 [Wey11] that at high frequencies this count depends primarily on the $d$-dimensional volume $|\Omega|$:
$$N_D(\lambda) \approx W_d(\lambda) = \frac{\omega_d \, |\Omega|}{(2\pi)^d} \, \lambda^{d/2},$$
where $\omega_d$ is the volume of the unit ball in $\mathbb{R}^d$. In 1954, Pólya conjectured [Pol54] that this volume law is not merely an asymptotic average, but a strict ceiling at every frequency:
$$N_D(\lambda) \le W_d(\lambda) \qquad \text{for every } \lambda > 0.$$
Pólya proved his inequality for domains that tile the plane [Pol61]. Filonov, Levitin, Polterovich and Sher proved it for Euclidean balls in every dimension [FLPS23], and Tang and Wang proved a strict form for all bounded simply connected planar domains [TW26]. Companion papers in this series settle three-dimensional prolate spheroids [Per26a], four-dimensional prolate spheroids [Per26b], and three-dimensional oblate spheroids [Per26c]. Here we complete the four-dimensional oblate family.

# Flattening a four-dimensional ball {#sec.shapes}

Take the unit ball in four dimensions (volume $\omega_4 = \pi^2/2$) and squash it along one coordinate axis $x_4$ while expanding the three equatorial directions equally so the four-dimensional volume stays unchanged. Each resulting oblate spheroid $E_\gamma$ is specified by a single aspect ratio $\gamma = c/a \in (0, 1]$, with equatorial radius $a = \gamma^{-1/4}$ and polar half-thickness $c = \gamma^{3/4}$. Because the volume matches the unit four-ball, Weyl's ceiling simplifies to a clean rational power of $k = \sqrt{\lambda}$:
$$W_4(k) = \frac{k^4}{64}.$$

\begin{figure}[H]
\centering
\includegraphics[width=0.92\linewidth]{figures/fig1_shapes.pdf}
\caption{Meridian cross-sections of four equal-volume four-dimensional oblate spheroids, from the four-ball ($\gamma = 1$) to a thin pancake ($\gamma = 0.12$).}
\end{figure}

Figure 1 shows four meridian slices side by side, each enclosing the exact same four-dimensional volume. At $\gamma = 1$ the slice is a circle. As $\gamma$ shrinks toward $0$, the polar height $c = \gamma^{3/4}$ collapses much faster than the equatorial radius $a = \gamma^{-1/4}$ grows, turning the domain into a wide, wafer-thin four-dimensional pancake.

# Breaking the four-dimensional barrier {#sec.barrier}

In three dimensions, direct interval-arithmetic grid searches on a GPU can bridge the gap between low-frequency floors and high-frequency asymptotic tails [Per26c]. In four dimensions, however, the number of eigenvalues below frequency $k$ grows like $k^4/64$, so a high asymptotic threshold leaves billions of modes underneath it and makes direct grid searches impractical.

The research paper overcomes this barrier in three steps. First, separating variables in four-dimensional oblate spheroidal coordinates reduces every three-dimensional rotational harmonic sector $\ell \ge 0$ to the exact same radial and angular differential equations as in three dimensions, simply shifted to half-integer angular momentum $\mu = \ell + 1/2$. Second, an exact Fourier-Helmholtz lift on the three-sphere $S^3$ links the radial zero count directly to the angular action integral across both the oscillatory and double-well regimes, inspired by the three-dimensional lifted-Prüfer architecture of Wu and Peng [WP26]. Combining this identity with Vaaler trigonometric majorants and zero-subtraction curvature formulas drops the interior high-frequency tail threshold all the way down to $k \le 720$ across 28 contiguous bands. Third, pointwise algebraic monotonicity lets a single precomputed table of Carlson symmetric elliptic integrals certify an entire strip of shapes at $O(1)$ cost per radial row, closing all 891 interior strips in under 20 minutes on a four-core CPU without any GPU compute or external math-library calls in the interior bridge and tail certifiers.

\begin{figure}[H]
\centering
\includegraphics[width=0.95\linewidth]{figures/fig2_pillars.pdf}
\caption{The complete zero-gap cover of all four-dimensional oblate spheroids in the $(\gamma, k)$ plane, with translucent fills and a near-ball zoom on the right. Every point lies in at least one certified pillar.}
\end{figure}

Figure 2 displays the finished map across every shape $\gamma$ from the thin pancake on the left to the four-ball on the right. Along the top, the blue tail closes all high frequencies above the step curve (peaking at $k = 720$ across the 28 interior bands). On the left, the gray pancake floor meets the blue thin tail directly below $\gamma = 1/180$, while 40 teal strips close $[0.0055, 0.10]$. Across the wide middle, 12 gray initial interior strips and 891 green Carlson lifted-Prüfer bridge strips step upward to the tail with a global safety cushion above $+0.01501 \, k^3$. In the near-ball zoom on the right, the orange ball-transfer steps directly overlap the blue four-band near-ball tail all the way to the unit ball.

# Trusting every step {#sec.trust}

All nine numerical programs are written in strict C99 with directed IEEE-754 rounding and zero fused multiply-add instructions, with zero external math-library calls in the 28-band interior tail and 891-strip bridge certifiers; the thin-pancake and near-ball boundary asymptotic tails are hybrid certificates combining directed-rounding C99 evaluation of all four-dimensional terms with transferred three-dimensional oblate interval constants from [Per26c]. Every program is compiled both unoptimized (`-O0`) and optimized (`-O2`), and all six compiled pairs match byte for byte. At 36 exact-eigenvalue test points spanning six shapes and six frequencies, the certified upper bound lies above 4,637,656 counted exact eigenvalues with zero violations. Finally, an independent Python script checks every boundary seam and every SHA-256 file digest, and a standalone 1,370-line Lean 4 formalization checks the algebraic monotonicity, shift, and derivative-ratio lemmas, the 34-breakpoint seam cover, and the case-split assembly theorem with zero `sorry` and no custom axioms. Lean does not formalize separation of variables, special-function integrals, C99 execution, or the three-dimensional constants carried over from [Per26c]; those parts are proved analytically in the paper and verified externally by the C99 binaries and the seam script.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Nikolay Filonov, Michael Levitin, Iosif Polterovich and David Sher for their ball theorem [FLPS23], and to P. Wu and Q. Peng [WP26] for the lifted Prüfer phase architecture that inspired the four-dimensional reduction.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

The full proof, with every theorem, constant, C99 certificate, and Lean 4 assembly, is in the accompanying research paper, *Pólya's Conjecture for Four-Dimensional Oblate Spheroids: Lifted Prüfer Bounds, Carlson Elliptic Certification and a Lean 4 Assembly*.

# References {#sec.refs .unnumbered}

[FLPS23] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Euclidean balls", Invent. Math. 234 (2023), 129-169. <https://doi.org/10.1007/s00222-023-01198-1>

[Per26a] M. Perreault, "Pólya's Conjecture for the Dirichlet Laplacian on Three-Dimensional Prolate Spheroids", Zenodo, 2026. <https://doi.org/10.5281/zenodo.25026359>

[Per26b] M. Perreault, "Pólya's Conjecture for the Dirichlet Laplacian on Four-Dimensional Prolate Spheroids", Zenodo, 2026. <https://doi.org/10.5281/zenodo.25105974>

[Per26c] M. Perreault, "Pólya's Conjecture for Three-Dimensional Oblate Spheroids: Certified Pillars, Compact Closure and a Lean 4 Assembly", Zenodo, 2026. <https://doi.org/10.5281/zenodo.25262622>

[Pol54] G. Pólya, "Mathematics and Plausible Reasoning", Princeton University Press, Princeton, 1954.

[Pol61] G. Pólya, "On the eigenvalues of vibrating membranes", Proc. London Math. Soc. (3) 11 (1961), 419-433. <https://doi.org/10.1112/plms/s3-11.1.419>

[TW26] Q. Tang, Z. Wang, "Strict Dirichlet Pólya Inequality for Simply Connected Planar Domains", arXiv:2610.13139 (2026).

[Wey11] H. Weyl, "Über die asymptotische Verteilung der Eigenwerte", Nachr. Kgl. Ges. Wiss. Göttingen, Math.-Phys. Kl. (1911), 110-117.

[WP26] P. Wu, Q. Peng, "Pólya's Conjecture for Dirichlet and Neumann Eigenvalues of All Three-Dimensional Spheroids", v1.1.0, GitHub repository, 2026. \
<https://github.com/zxcipo753/polya-conjecture-3d-spheroids-dirichlet-neumann>
