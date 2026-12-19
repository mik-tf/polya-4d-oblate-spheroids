# Pólya's Conjecture for Four-Dimensional Oblate Spheroids

An unconditional computer-assisted proof that every four-dimensional oblate spheroid satisfies Pólya's inequality for Dirichlet Laplacian eigenvalues at every spectral parameter. The proof combines an exact four-dimensional half-integer meridian reduction, an $S^3$ lifted Prüfer phase identity, a 28-band unconditional all-$k$ lifted-Prüfer tail ($R_{\mathrm{tail}} \le 720$), an 891-strip zero-`libm` Carlson elliptic-integral bridge (260,332 adaptive backward $k$-march steps, global normalized slack floor $+0.01501$), thin-pancake and four-band near-ball boundary pillars, and a standalone zero-Mathlib Lean 4 assembly.

Version 1.0.1, 2026-12-19. DOI: [doi:10.5281/zenodo.25419222](https://doi.org/10.5281/zenodo.25419222).

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25419222.svg)](https://doi.org/10.5281/zenodo.25419222)

## Main Result

For $\gamma \in (0, 1]$, let $E_\gamma = \{(x_1^2 + x_2^2 + x_3^2)/a^2 + x_4^2/c^2 < 1\}$ with $a = \gamma^{-1/4}$ and $c = \gamma^{3/4}$ be the four-dimensional oblate spheroid of axis ratio $\gamma = c/a$ normalized to the volume of the unit four-ball.

**Main theorem.** For every $\gamma \in (0, 1]$ and every $k = \sqrt{\lambda} > 0$,

$$N_D(E_\gamma, k^2) \le \frac{k^4}{64}.$$

- **Unconditional all-$k$ lifted-Prüfer tail (Theorem A):** 28 contiguous pure-C99 zero-`libm` bands covering $[0.0055, 0.9700]$ with peak threshold $R_{\mathrm{tail}} \le 720$, joined to thin-pancake closure on $(0, 1/180]$ and four-dimensional ball-transfer overlap across all four near-ball bands on $[0.9700, 1]$ (where the boundary asymptotic tails combine directed-rounding C99 evaluation of all four-dimensional terms with transferred three-dimensional oblate `mpmath.iv` constants from [Per26c]).
- **Carlson lifted-Prüfer bridge:** 891 contiguous strips (123 Band I, 265 Band II, 493 Band III on $[0.1000, 0.9450]$, and 10 near-ball strips on $[0.9450, 0.9700]$), 260,332 adaptive backward $k$-march steps, global minimum normalized slack $+0.01501$, zero `libm`, zero FMA instructions, and byte-identical `-O0` and `-O2` outputs (19.2 minutes at `-O0`, 5.0 minutes at `-O2` on a four-core CPU).
- **Exact-spectrum cross-check:** 36/36 exact-eigenvalue test points (4,637,656 total counted eigenvalues) verified with zero violations (`results/probe36_O0.txt`).
- **Lean 4:** standalone zero-Mathlib Lean 4 (`v4.36.0`) development (`Polya4DOblate`, 1,370 lines, 30 exported theorems audited in `lean/axioms_check.txt`, 16 axiom-free, zero `sorry`, zero `native_decide`, standard axioms only) formally proving the algebraic lifted-Prüfer monotonicity, shift, Airy, and derivative-ratio lemmas, the 34-breakpoint exact rational seam cover, the 28-band interior and 4-band near-ball tables, the 18-file SHA-256 manifest, and the global case-split assembly theorem.

## Repository Contents

- `paper.md`, `polya-4d-oblate-spheroids.pdf`: the research manuscript.
- `intro/intro.md`, `intro/can-a-4d-flattened-drum-outrun-its-volume.pdf`: a plain-language companion introduction.
- `figures/`, `intro/figures/`: publication figures generated from `results/`.
- `code/`: all nine directed-rounding C99 programs (eight certifiers and one exact-spectrum probe), the build and FMA-audit script `build_certs.sh`, the independent seam and SHA-256 verifier `verify_all_seams.py`, and the figure generator `make_figures.py`.
- `results/`: all 18 certified result files (12 distinct byte contents, including six byte-identical `-O0`/`-O2` pairs, ball transfer, thin pancake slicing/tail/cover, four-band near-ball tail, and the 36-point cross-check), `SHA256SUMS.txt`, and `seam_coverage.json`.
- `lean/`: the standalone Lean 4 (`v4.36.0`) project `Polya4DOblate` and `axioms_check.txt`.

## Verification

Requires Python 3, a C99 compiler, and Lean 4 `v4.36.0` (via `elan`).

```bash
bash code/build_certs.sh build_work
python3 code/verify_all_seams.py
cd lean && lake build
```

## Cite as

M. Perreault, "Pólya's Conjecture for Four-Dimensional Oblate Spheroids: Lifted Prüfer Bounds, Carlson Elliptic Certification and a Lean 4 Assembly", Version 1.0, 2026-12-19. https://github.com/mik-tf/polya-4d-oblate-spheroids (DOI: [10.5281/zenodo.25419222](https://doi.org/10.5281/zenodo.25419222)).

## License

- Research manuscripts and figures: CC BY 4.0 (`LICENSE-paper.md`).
- Code and Lean 4 sources: MIT (`LICENSE`).
