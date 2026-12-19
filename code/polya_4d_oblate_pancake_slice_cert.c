/*
 * polya_4d_oblate_pancake_slice_cert.c
 *
 * Directed-rounding C99 certifier for Neumann cylinder slicing on thin 4D oblate spheroids
 * (4D analogue of the 3D oblate pancake slicing bound of [Per26c]):
 *   E_g = { |x'|^2/a^2 + t^2/c^2 < 1 } in R^4,  x' in R^3,
 *   a = g^(-1/4), c = g^(3/4), |E_g| = pi^2/2, Weyl W(lambda) = lambda^2/64.
 * Thin variable x = g^(3/2) lambda, so g^3 W(lambda) = x^2/64.
 *
 * Bound certified:
 * cut E_g by Neumann spheres |x'| = a u_i, 0 = u_0 < ... < u_K = 1; piece i
 * zero-extends into the cylinder shell_i x (-h_i, h_i), h_i = c sqrt(1-u_i^2),
 * Dirichlet on top, bottom and on r = a, Neumann on interior cuts. With
 * e_i = number of Neumann cut sides (1 for i = 0 and i = K-1, 2 otherwise),
 * du = u_{i+1}-u_i, u2 = u_{i+1}, y = x - pi^2 p^2 / (4 (1-u_i^2)) >= 0:
 *   g^3 N_D(lambda) <= sum_i sum_{p>=1, y>=0}
 *       (2/(3 pi)) du u2^2 y^(3/2) + g [ (du u2/4) y + e u2^2 y ]
 *     + g^2 [ du/pi + e u2 ] sqrt(y) + g^3 e.
 * Every coefficient is nonnegative, so the right side is nondecreasing in g
 * and in x: a cell [x1, x2] certified at g = g0 with RHS(x2, g0) <= x1^2/64
 * certifies N_D(lambda) <= W(lambda) for every g in (0, g0] and every
 * lambda with g^(3/2) lambda in [x1, x2].
 *
 * Bands: band j certifies all g <= g0_j on x in [x_start_j, x_end_j];
 * band j+1 has smaller g0 and starts where band j ended, so band j+1 also
 * inherits [x_start_0, x_start_{j+1}] from the earlier bands.
 *
 * Arithmetic: whole run in FE_UPWARD; lower bounds via negation. Nodes
 * u_i = t (2 - t), t = i/K, are whatever doubles result (any increasing
 * double partition is admissible); all derived quantities are bounded with
 * directed rounding. No libm transcendental is used (only IEEE sqrt).
 * Build: -std=c99 -frounding-math -fno-fast-math -ffp-contract=off -mno-fma.
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <fenv.h>
#pragma STDC FENV_ACCESS ON

static double up_add(double a, double b) { volatile double r = a + b; return r; }
static double up_sub(double a, double b) { volatile double r = a - b; return r; }
static double dn_sub(double a, double b) { volatile double r = -((-a) + b); return r; }
static double up_mul(double a, double b) { volatile double r = a * b; return r; }
static double dn_mul(double a, double b) { volatile double r = -((-a) * b); return r; }
static double up_div(double a, double b) { volatile double r = a / b; return r; }
static double dn_div(double a, double b) { volatile double r = -((-a) / b); return r; }
static double up_sqrt(double a) { volatile double r = sqrt(a); return r; }

/* pi enclosure: PI_LO < pi < PI_HI (consecutive doubles) */
static const double PI_LO = 0x1.921fb54442d18p+1;
static const double PI_HI = 0x1.921fb54442d19p+1;

#define KMAX 1024
static double U[KMAX + 1];

static void make_nodes(int K) {
    if (K < 2 || K > KMAX) { fprintf(stderr, "bad K\n"); exit(2); }
    for (int i = 0; i <= K; i++) {
        double t = up_div((double)i, (double)K);
        U[i] = up_mul(t, up_sub(2.0, t));
    }
    U[0] = 0.0; U[K] = 1.0;
    for (int i = 0; i < K; i++)
        if (!(U[i + 1] > U[i]) || !(U[i] >= 0.0) || !(U[i + 1] <= 1.0)) { fprintf(stderr, "nodes not increasing\n"); exit(2); }
}

/* rigorous upper bound of g^3 * N_D(lambda) at thin variable x (upper), g = g0 */
static double rhs_hi(double x, double g, int K, long *nterms) {
    double g2 = up_mul(g, g), g3 = up_mul(g2, g);
    double c32 = up_div(2.0, dn_mul(3.0, PI_LO));     /* >= 2/(3 pi) */
    double pi2_lo4 = dn_div(dn_mul(PI_LO, PI_LO), 4.0); /* <= pi^2/4 */
    double tot = 0.0;
    for (int i = 0; i < K; i++) {
        double u1 = U[i], u2 = U[i + 1];
        double du = up_sub(u2, u1);
        double u22 = up_mul(u2, u2);
        double s2 = up_sub(1.0, dn_mul(u1, u1));         /* >= 1 - u1^2 */
        double e = (i == 0 || i == K - 1) ? 1.0 : 2.0;
        double a3 = up_mul(c32, up_mul(du, u22));
        double a1 = up_add(up_div(up_mul(du, u2), 4.0), up_mul(e, u22));
        double a05 = up_add(up_div(du, PI_LO), up_mul(e, u2));
        double a0 = up_mul(g3, e);
        for (int p = 1;; p++) {
            double pp = (double)p * (double)p;               /* exact */
            double sub = dn_div(dn_mul(pi2_lo4, pp), s2);   /* <= pi^2 p^2/(4 s^2) */
            double y = up_sub(x, sub);                      /* >= true y */
            if (y < 0.0) break;
            double sy = up_sqrt(y);
            double t = up_mul(a3, up_mul(y, sy));
            t = up_add(t, up_mul(g, up_mul(a1, y)));
            t = up_add(t, up_mul(g2, up_mul(a05, sy)));
            t = up_add(t, a0);
            tot = up_add(tot, t);
            (*nterms)++;
            if (p > 100000000) { fprintf(stderr, "p runaway\n"); exit(2); }
        }
    }
    return tot;
}

/* Usage: ./pancake_slice g0 K hinv xs xe
 * g0 is parsed by strtod AFTER fesetround(FE_UPWARD), so the double used is >= the decimal g0;
 * the RHS is nondecreasing in g, so the band then holds for every g <= decimal g0.
 * Scans geometric cells from xs and stops at the first failing cell or at xe. Prints the
 * certified reach: every lambda with g^(3/2) lambda in [xs, reach] satisfies N_D <= W. */
int main(int argc, char **argv) {
    if (argc != 6) { fprintf(stderr, "usage: %s g0 K hinv xs xe\n", argv[0]); return 2; }
    if (fesetround(FE_UPWARD) != 0) { fprintf(stderr, "fesetround failed\n"); return 2; }
    if (!(PI_LO < PI_HI) || !(dn_mul(PI_LO, PI_LO) < 9.8696044010893587) || !(up_mul(PI_HI, PI_HI) > 9.8696044010893580)) { fprintf(stderr, "pi enclosure check failed\n"); return 2; }
    double g0 = strtod(argv[1], NULL);
    int K = atoi(argv[2]), hinv = atoi(argv[3]);
    double xs = strtod(argv[4], NULL), xe = strtod(argv[5], NULL);
    /* xs: the parsed double is >= decimal xs, so the start may only be later; harmless since P2a
       covers x <= 11.487975828 and xs is chosen <= 11.4 */
    if (!(g0 > 0.0) || hinv < 1 || !(xs > 0.0) || !(xe > xs)) { fprintf(stderr, "bad args\n"); return 2; }
    make_nodes(K);
    double x1 = xs, maxr = 0.0, xr = 0.0, reached = xs;
    long cells = 0, nterms = 0;
    int ok = 1;
    while (x1 < xe) {
        double x2 = up_mul(x1, up_add(1.0, up_div(1.0, (double)hinv)));
        if (x2 > xe) x2 = xe;
        double r = rhs_hi(x2, g0, K, &nterms);
        double w = dn_div(dn_mul(x1, x1), 64.0);
        double ratio = up_div(r, w);
        if (!(r <= w)) { ok = 0; break; }
        if (ratio > maxr) { maxr = ratio; xr = x1; }
        cells++;
        reached = x2;
        x1 = x2;
    }
    printf("pancake_slice: g0=%s (double %a) K=%d h=1/%d x in [%.6f, %.6f]: %s cells=%ld terms=%ld max RHS/W=%.9f at x1=%.6f min margin=%.9f certified up to x=%.9f\n",
           argv[1], g0, K, hinv, xs, xe, ok ? "FULL" : "STOPPED", cells, nterms, maxr, xr, dn_sub(1.0, maxr), reached);
    return ok ? 0 : 1;
}
