/*
 * polya_4d_oblate_lowk_cert.c : Directed-rounding certified low-frequency finite-k upper bound
 * on N(E_g, k) = #{j : lambda_j <= k^2} for the volume-normalized 4D oblate spheroid
 * E_g = {|x'|^2/a^2 + x4^2/c^2 < 1}, x' in R^3, a = g^{-1/4}, c = g^{3/4} (|E_g| = |B^4|), and the same
 * adaptive downward k-march proving Polya N(E_g, k) <= k^4/64 on a strip g in [g_a, g_b].
 * Implementation structure:
 *  (1) spectrum slicing: every Sturm count is kept and reused as a lower bound for later j, the count at
 *      Lam_cap is made once per column, and bisection stops at relative width ANG_TOL;
 *  (2) two-stage pairs: a coarse lower bound (tol ANG_TOL, slab factor SLAB_FAC) gives z zeros and the
 *      Prufer remainder rem in [0, pi); only if rem < REM_TAU + REM_TAU_Z z (the bound may sit one zero
 *      too high) is the pair redone with tol ANG_TOL_FINE and slab factor SLAB_FAC_FINE. Both results are
 *      sound upper bounds; the second is used.
 *
 * Coordinates: |x'| = f sqrt(1+s^2) sqrt(1-eta^2), x4 = f s eta, f = e a, e = sqrt(1-g^2),
 *   boundary s = s0 = g/e, c2 = f^2 k^2 = e^2 a^2 k^2. u = Y_l(S^2) R(s) S(eta), multiplicity 2l+1.
 * Angular: -(1-eta^2)^{-1/2} ((1-eta^2)^{3/2} S')' + l(l+1)/(1-eta^2) S - c2 eta^2 S = Lam S.
 *   S = (1-eta^2)^{l/2} T, T in the orthonormal Gegenbauer basis C_n^{(l+1)}, L = n+l:
 *   unperturbed eigenvalue L(L+2), eta p_n = b_{n+1} p_{n+1} + b_n p_{n-1},
 *   b_n^2 = n(n+2l+1)/(4(n+l+1)(n+l)). Parity p block n = p+2j: d_j = L(L+2) - c2 (b_n^2+b_{n+1}^2),
 *   e_j^2 = c2^2 b_{n+1}^2 b_{n+2}^2, tail compression >= L_N(L_N+2) - c2 (0 <= eta^2 <= 1).
 *   This is the 3D matrix with lambda = m+1/2 replaced by l+1 (3D a0 = b_n^2).
 * Radial: (P R')' + q R = 0 on [0, s0], P = (1+s^2)^{3/2}, q = (1+s^2)^{1/2} (c2 s^2 + l(l+1)/(1+s^2) - Lam),
 *   parity p start theta(0) = pi/2 (p=0) or 0 (p=1), tan(theta) = R/(P R'). Per slab [sL, sR]:
 *   P_lo = (1+sL^2)^{3/2}, B_hi = c2 sR^2 + l(l+1)/(1+sL^2) - Lam_lb, Q_hi = (1+sR^2)^{1/2} B_hi
 *   (B_hi > 0) else the q = 0 flow. theta' = cos^2/P + q sin^2 is increasing in 1/P and q.
 * Counting: N_ub = sum_l (2l+1) sum_{p,j} zeros_ub. j stops at the first zero count (Lam_j increasing);
 *   l stops at the first l with both parities zero at j = 0: the weight does not depend on l, the
 *   potential l(l+1)/(1-eta^2) grows by >= 2(l+1), so Lam_j(l+1) >= Lam_j(l) + 2(l+1) while the radial
 *   term l(l+1)/(1+s^2) grows by <= 2(l+1): the radial bracket decreases pointwise in l.
 * Cell lemma: for g in [g_a, g_b], E_g is inside t E_{g_b} with t = (g_b/g_a)^{1/4} (a decreases,
 *   c increases in g), so N(E_g, k) <= N(E_{g_b}, t k) <= N_ub(g_b, t K1) for k <= K1 and Polya holds on
 *   [K0, K1] when N_ub <= K0^4/64. The march sets K0 = (64 N_ub)^{1/4} (upward), then K1 := K0.
 *
 * All rounding upward (FE_UPWARD global, dn_* by negation); libm sin/cos/atan2/pow only in
 * FE_TONEAREST with explicit padding or exact self-verification. Deterministic: stdout carries no timing.
 * Build: gcc -std=c99 -D_XOPEN_SOURCE=700 -O2 -fopenmp -frounding-math -fno-fast-math -ffp-contract=off
 *        -mno-fma -o p25cert polya_4d_oblate_lowk_cert.c -lm
 * Usage: p25cert eval  <gamma> <k> [slab] [threads] [tol] [tol_fine] [slab_fine] [tau] [tau_z]
 *        p25cert cover <g_a> <g_b> <k_start> <k_end> [slab] [threads] [tol] [tol_fine] [slab_fine] [tau] [tau_z]
 *        Production setting: slab 1, tol 1e-3, tol_fine 1e-7, slab_fine 8, tau 0.2, tau_z 0.01.
 *        (cover widens [g_a, g_b] by one ulp each side so the decimal strip is enclosed)
 */
#pragma STDC FENV_ACCESS ON

#include <fenv.h>
#include <float.h>
#include <math.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Certified IEEE-754 bounds on pi */
static const double PI_LO = 3.141592653589793115997963468544185161590576171875; /* <= pi */
static const double PI_UP = 3.141592653589793560087173318606801331043243408203; /* >= pi */

/* All arithmetic helpers assume FE_UPWARD is active unless switching briefly to FE_TONEAREST for libm/IO */
static inline double up_add(double a, double b) { return a + b; }
static inline double dn_add(double a, double b) { return -((-a) + (-b)); }
static inline double up_sub(double a, double b) { return a - b; }
static inline double dn_sub(double a, double b) { return -(b - a); }
static inline double up_mul(double a, double b) { return a * b; }
static inline double dn_mul(double a, double b) { return -((-a) * b); }
static inline double up_div(double a, double b) { return a / b; }           /* b > 0 */
static inline double dn_div(double a, double b) { return -((-a) / b); }     /* b > 0 */

/* Self-verifying sqrt bounds (zero trust in libm rounding mode) */
static inline double up_sqrt(double a) {
    if (a <= 0.0) return 0.0;
    double s = sqrt(a);
    while (dn_mul(s, s) < a) s = nextafter(s, INFINITY);
    return s;
}

static inline double dn_sqrt(double a) {
    if (a <= 0.0) return 0.0;
    double s = sqrt(a);
    while (s > 0.0 && up_mul(s, s) > a) s = nextafter(s, 0.0);
    return s;
}

static inline void sin_cos_iv(double x, double *s_lo, double *s_hi, double *c_lo, double *c_hi) {
    fesetround(FE_TONEAREST);
    double s = sin(x);
    double c = cos(x);
    fesetround(FE_UPWARD);
    const double pad = 64.0 * DBL_EPSILON;
    *s_lo = dn_sub(s, pad);
    *s_hi = up_add(s, pad);
    if (*s_lo < -1.0) *s_lo = -1.0;
    if (*s_hi > 1.0) *s_hi = 1.0;
    *c_lo = dn_sub(c, pad);
    *c_hi = up_add(c, pad);
    if (*c_lo < -1.0) *c_lo = -1.0;
    if (*c_hi > 1.0) *c_hi = 1.0;
}

static inline double atan2_iv_up(double y_lo, double y_hi, double x_lo, double x_hi) {
    (void)x_hi;
    if (y_lo < 0.0) y_lo = 0.0;
    double y_use = (x_lo < 0.0) ? y_lo : y_hi;
    double x_use = x_lo;
    if (y_use <= 0.0) {
        return (x_use >= 0.0) ? 0.0 : PI_UP;
    }
    fesetround(FE_TONEAREST);
    double a = atan2(y_use, x_use);
    fesetround(FE_UPWARD);
    double res = up_add(a, up_mul(64.0 * DBL_EPSILON, up_add(1.0, PI_UP)));
    if (res > PI_UP) res = PI_UP;
    return res;
}

/* ---------------- angular: oblate tridiagonal with Schur tail ---------------- */
typedef struct {
    int N;
    double tail_lb;
    double *d_lo, *d_hi, *e2_lo, *e2_hi;
    double *e_pt;          /* sqrt(e2_hi), used by the point Sturm sweep */
    double dmax, emax, ewid; /* max |d|, max e, max (e_hi - e_lo): upper bounds */
} AngMat;


static void ang_mat_build(AngMat *M, int l, int p, double c2_lo, double c2_hi, int N) {
    M->N = N;
    double LN = (double)(l + p + 2 * N);
    M->tail_lb = dn_sub(LN * (LN + 2.0), c2_hi);
    M->d_lo = (double *)malloc((size_t)N * sizeof(double));
    M->d_hi = (double *)malloc((size_t)N * sizeof(double));
    M->e2_lo = (double *)malloc((size_t)N * sizeof(double));
    M->e2_hi = (double *)malloc((size_t)N * sizeof(double));
    double c4_lo = dn_mul(c2_lo, c2_lo), c4_hi = up_mul(c2_hi, c2_hi);
    for (int j = 0; j < N; j++) {
        int n = p + 2 * j;
        double L = (double)(n + l);
        double rr = L * (L + 2.0); /* exact */
        double b0_lo = 0.0, b0_hi = 0.0;
        if (n > 0) {
            double num = (double)n * (double)(n + 2 * l + 1);
            double den = 4.0 * (double)(n + l + 1) * (double)(n + l);
            b0_lo = dn_div(num, den); b0_hi = up_div(num, den);
        }
        double num1 = (double)(n + 1) * (double)(n + 2 * l + 2);
        double den1 = 4.0 * (double)(n + l + 2) * (double)(n + l + 1);
        double b1_lo = dn_div(num1, den1), b1_hi = up_div(num1, den1);
        double sb_lo = dn_add(b0_lo, b1_lo), sb_hi = up_add(b0_hi, b1_hi);
        M->d_lo[j] = dn_sub(rr, up_mul(c2_hi, sb_hi));
        M->d_hi[j] = up_sub(rr, dn_mul(c2_lo, sb_lo));
        double num2 = (double)(n + 2) * (double)(n + 2 * l + 3);
        double den2 = 4.0 * (double)(n + l + 3) * (double)(n + l + 2);
        double b2_lo = dn_div(num2, den2), b2_hi = up_div(num2, den2);
        M->e2_lo[j] = dn_mul(c4_lo, dn_mul(b1_lo, b2_lo)); /* coupling j <-> j+1 */
        M->e2_hi[j] = up_mul(c4_hi, up_mul(b1_hi, b2_hi));
    }
    M->e_pt = (double *)malloc((size_t)N * sizeof(double));
    M->dmax = 0.0; M->emax = 0.0; M->ewid = 0.0;
    for (int j = 0; j < N; j++) {
        double eh = up_sqrt(M->e2_hi[j]), el = dn_sqrt(M->e2_lo[j]);
        M->e_pt[j] = eh;
        if (eh > M->emax) M->emax = eh;
        double w = up_sub(eh, el); if (w > M->ewid) M->ewid = w;
        double ad = fabs(M->d_lo[j]); if (fabs(M->d_hi[j]) > ad) ad = fabs(M->d_hi[j]);
        if (ad > M->dmax) M->dmax = ad;
    }
}

static void ang_mat_free(AngMat *M) { free(M->e_pt); free(M->d_lo); free(M->d_hi); free(M->e2_lo); free(M->e2_hi); }

/* Certified upper bound on #eigenvalues < lam of the infinite parity block; -1 if not decidable.
 * Point LDL^T Sturm sweep (Kahan 1966 backward stability). With every operation rounded upward the
 * computed pivots q_j are, up to positive factors (1+a3_j), the exact pivots of a tridiagonal T' with
 * d'_j - mu = (d_j - mu)(1+a1_j) and e'^2_j = e^2_j (1+a2_j)/(1+a3_{j-1}), |a_i| <= 2^-52. So the
 * computed negative count is exactly #eig(T') < mu, and by Weyl ||T' - T_lo|| <= delta with
 *   delta = 2^-49 (dmax + schur + |mu| + 2 emax) + 2 ewid + 1e-150,
 * where T_lo is the truncation with diagonal d_lo, last diagonal lowered by the Schur bound and
 * any off-diagonal in [e_lo, e_hi]. T_lo is below the true operator in the Schur/Loewner sense
 * (as in the interval version), so #eig_true < lam <= #eig(T_lo) < lam <= #eig(T') < lam + delta.
 * We therefore sweep at mu = lam + delta. A zero pivot is replaced by -1e-200 (one more diagonal
 * perturbation of 1e-200, covered by the 1e-150 slack). */
static int ang_sturm_count_ub(const AngMat *M, double lam, long long *rows) {
    double gap = dn_sub(M->tail_lb, lam);
    if (gap <= 0.0) return -1;
    double schur_hi = up_div(M->e2_hi[M->N - 1], gap);
    double alam = fabs(lam) + 1.0;
    double delta = up_add(up_add(up_mul(0x1p-49, up_add(up_add(up_add(M->dmax, schur_hi), alam), up_mul(2.0, M->emax))),
                                 up_mul(2.0, M->ewid)), 1e-150);
    double mu = up_add(lam, delta);
    double delta2 = up_add(up_add(up_mul(0x1p-49, up_add(up_add(up_add(M->dmax, schur_hi), fabs(mu) + 1.0), up_mul(2.0, M->emax))),
                                  up_mul(2.0, M->ewid)), 1e-150);
    if (delta2 > delta) mu = up_add(lam, delta2);
    *rows += M->N;
    int neg = 0;
    double q = M->d_lo[0] - mu;
    if (M->N == 1) q = q - schur_hi;
    if (q == 0.0) q = -1e-200;
    if (q < 0.0) neg++;
    for (int j = 1; j < M->N; j++) {
        double d = M->d_lo[j];
        if (j == M->N - 1) d = d - schur_hi;
        double e = M->e_pt[j - 1];
        q = (d - mu) - (e * e) / q;
        if (q == 0.0) q = -1e-200;
        if (q < 0.0) neg++;
    }
    return neg;
}
/* Sturm lemma (used by column_count): ang_sturm_count_ub(x) = c >= 0 bounds from above the number of
 * eigenvalues of the parity block below x, so c(x) <= j gives Lam_j >= x for the 0-indexed Lam_j. */

/* ---------------- radial: piecewise-constant Prufer comparison ---------------- */
typedef struct { int k_pi; double rem; } PruferPhase; /* angle <= k_pi*pi + rem, rem in [0, pi) */

static inline void phase_normalize(PruferPhase *ph) {
    while (ph->rem >= PI_LO) { ph->rem = up_sub(ph->rem, PI_LO); ph->k_pi++; }
    if (ph->rem < 0.0) ph->rem = 0.0;
}

/* Exact flow of (p y')' + q y = 0, p = P_lo, q = Q_hi > 0, kappa = sqrt(pq) in [k_lo,k_hi], omega <= w_hi
 * (verbatim logic of the prolate P4 phase_step_const_up). */
static inline void phase_step_const_up(PruferPhase *ph, double h_hi, double k_lo, double k_hi, double w_hi) {
    phase_normalize(ph);
    double s_lo, s_hi, c_lo, c_hi;
    sin_cos_iv(ph->rem, &s_lo, &s_hi, &c_lo, &c_hi);
    if (s_lo < 0.0) s_lo = 0.0;
    double phi = atan2_iv_up(dn_mul(k_lo, s_lo), up_mul(k_hi, s_hi), c_lo, c_hi);
    double phi_tot = up_add(phi, up_mul(w_hi, h_hi));
    while (phi_tot >= PI_LO) { phi_tot = up_sub(phi_tot, PI_LO); ph->k_pi++; }
    sin_cos_iv(phi_tot, &s_lo, &s_hi, &c_lo, &c_hi);
    if (s_lo < 0.0) s_lo = 0.0;
    double x_lo = (c_lo >= 0.0) ? dn_mul(k_lo, c_lo) : -up_mul(k_hi, -c_lo);
    double x_hi = (c_hi >= 0.0) ? up_mul(k_hi, c_hi) : -dn_mul(k_lo, -c_hi);
    ph->rem = atan2_iv_up(s_lo, s_hi, x_lo, x_hi);
    phase_normalize(ph);
}

/* Exact flow of (P_lo y')' = 0 (dominates Q <= 0): (sin, cos) -> (sin + t cos, cos), t = h/P_lo <= t_hi.
 * theta' = cos^2/P_lo >= 0 never passes pi/2 from below nor 3pi/2 from (pi/2, pi). */
static inline void phase_step_free_up(PruferPhase *ph, double t_hi) {
    phase_normalize(ph);
    double s_lo, s_hi, c_lo, c_hi;
    sin_cos_iv(ph->rem, &s_lo, &s_hi, &c_lo, &c_hi);
    if (s_lo < 0.0) s_lo = 0.0;
    if (c_lo >= 0.0) {
        double y_hi = up_add(s_hi, up_mul(c_hi, t_hi));
        ph->rem = atan2_iv_up(dn_add(s_lo, dn_mul(c_lo, t_hi)), y_hi, c_lo, c_hi);
    } else {
        double y_lo = dn_sub(s_lo, up_mul(-c_lo, t_hi));
        if (y_lo > 0.0) {
            ph->rem = atan2_iv_up(y_lo, y_lo, c_lo, c_hi);
        } else {
            /* may cross pi: theta_new - pi = atan(-y/|c|) <= atan((|c_lo| t - s_lo)/max(0,-c_hi)) < pi/2 */
            ph->k_pi++;
            double half = up_mul(0.5, PI_UP);
            double ny_hi = up_sub(up_mul(-c_lo, t_hi), s_lo);
            double nx_lo = (c_hi < 0.0) ? -c_hi : 0.0;
            if (nx_lo <= 0.0) ph->rem = half;
            else ph->rem = atan2_iv_up(ny_hi, ny_hi, nx_lo, nx_lo);
            if (ph->rem > half) ph->rem = half;
        }
    }
    phase_normalize(ph);
}

static inline void imul_iv(double a_lo, double a_hi, double b_lo, double b_hi, double *lo, double *hi) {
    double p1 = dn_mul(a_lo, b_lo), p2 = dn_mul(a_lo, b_hi), p3 = dn_mul(a_hi, b_lo), p4 = dn_mul(a_hi, b_hi);
    double q1 = up_mul(a_lo, b_lo), q2 = up_mul(a_lo, b_hi), q3 = up_mul(a_hi, b_lo), q4 = up_mul(a_hi, b_hi);
    double m = p1; if (p2 < m) m = p2; if (p3 < m) m = p3; if (p4 < m) m = p4;
    double M = q1; if (q2 > M) M = q2; if (q3 > M) M = q3; if (q4 > M) M = q4;
    *lo = m; *hi = M;
}

/* Exact flow of (P_lo y')' - m2 y = 0 (P_lo, m2 > 0 exact doubles), which dominates q <= -m2 < 0, 1/P <= 1/P_lo:
 * theta' <= cos^2/P_lo - m2 sin^2. With K = sqrt(P_lo m2), om = sqrt(m2/P_lo), T = tanh(om h), the flow divided
 * by cosh is (sin, cos) -> (sin + cos T/K, cos + sin K T). Image of [0, pi) lies in (0, pi + atan(1/K)). */
static inline void phase_step_neg_up(PruferPhase *ph, double h_lo, double h_hi, double P_lo, double m2) {
    phase_normalize(ph);
    double K_lo = dn_sqrt(dn_mul(P_lo, m2)), K_hi = up_sqrt(up_mul(P_lo, m2));
    double om_lo = dn_sqrt(dn_div(m2, P_lo)), om_hi = up_sqrt(up_div(m2, P_lo));
    double x_lo = dn_mul(om_lo, h_lo), x_hi = up_mul(om_hi, h_hi);
    double T_lo = tanh(x_lo), T_hi = tanh(x_hi);
    T_lo = dn_sub(dn_mul(T_lo, 1.0 - 16.0 * DBL_EPSILON), 1e-300);
    T_hi = up_add(up_mul(T_hi, 1.0 + 16.0 * DBL_EPSILON), 1e-300);
    if (T_lo < 0.0) T_lo = 0.0;
    if (T_hi > 1.0) T_hi = 1.0;
    if (T_lo > T_hi) T_lo = T_hi;
    double iK_lo = dn_div(1.0, K_hi), iK_hi = up_div(1.0, K_lo);
    double s_lo, s_hi, c_lo, c_hi;
    sin_cos_iv(ph->rem, &s_lo, &s_hi, &c_lo, &c_hi);
    if (s_lo < 0.0) s_lo = 0.0;
    double a_lo, a_hi, b_lo, b_hi, t_lo, t_hi;
    imul_iv(T_lo, T_hi, iK_lo, iK_hi, &a_lo, &a_hi);   /* T/K */
    imul_iv(T_lo, T_hi, K_lo, K_hi, &b_lo, &b_hi);     /* K T */
    imul_iv(c_lo, c_hi, a_lo, a_hi, &t_lo, &t_hi);
    double u_lo = dn_add(s_lo, t_lo), u_hi = up_add(s_hi, t_hi);
    imul_iv(s_lo, s_hi, b_lo, b_hi, &t_lo, &t_hi);
    double v_lo = dn_add(c_lo, t_lo), v_hi = up_add(c_hi, t_hi);
    double fix_up = atan2_iv_up(1.0, 1.0, K_lo, K_lo); /* >= atan(1/K) */
    if (u_lo > 0.0) {
        ph->rem = atan2_iv_up(u_lo, u_hi, v_lo, v_hi);
    } else if (v_hi < 0.0) {
        /* near pi: angle - pi = atan2(-u, -v) with -v > 0 (an overcount if it did not cross) */
        ph->k_pi++;
        ph->rem = atan2_iv_up(-u_hi, -u_lo, -v_hi, -v_lo);
        if (ph->rem > fix_up) ph->rem = fix_up;
    } else if (v_lo > 0.0) {
        /* near 0 from above (image never reaches 2pi or below 0) */
        ph->rem = atan2_iv_up(0.0, (u_hi > 0.0) ? u_hi : 0.0, v_lo, v_hi);
    } else {
        ph->k_pi++;
        ph->rem = fix_up;
    }
    phase_normalize(ph);
}

static double SLAB_FAC = 4.0;

/* Upper bound on #zeros in (0, s0] of the parity-p radial solution with Lam >= Lam_lb. */
static int radial_zeros_ub(int l, int p, double Lam_lb, double c2_hi, double s0_hi, double fac, double *rem_out,
                           long long *slabs) {
    *rem_out = 0.0;
    double ll = (double)l * (double)(l + 1);
    double qmax = up_sub(up_add(up_mul(c2_hi, up_mul(s0_hi, s0_hi)), ll), Lam_lb);
    if (qmax <= 0.0) return 0; /* bracket < 0 on [0, s0]: theta stays below pi from either start */
    /* slab count heuristic only (soundness does not depend on it): q/P = B/(1+s^2) <= min(qmax, max(c2, ll - Lam)) */
    double A = up_sub(ll, Lam_lb);
    double w2 = (A > c2_hi) ? A : c2_hi;
    if (qmax < w2) w2 = qmax;
    double phase = up_mul(up_sqrt(w2), s0_hi);
    int S = (int)ceil(fac * phase) + 16;
    double h = up_div(s0_hi, (double)S);
    PruferPhase ph;
    ph.k_pi = 0;
    ph.rem = p ? 0.0 : up_mul(0.5, PI_UP);
    double sL = 0.0;
    for (int i = 0; i < S; i++) {
        double sR = (i == S - 1) ? s0_hi : up_mul((double)(i + 1), h);
        if (sR > s0_hi) sR = s0_hi;
        double hh = up_sub(sR, sL);
        double uL = dn_add(1.0, dn_mul(sL, sL));
        double P_lo = dn_mul(uL, dn_sqrt(uL));
        double B_hi = up_sub(up_add(up_mul(c2_hi, up_mul(sR, sR)), up_div(ll, uL)), Lam_lb);
        if (B_hi < 0.0) {
            /* q <= sqrt(1+sL^2) B_hi < 0 on the slab */
            double m2 = dn_mul(dn_sqrt(uL), -B_hi);
            if (m2 > 0.0) phase_step_neg_up(&ph, dn_sub(sR, sL), hh, P_lo, m2);
            else phase_step_free_up(&ph, up_div(hh, P_lo));
        } else if (B_hi == 0.0) {
            phase_step_free_up(&ph, up_div(hh, P_lo));
        } else {
            double Q_hi = up_mul(up_sqrt(up_add(1.0, up_mul(sR, sR))), B_hi);
            double k_lo = dn_sqrt(dn_mul(P_lo, Q_hi)), k_hi = up_sqrt(up_mul(P_lo, Q_hi));
            double w_hi = up_sqrt(up_div(Q_hi, P_lo));
            phase_step_const_up(&ph, hh, k_lo, k_hi, w_hi);
        }
        sL = sR; /* next slab starts exactly at this sR: slabs cover [0, s0] */
    }
    *slabs += S;
    *rem_out = ph.rem;
    return ph.k_pi; /* floor(theta(s0)/pi) <= k_pi */
}

/* One (l, p) column: sum over j of radial zero upper bounds.
 * Adaptive spectrum slicing. Every Sturm count c(x) = ang_sturm_count_ub(x) is kept on a stack of
 * points above the current lower bound; a point with 0 <= c(x) <= j is a valid lower bound for
 * Lam_j (Sturm lemma above), so counts made while bracketing Lam_j are reused for Lam_{j+1},...
 * The count at Lam_cap does not depend on j and is made once. Bisection stops at relative width
 * ANG_TOL (a tightness knob only: soundness needs nothing but c(lb) <= j, checked for every lb). */
#define PSTK 2048
static double ANG_TOL = 1e-9, ANG_TOL_FINE = 1e-9, SLAB_FAC_FINE = 8.0, REM_TAU = 0.0, REM_TAU_Z = 0.0;
static long long column_count(int l, int p, double c2_lo, double c2_hi, double s0_hi,
                              long long *rows, long long *slabs, long long *pairs, int *j0_zero) {
    double ll = (double)l * (double)(l + 1);
    double Lam_cap = up_add(up_add(up_mul(c2_hi, up_mul(s0_hi, s0_hi)), ll), 1.0);
    double target = up_add(up_add(Lam_cap, c2_hi), 400.0);
    int r_need = (int)ceil(sqrt(target)) + 24;
    int N = (r_need - (l + p)) / 2 + 12;
    if (N < 16) N = 16;
    AngMat M;
    ang_mat_build(&M, l, p, c2_lo, c2_hi, N);
    if (M.tail_lb <= up_add(Lam_cap, 10.0)) { fprintf(stderr, "FATAL tail l=%d p=%d\n", l, p); exit(2); }
    double sx[PSTK]; int sc[PSTK]; int ns = 0;     /* stack, top = smallest x, all x > lo */
    long long tot = 0;
    int ccap = ang_sturm_count_ub(&M, Lam_cap, rows);
    double lo = dn_sub(dn_sub((double)l * (double)(l + 2), c2_hi), 1.0);
    int clo = ang_sturm_count_ub(&M, lo, rows);
    double step = 1.0 + fabs(lo) * 1e-9;
    while (clo != 0) { lo = dn_sub(lo, step); step = up_mul(step, 2.0); clo = ang_sturm_count_ub(&M, lo, rows); }
    *j0_zero = 0;
    for (int j = 0;; j++) {
        if (ccap >= 0 && ccap <= j) { if (j == 0) *j0_zero = 1; break; } /* Lam_j >= Lam_cap */
        if (j > M.N) { fprintf(stderr, "FATAL jloop l=%d p=%d j=%d\n", l, p, j); exit(3); }
        while (ns > 0 && sc[ns - 1] >= 0 && sc[ns - 1] <= j) { lo = sx[ns - 1]; ns--; }
        double hi = (ns > 0) ? sx[ns - 1] : Lam_cap;
        double tol = ANG_TOL, fac = SLAB_FAC, rem = 0.0;
        int z = 0;
        for (int stage = 0; stage < 2; stage++) {
            for (int it = 0; it < 64; it++) {
                if (up_sub(hi, lo) <= tol * (1.0 + fabs(hi))) break;
                double mid = 0.5 * up_add(lo, hi);
                if (mid <= lo || mid >= hi) break;
                int cnt = ang_sturm_count_ub(&M, mid, rows);
                if (cnt >= 0 && cnt <= j) lo = mid;
                else { hi = mid; if (ns < PSTK) { sx[ns] = mid; sc[ns] = cnt; ns++; } }
            }
            z = radial_zeros_ub(l, p, lo, c2_hi, s0_hi, fac, &rem, slabs); /* c(lo) <= j checked */
            if (stage == 1 || z == 0 || REM_TAU <= 0.0 || rem >= REM_TAU + REM_TAU_Z * (double)z) break;
            tol = ANG_TOL_FINE; fac = SLAB_FAC_FINE;  /* near a floor boundary: refine (tightness only) */
        }
        (*pairs)++;
        if (z == 0) { if (j == 0) *j0_zero = 1; break; }
        tot += z;
    }
    ang_mat_free(&M);
    return tot;
}

typedef struct { long long N_ub, rows, slabs, pairs; int l_end; double c2_hi, s0_hi; } EvalRes;

/* Certified N_ub >= #{Dirichlet eigenvalues of E_g <= R^2}, g a double in (0, 1). */
#define MB 32
static EvalRes eval_nub(double g, double R) {
    EvalRes res;
    fesetround(FE_UPWARD);
    double lam_hi = up_mul(R, R), lam_lo = dn_mul(R, R);
    /* a^2 = g^{-1/2}: certified via a2^2 g vs 1 */
    fesetround(FE_TONEAREST);
    double a2n = 1.0 / sqrt(g);
    fesetround(FE_UPWARD);
    double a2_lo = a2n, a2_hi = a2n;
    while (a2_lo > 0.0 && up_mul(up_mul(a2_lo, a2_lo), g) > 1.0) a2_lo = nextafter(a2_lo, 0.0);
    while (dn_mul(dn_mul(a2_hi, a2_hi), g) < 1.0) a2_hi = nextafter(a2_hi, INFINITY);
    double g2_hi = up_mul(g, g), g2_lo = dn_mul(g, g);
    double e2_hi = up_sub(1.0, g2_lo), e2_lo = dn_sub(1.0, g2_hi);
    double c2_hi = up_mul(up_mul(e2_hi, a2_hi), lam_hi);
    double c2_lo = dn_mul(dn_mul(e2_lo, a2_lo), lam_lo);
    double s0_hi = up_div(g, dn_sqrt(e2_lo));
    long long N_ub = 0, rows = 0, slabs = 0, pairs = 0;
    int l_end = -1;
    for (int l0 = 0; l_end < 0; l0 += MB) {
        long long cnt[2 * MB];
        int kz[2 * MB];
        #pragma omp parallel for schedule(dynamic, 1) reduction(+:rows, slabs, pairs)
        for (int i = 0; i < 2 * MB; i++) {
            fesetround(FE_UPWARD);
            long long r = 0, s = 0, pr = 0;
            int z = 0;
            cnt[i] = column_count(l0 + i / 2, i % 2, c2_lo, c2_hi, s0_hi, &r, &s, &pr, &z);
            kz[i] = z;
            rows += r; slabs += s; pairs += pr;
        }
        fesetround(FE_UPWARD);
        for (int j = 0; j < MB; j++) {
            int l = l0 + j;
            long long mult = 2LL * l + 1;
            N_ub += mult * (cnt[2 * j] + cnt[2 * j + 1]); /* columns past l_end only add (>= 0) */
            if (kz[2 * j] && kz[2 * j + 1] && l_end < 0) l_end = l;
        }
    }
    res.N_ub = N_ub; res.rows = rows; res.slabs = slabs; res.pairs = pairs; res.l_end = l_end;
    res.c2_hi = c2_hi; res.s0_hi = s0_hi;
    return res;
}

/* K0 >= (64 N)^{1/4}, upward (64 N exact for N < 2^47). */
static double k0_of(long long N) {
    fesetround(FE_UPWARD);
    if (N >= (1LL << 47)) { fprintf(stderr, "FATAL N too large\n"); exit(4); }
    return up_sqrt(up_sqrt(64.0 * (double)N));
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: p25cert eval g k [slab thr tol tol_fine slab_fine tau tau_z] | cover g_a g_b k_start k_end [same]\n"); return 1; }
    if (fesetround(FE_UPWARD) != 0) { fprintf(stderr, "FATAL fesetround\n"); return 1; }
    if (strcmp(argv[1], "eval") == 0 && argc >= 4) {
        double g = atof(argv[2]), R = atof(argv[3]);
        if (argc > 4) SLAB_FAC = atof(argv[4]);
        if (argc > 5) omp_set_num_threads(atoi(argv[5]));
        if (argc > 6) ANG_TOL = atof(argv[6]);
        if (argc > 7) ANG_TOL_FINE = atof(argv[7]);
        if (argc > 8) SLAB_FAC_FINE = atof(argv[8]);
        if (argc > 9) REM_TAU = atof(argv[9]);
        if (argc > 10) REM_TAU_Z = atof(argv[10]);
        if (!(g > 0.0 && g < 1.0 && R > 0.0)) { fprintf(stderr, "FATAL args\n"); return 1; }
        double t0 = omp_get_wtime();
        EvalRes r = eval_nub(g, R);
        double t1 = omp_get_wtime();
        fesetround(FE_TONEAREST);
        double weyl = pow(R, 4.0) / 64.0;
        printf("{\"mode\":\"eval\",\"gamma\":%.17g,\"k\":%.17g,\"slab_fac\":%.3f,\"N_ub\":%lld,\"weyl\":%.6f,"
               "\"N_ub_over_weyl\":%.8f,\"ang_tol\":%.3g,\"tol_fine\":%.3g,\"slab_fine\":%.3g,\"tau\":%.3g,\"tau_z\":%.3g,\"l_end\":%d,\"pairs\":%lld,\"sturm_rows\":%lld,\"slabs\":%lld}\n",
               g, R, SLAB_FAC, r.N_ub, weyl, (double)r.N_ub / weyl, ANG_TOL, ANG_TOL_FINE, SLAB_FAC_FINE, REM_TAU, REM_TAU_Z, r.l_end, r.pairs, r.rows, r.slabs);
        fprintf(stderr, "eval g=%.6g k=%.6g threads=%d wall_s=%.3f\n", g, R, omp_get_max_threads(), t1 - t0);
        return 0;
    }
    if (strcmp(argv[1], "cover") == 0 && argc >= 6) {
        double ga = nextafter(atof(argv[2]), 0.0), gb = nextafter(atof(argv[3]), 2.0);
        double k_start = atof(argv[4]), k_end = atof(argv[5]);
        if (argc > 6) SLAB_FAC = atof(argv[6]);
        if (argc > 7) omp_set_num_threads(atoi(argv[7]));
        if (argc > 8) ANG_TOL = atof(argv[8]);
        if (argc > 9) ANG_TOL_FINE = atof(argv[9]);
        if (argc > 10) SLAB_FAC_FINE = atof(argv[10]);
        if (argc > 11) REM_TAU = atof(argv[11]);
        if (argc > 12) REM_TAU_Z = atof(argv[12]);
        if (!(ga > 0.0 && gb < 1.0 && ga < gb && k_start > 0.0 && k_end > k_start)) { fprintf(stderr, "FATAL args\n"); return 1; }
        fesetround(FE_UPWARD);
        double t_hi = up_sqrt(up_sqrt(up_div(gb, ga)));
        double K1 = k_end;
        int step = 0, ok = 0;
        long long tot_slabs = 0;
        double T0 = omp_get_wtime();
        for (;;) {
            fesetround(FE_UPWARD);
            double R = up_mul(K1, t_hi);
            double t0 = omp_get_wtime();
            EvalRes r = eval_nub(gb, R);
            double t1 = omp_get_wtime();
            double K0 = k0_of(r.N_ub);
            tot_slabs += r.slabs;
            fesetround(FE_TONEAREST);
            printf("{\"step\":%d,\"K1\":%.17g,\"R\":%.17g,\"N_ub\":%lld,\"K0\":%.17g,\"l_end\":%d,\"slabs\":%lld}\n",
                   step, K1, R, r.N_ub, K0, r.l_end, r.slabs);
            fflush(stdout);
            fprintf(stderr, "step %d K1=%.6f K0=%.6f wall_s=%.3f\n", step, K1, K0, t1 - t0);
            step++;
            if (!(K0 < K1)) { ok = 0; break; }       /* no progress: rectangle fails */
            if (K0 <= k_start) { ok = 1; break; }    /* [k_start, k_end] covered */
            K1 = K0;                                  /* next rectangle ends where this one starts */
        }
        double T1 = omp_get_wtime();
        printf("{\"mode\":\"cover\",\"g_a\":%.17g,\"g_b\":%.17g,\"t_hi\":%.17g,\"k_start\":%.17g,\"k_end\":%.17g,"
               "\"slab_fac\":%.3f,\"ang_tol\":%.3g,\"tol_fine\":%.3g,\"slab_fine\":%.3f,\"tau\":%.3g,\"tau_z\":%.3g,"
               "\"steps\":%d,\"closed\":%s,\"k_reached\":%.17g,\"slabs\":%lld}\n",
               ga, gb, t_hi, k_start, k_end, SLAB_FAC, ANG_TOL, ANG_TOL_FINE, SLAB_FAC_FINE, REM_TAU, REM_TAU_Z, step, ok ? "true" : "false", K1, tot_slabs);
        fprintf(stderr, "cover total wall_s=%.3f threads=%d\n", T1 - T0, omp_get_max_threads());
        return ok ? 0 : 5;
    }
    fprintf(stderr, "bad mode\n");
    return 1;
}
