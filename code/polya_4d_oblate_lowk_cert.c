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
 * All rounding upward (FE_UPWARD global via SSE2 MXCSR / fenv, dn_* by negation); zero libm calls,
 * zero hwsqrt, zero x87, zero FMA. Deterministic: stdout carries no timing.
 * Build: gcc -std=c99 -D_XOPEN_SOURCE=700 -mfpmath=sse -msse2 -fopenmp -frounding-math
 *        -fno-fast-math -ffp-contract=off -mno-fma -fno-builtin -O2 polya_4d_oblate_lowk_cert.c -o p25cert
 * Usage: p25cert eval  <gamma> <k> [slab] [threads] [tol] [tol_fine] [slab_fine] [tau] [tau_z]
 *        p25cert cover <g_a> <g_b> <k_start> <k_end> [slab] [threads] [tol] [tol_fine] [slab_fine] [tau] [tau_z]
 *        Production setting: slab 1, tol 1e-3, tol_fine 1e-7, slab_fine 8, tau 0.2, tau_z 0.01.
 *        (cover widens [g_a, g_b] by one ulp each side so the decimal strip is enclosed)
 */
#pragma STDC FENV_ACCESS ON

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>

/* Direct SSE2 MXCSR directed rounding (zero libm fenv dependency, FTZ=0, DAZ=0) */
#define FE_TONEAREST 0x0000
#define FE_DOWNWARD  0x2000
#define FE_UPWARD    0x4000

static inline int sse_fesetround(int rm) {
    uint32_t m;
    __asm__ __volatile__("stmxcsr %0" : "=m"(m) : : "memory");
    m = (m & ~0xE040u) | ((uint32_t)rm & 0x6000u); /* keep DAZ=0, FTZ=0 */
    __asm__ __volatile__("ldmxcsr %0" : : "m"(m) : "memory");
    return 0;
}

#define fesetround(rm) sse_fesetround(rm)

/* Certified IEEE-754 bounds on pi */
static volatile double PI_LO = 3.141592653589793115997963468544185161590576171875; /* <= pi */
static volatile double PI_UP = 3.141592653589793560087173318606801331043243408203; /* >= pi */

/* SSE2 register barrier + FE_UPWARD directed-rounding helpers */
#if defined(__GNUC__)
#define AI_INLINE static inline __attribute__((always_inline))
#else
#define AI_INLINE static inline
#endif
AI_INLINE double up_add(double a, double b) {
    __asm__ __volatile__("" : "+x"(a), "+x"(b));
    double r = a + b;
    __asm__ __volatile__("" : "+x"(r));
    return r;
}
AI_INLINE double dn_add(double a, double b) {
    double na = -a, nb = -b;
    __asm__ __volatile__("" : "+x"(na), "+x"(nb));
    double r = na + nb;
    __asm__ __volatile__("" : "+x"(r));
    return -r;
}
AI_INLINE double up_sub(double a, double b) {
    __asm__ __volatile__("" : "+x"(a), "+x"(b));
    double r = a - b;
    __asm__ __volatile__("" : "+x"(r));
    return r;
}
AI_INLINE double dn_sub(double a, double b) {
    double na = -a;
    __asm__ __volatile__("" : "+x"(na), "+x"(b));
    double r = na + b;
    __asm__ __volatile__("" : "+x"(r));
    return -r;
}
AI_INLINE double up_mul(double a, double b) {
    __asm__ __volatile__("" : "+x"(a), "+x"(b));
    double r = a * b;
    __asm__ __volatile__("" : "+x"(r));
    return r;
}
AI_INLINE double dn_mul(double a, double b) {
    double na = -a;
    __asm__ __volatile__("" : "+x"(na), "+x"(b));
    double r = na * b;
    __asm__ __volatile__("" : "+x"(r));
    return -r;
}
AI_INLINE double up_div(double a, double b) { /* b > 0 */
    __asm__ __volatile__("" : "+x"(a), "+x"(b));
    double r = a / b;
    __asm__ __volatile__("" : "+x"(r));
    return r;
}
AI_INLINE double dn_div(double a, double b) { /* b > 0 */
    double na = -a;
    __asm__ __volatile__("" : "+x"(na), "+x"(b));
    double r = na / b;
    __asm__ __volatile__("" : "+x"(r));
    return -r;
}

static inline double sw_fabs(double x) { return x < 0.0 ? -x : x; }
static inline int sw_ceil_int(double x) {
    long long k = (long long)x;
    if ((double)k < x) k++;
    return (int)k;
}

AI_INLINE double next_down_pos(double x) {
    if (x <= 0.0) return 0.0;
    union { double d; uint64_t u; } v;
    v.d = x; v.u -= 1ULL; return v.d;
}
AI_INLINE double next_up_pos(double x) {
    if (x < 0.0) return 0.0;
    union { double d; uint64_t u; } v;
    v.d = x; if (v.u == 0ULL) { v.u = 1ULL; return v.d; }
    v.u += 1ULL; return v.d;
}

static double ISQRT_TAB[256]; /* initialized at startup in init_trig_tables() */

static double sw_sqrt_heron(double x) {
    if (!(x > 0.0)) return 0.0;
    union { double d; uint64_t u; } v;
    v.d = x;
    int64_t se = (int64_t)((v.u >> 52) & 0x7FFULL) - 1023;
    int64_t he = (se >= 0) ? (se / 2) : ((se - 1) / 2);
    v.u = ((uint64_t)(he + 1023) << 52) | ((v.u & 0x000FFFFFFFFFFFFFULL) >> 1);
    double y = v.d;
    if (se & 1) y *= 1.4142135623730951;
    for (int i = 0; i < 6; i++) y = 0.5 * (y + x / y);
    return y;
}

AI_INLINE double sw_sqrt_approx(double x) {
    if (!(x > 0.0)) return 0.0;
    union { double d; uint64_t u; } v;
    v.d = x;
    int64_t se = (int64_t)((v.u >> 52) & 0x7FFULL) - 1023;
    if (se < -900 || se > 900) return sw_sqrt_heron(x);
    int64_t he = (se >= 0) ? (se / 2) : ((se - 1) / 2);
    int odd = (int)(se & 1);
    uint64_t mb = v.u & 0x000FFFFFFFFFFFFFULL;
    int idx = (odd << 7) | (int)(mb >> 45);
    v.u = ((uint64_t)(1023 + odd) << 52) | mb;
    double m = v.d;
    double hm = 0.5 * m;
    double y = ISQRT_TAB[idx];
    y = y * (1.5 - hm * y * y);
    y = y * (1.5 - hm * y * y);
    y = y * (1.5 - hm * y * y);
    v.d = m * y;
    v.u += ((uint64_t)he) << 52;
    return v.d;
}

/* Pure software certified sqrt bounds (ZERO sqrtsd, ZERO libm!) */
AI_INLINE double up_sqrt(double a) {
    if (a <= 0.0) return 0.0;
    double y = sw_sqrt_approx(a);
    while (dn_mul(y, y) < a) y = next_up_pos(y);
    double yp = next_down_pos(y);
    while (yp > 0.0 && dn_mul(yp, yp) >= a) { y = yp; yp = next_down_pos(y); }
    return y;
}

AI_INLINE double dn_sqrt(double a) {
    if (a <= 0.0) return 0.0;
    double y = sw_sqrt_approx(a);
    while (up_mul(y, y) > a) y = next_down_pos(y);
    double yn = next_up_pos(y);
    while (up_mul(yn, yn) <= a) { y = yn; yn = next_up_pos(y); }
    return y;
}

AI_INLINE void iv_sqrt_pair(double a_lo, double a_hi, double *r_lo, double *r_hi) {
    if (a_hi <= 0.0) { *r_lo = 0.0; *r_hi = 0.0; return; }
    double y = sw_sqrt_approx(a_hi);
    double hi = y;
    while (dn_mul(hi, hi) < a_hi) hi = next_up_pos(hi);
    double hp = next_down_pos(hi);
    while (hp > 0.0 && dn_mul(hp, hp) >= a_hi) { hi = hp; hp = next_down_pos(hi); }
    *r_hi = hi;
    if (a_lo <= 0.0) { *r_lo = 0.0; return; }
    double lo = y;
    while (up_mul(lo, lo) > a_lo) lo = next_down_pos(lo);
    double ln = next_up_pos(lo);
    while (up_mul(ln, ln) <= a_lo) { lo = ln; ln = next_up_pos(lo); }
    *r_lo = lo;
}

typedef struct { double lo, hi; } iv_t;
static inline iv_t iv_pt(double x) { iv_t r = {x, x}; return r; }
static inline iv_t iv_add(iv_t a, iv_t b) { return (iv_t){ dn_add(a.lo, b.lo), up_add(a.hi, b.hi) }; }
static inline iv_t iv_sub(iv_t a, iv_t b) { return (iv_t){ dn_sub(a.lo, b.hi), up_sub(a.hi, b.lo) }; }
static inline iv_t iv_mul(iv_t a, iv_t b) {
    double l1 = dn_mul(a.lo, b.lo), l2 = dn_mul(a.lo, b.hi);
    double l3 = dn_mul(a.hi, b.lo), l4 = dn_mul(a.hi, b.hi);
    double lo = l1 < l2 ? l1 : l2; if (l3 < lo) lo = l3; if (l4 < lo) lo = l4;
    double h1 = up_mul(a.lo, b.lo), h2 = up_mul(a.lo, b.hi);
    double h3 = up_mul(a.hi, b.lo), h4 = up_mul(a.hi, b.hi);
    double hi = h1 > h2 ? h1 : h2; if (h3 > hi) hi = h3; if (h4 > hi) hi = h4;
    return (iv_t){ lo, hi };
}
static inline iv_t iv_div(iv_t a, iv_t b) {
    double l1 = dn_div(a.lo, b.lo), l2 = dn_div(a.lo, b.hi);
    double l3 = dn_div(a.hi, b.lo), l4 = dn_div(a.hi, b.hi);
    double lo = l1 < l2 ? l1 : l2; if (l3 < lo) lo = l3; if (l4 < lo) lo = l4;
    double h1 = up_div(a.lo, b.lo), h2 = up_div(a.lo, b.hi);
    double h3 = up_div(a.hi, b.lo), h4 = up_div(a.hi, b.hi);
    double hi = h1 > h2 ? h1 : h2; if (h3 > hi) hi = h3; if (h4 > hi) hi = h4;
    return (iv_t){ lo, hi };
}
static inline iv_t iv_sqrt_v(iv_t a) {
    return (iv_t){ a.lo > 0.0 ? dn_sqrt(a.lo) : 0.0, a.hi > 0.0 ? up_sqrt(a.hi) : 0.0 };
}

/* Startup-certified outward tables (computed under FE_UPWARD before any parallel region) */
static double INV_FACT_LO[20], INV_FACT_HI[20];
static double INV_ODD_LO[12], INV_ODD_HI[12];
static double ATAN_TAB_LO[33], ATAN_TAB_HI[33];
static double SIN_TAB_LO[53], SIN_TAB_HI[53];
static double COS_TAB_LO[53], COS_TAB_HI[53];

static iv_t iv_atan_pos_ref(iv_t u) {
    if (u.hi <= 0.0) return iv_pt(0.0);
    if (u.lo < 0.0) u.lo = 0.0;
    iv_t w = u;
    for (int j = 0; j < 3; j++) {
        iv_t d = iv_add(iv_pt(1.0), iv_sqrt_v(iv_add(iv_pt(1.0), iv_mul(w, w))));
        w = iv_div(w, d);
    }
    iv_t w2 = iv_mul(w, w), p = w, s = iv_pt(0.0);
    for (int k = 0; k < 12; k++) {
        iv_t t = iv_div(p, iv_pt((double)(2 * k + 1)));
        s = (k & 1) ? iv_sub(s, t) : iv_add(s, t);
        p = iv_mul(p, w2);
    }
    iv_t rem = iv_div(p, iv_pt(25.0));
    iv_t r = { dn_sub(s.lo, rem.hi), up_add(s.hi, rem.hi) };
    r = iv_mul(iv_pt(8.0), r);
    if (r.lo < 0.0) r.lo = 0.0;
    return r;
}

/* Reference 16th-order outward sin/cos on [xl, xh] subset [0, pi/4 + eps] (pure FE_UPWARD) */
static void sin_cos_oct_ref(double xl, double xh, double *s_lo, double *s_hi, double *c_lo, double *c_hi) {
    if (xh <= 0.0) { *s_lo = 0.0; *s_hi = 0.0; *c_lo = 1.0; *c_hi = 1.0; return; }
    if (xl < 0.0) xl = 0.0;
    double x2l = dn_mul(xl, xl), x2h = up_mul(xh, xh);
    double pl = xl, ph = xh;
    double ql = 1.0, qh = 1.0;
    double sl = xl, sh = xh;
    double cl = 1.0, ch = 1.0;
    for (int k = 1; k <= 7; k++) {
        pl = dn_mul(pl, x2l); ph = up_mul(ph, x2h);
        ql = dn_mul(ql, x2l); qh = up_mul(qh, x2h);
        int ns = 2 * k + 1, nc = 2 * k;
        double stl = dn_mul(pl, INV_FACT_LO[ns]), sth = up_mul(ph, INV_FACT_HI[ns]);
        double ctl = dn_mul(ql, INV_FACT_LO[nc]), cth = up_mul(qh, INV_FACT_HI[nc]);
        if (k & 1) {
            sl = dn_sub(sl, sth); sh = up_sub(sh, stl);
            cl = dn_sub(cl, cth); ch = up_sub(ch, ctl);
        } else {
            sl = dn_add(sl, stl); sh = up_add(sh, sth);
            cl = dn_add(cl, ctl); ch = up_add(ch, cth);
        }
    }
    double ph8 = up_mul(ph, x2h);
    double qh8 = up_mul(qh, x2h);
    sh = up_add(sh, up_mul(ph8, INV_FACT_HI[17]));
    ch = up_add(ch, up_mul(qh8, INV_FACT_HI[16]));
    if (sl < 0.0) sl = 0.0; if (sh > 1.0) sh = 1.0;
    if (cl < 0.0) cl = 0.0; if (ch > 1.0) ch = 1.0;
    *s_lo = sl; *s_hi = sh; *c_lo = cl; *c_hi = ch;
}

static void init_trig_tables(void) {
    fesetround(FE_UPWARD);
    for (int odd = 0; odd <= 1; odd++) {
        for (int b = 0; b < 128; b++) {
            double mid = (1.0 + ((double)b + 0.5) / 128.0) * (odd ? 2.0 : 1.0);
            ISQRT_TAB[(odd << 7) | b] = 1.0 / sw_sqrt_heron(mid);
        }
    }
    double f = 1.0;
    INV_FACT_LO[0] = 1.0; INV_FACT_HI[0] = 1.0;
    for (int n = 1; n < 20; n++) {
        f *= (double)n; /* exact IEEE-754 double for all n <= 22 */
        INV_FACT_LO[n] = dn_div(1.0, f);
        INV_FACT_HI[n] = up_div(1.0, f);
    }
    for (int k = 0; k < 12; k++) {
        double odd = (double)(2 * k + 1);
        INV_ODD_LO[k] = dn_div(1.0, odd);
        INV_ODD_HI[k] = up_div(1.0, odd);
    }
    for (int i = 0; i <= 32; i++) {
        iv_t a = iv_atan_pos_ref(iv_pt((double)i * 0.03125));
        ATAN_TAB_LO[i] = a.lo;
        ATAN_TAB_HI[i] = a.hi;
    }
    for (int i = 0; i <= 52; i++) {
        double c = (double)i * 0.015625;
        sin_cos_oct_ref(c, c, &SIN_TAB_LO[i], &SIN_TAB_HI[i], &COS_TAB_LO[i], &COS_TAB_HI[i]);
    }
}

/* Fast table-assisted outward sin/cos on [xl, xh] subset [0, pi/4 + eps] (pure FE_UPWARD) */
AI_INLINE void sin_cos_oct_iv(double xl, double xh, double *s_lo, double *s_hi, double *c_lo, double *c_hi) {
    if (xh <= 0.0) { *s_lo = 0.0; *s_hi = 0.0; *c_lo = 1.0; *c_hi = 1.0; return; }
    if (xl < 0.0) xl = 0.0;
    int idx = (int)((0.5 * (xl + xh)) * 64.0 + 0.5);
    if (idx < 0) idx = 0;
    if (idx > 52) idx = 52;
    double c = (double)idx * 0.015625;
    double dl = dn_sub(xl, c), dh = up_sub(xh, c);
    double adl = dl < 0.0 ? -dl : dl;
    double adh = dh < 0.0 ? -dh : dh;
    double ad = adl > adh ? adl : adh;
    if (ad > 0.03125) { sin_cos_oct_ref(xl, xh, s_lo, s_hi, c_lo, c_hi); return; }

    /* Outward sin(d) for d in [dl, dh] subset [-1/32, 1/32] using t - t^3/6 + [0, t^5/120] */
    double sd_lo, sd_hi;
    if (dl >= 0.0) {
        double l2h = up_mul(dl, dl);
        sd_lo = dn_sub(dl, up_mul(up_mul(dl, l2h), INV_FACT_HI[3]));
    } else {
        double t = -dl;
        double t2l = dn_mul(t, t), t2h = up_mul(t, t);
        double t3l = dn_mul(t, t2l), t5h = up_mul(up_mul(t, t2h), t2h);
        sd_lo = -up_add(up_sub(t, dn_mul(t3l, INV_FACT_LO[3])), up_mul(t5h, INV_FACT_HI[5]));
    }
    if (dh >= 0.0) {
        double h2l = dn_mul(dh, dh), h2h = up_mul(dh, dh);
        double h3l = dn_mul(dh, h2l), h5h = up_mul(up_mul(dh, h2h), h2h);
        sd_hi = up_add(up_sub(dh, dn_mul(h3l, INV_FACT_LO[3])), up_mul(h5h, INV_FACT_HI[5]));
    } else {
        double t = -dh;
        double t2h = up_mul(t, t);
        sd_hi = -dn_sub(t, up_mul(up_mul(t, t2h), INV_FACT_HI[3]));
    }

    /* Outward cos(d) for d in [dl, dh]: 1 - t^2/2 + t^4/24 - [0, t^6/720] */
    double dmin = (dl > 0.0) ? dl : ((dh < 0.0) ? -dh : 0.0);
    double dmax2_lo = dn_mul(ad, ad), dmax2_hi = up_mul(ad, ad);
    double dmax4_lo = dn_mul(dmax2_lo, dmax2_lo);
    double dmax6_hi = up_mul(up_mul(dmax2_hi, dmax2_hi), dmax2_hi);
    double cd_lo = dn_sub(dn_add(dn_sub(1.0, up_mul(0.5, dmax2_hi)), dn_mul(dmax4_lo, INV_FACT_LO[4])),
                          up_mul(dmax6_hi, INV_FACT_HI[6]));
    double dmin2_lo = dn_mul(dmin, dmin), dmin2_hi = up_mul(dmin, dmin);
    double cd_hi = up_add(up_sub(1.0, dn_mul(0.5, dmin2_lo)),
                          up_mul(up_mul(dmin2_hi, dmin2_hi), INV_FACT_HI[4]));
    if (cd_lo < 0.0) cd_lo = 0.0;
    if (cd_hi > 1.0) cd_hi = 1.0;

    double sc_lo = SIN_TAB_LO[idx], sc_hi = SIN_TAB_HI[idx];
    double cc_lo = COS_TAB_LO[idx], cc_hi = COS_TAB_HI[idx];
    double sl = dn_add(dn_mul(sc_lo, cd_lo), (sd_lo >= 0.0) ? dn_mul(cc_lo, sd_lo) : dn_mul(cc_hi, sd_lo));
    double sh = up_add(up_mul(sc_hi, cd_hi), (sd_hi >= 0.0) ? up_mul(cc_hi, sd_hi) : up_mul(cc_lo, sd_hi));
    double cl = dn_sub(dn_mul(cc_lo, cd_lo), (sd_hi >= 0.0) ? up_mul(sc_hi, sd_hi) : up_mul(sc_lo, sd_hi));
    double ch = up_sub(up_mul(cc_hi, cd_hi), (sd_lo >= 0.0) ? dn_mul(sc_lo, sd_lo) : dn_mul(sc_hi, sd_lo));
    if (sl < 0.0) sl = 0.0; if (sh > 1.0) sh = 1.0;
    if (cl < 0.0) cl = 0.0; if (ch > 1.0) ch = 1.0;
    *s_lo = sl; *s_hi = sh; *c_lo = cl; *c_hi = ch;
}

/* Zero-libm outward sin/cos on interval [xl, xh] subset [0, pi/2] */
AI_INLINE void sin_cos_q1_iv(double xl, double xh, double *s_lo, double *s_hi, double *c_lo, double *c_hi) {
    if (xh <= 0.0) { *s_lo = 0.0; *s_hi = 0.0; *c_lo = 1.0; *c_hi = 1.0; return; }
    if (xl < 0.0) xl = 0.0;
    double qp_lo = dn_mul(0.25, PI_LO);
    if (xh <= qp_lo) {
        sin_cos_oct_iv(xl, xh, s_lo, s_hi, c_lo, c_hi);
        return;
    }
    double hp_lo = dn_mul(0.5, PI_LO), hp_hi = up_mul(0.5, PI_UP);
    if (xl >= qp_lo) {
        double yl = dn_sub(hp_lo, xh); if (yl < 0.0) yl = 0.0;
        double yh = up_sub(hp_hi, xl); if (yh < 0.0) yh = 0.0;
        sin_cos_oct_iv(yl, yh, c_lo, c_hi, s_lo, s_hi);
        return;
    }
    /* Rare straddle across pi/4: evaluate two octant pieces and take hull */
    double sl1, sh1, cl1, ch1, sl2, sh2, cl2, ch2;
    sin_cos_oct_iv(xl, qp_lo, &sl1, &sh1, &cl1, &ch1);
    double yl = dn_sub(hp_lo, xh); if (yl < 0.0) yl = 0.0;
    double yh = up_sub(hp_hi, qp_lo); if (yh < 0.0) yh = 0.0;
    sin_cos_oct_iv(yl, yh, &cl2, &ch2, &sl2, &sh2);
    *s_lo = sl1 < sl2 ? sl1 : sl2;
    *s_hi = sh1 > sh2 ? sh1 : sh2;
    *c_lo = cl1 < cl2 ? cl1 : cl2;
    *c_hi = ch1 > ch2 ? ch1 : ch2;
}

AI_INLINE void sin_cos_iv(double x, double *s_lo, double *s_hi, double *c_lo, double *c_hi) {
    double hp_lo = dn_mul(0.5, PI_LO);
    double hp_hi = up_mul(0.5, PI_UP);
    if (x <= 0.0) { *s_lo = 0.0; *s_hi = 0.0; *c_lo = 1.0; *c_hi = 1.0; return; }
    if (x >= PI_UP) { *s_lo = 0.0; *s_hi = 0.0; *c_lo = -1.0; *c_hi = -1.0; return; }
    if (x <= hp_lo) { sin_cos_q1_iv(x, x, s_lo, s_hi, c_lo, c_hi); return; }
    if (x >= hp_hi) {
        double y_lo = dn_sub(PI_LO, x); if (y_lo < 0.0) y_lo = 0.0;
        double y_hi = up_sub(PI_UP, x); if (y_hi < 0.0) y_hi = 0.0;
        double sl, sh, cl, ch;
        sin_cos_q1_iv(y_lo, y_hi, &sl, &sh, &cl, &ch);
        *s_lo = sl; *s_hi = sh;
        *c_lo = -ch; *c_hi = -cl;
        return;
    }
    double sl1, sh1, cl1, ch1;
    sin_cos_q1_iv(hp_lo, hp_lo, &sl1, &sh1, &cl1, &ch1);
    *s_lo = sl1; *s_hi = 1.0;
    *c_lo = -ch1; *c_hi = ch1;
}

/* Outward atan(t) for 0 <= t_lo <= t_hi <= 1/32 using alternating series (zero divisions!) */
AI_INLINE iv_t iv_atan_small_nonneg(double tl, double th) {
    if (th <= 0.0) return iv_pt(0.0);
    if (tl < 0.0) tl = 0.0;
    /* Lower bound at tl: tl - tl^3/3 + tl^5/5 - tl^7/7 <= atan(tl) <= atan(t) */
    double lo = 0.0;
    if (tl > 0.0) {
        double l2_lo = dn_mul(tl, tl), l2_hi = up_mul(tl, tl);
        double p3_hi = up_mul(tl, l2_hi);
        double p5_lo = dn_mul(dn_mul(tl, l2_lo), l2_lo);
        double p7_hi = up_mul(up_mul(p3_hi, l2_hi), l2_hi);
        lo = dn_sub(tl, up_mul(p3_hi, INV_ODD_HI[1]));
        lo = dn_add(lo, dn_mul(p5_lo, INV_ODD_LO[2]));
        lo = dn_sub(lo, up_mul(p7_hi, INV_ODD_HI[3]));
        if (lo < 0.0) lo = 0.0;
    }
    /* Upper bound at th: atan(t) <= atan(th) <= th - th^3/3 + th^5/5 */
    double h2_lo = dn_mul(th, th), h2_hi = up_mul(th, th);
    double q3_lo = dn_mul(th, h2_lo);
    double q5_hi = up_mul(up_mul(th, h2_hi), h2_hi);
    double hi = up_sub(th, dn_mul(q3_lo, INV_ODD_LO[1]));
    hi = up_add(hi, up_mul(q5_hi, INV_ODD_HI[2]));
    return (iv_t){ lo, hi };
}

/* Outward atan(u) for point u in [0, 1] via startup-certified 33-entry table + small-t series */
AI_INLINE iv_t iv_atan_unit_pt(double u) {
    if (u <= 0.0) return iv_pt(0.0);
    int idx = (int)(u * 32.0 + 0.5);
    if (idx < 0) idx = 0;
    if (idx > 32) idx = 32;
    double c = (double)idx * 0.03125;
    double num_lo = dn_sub(u, c), num_hi = up_sub(u, c);
    double den_lo = dn_add(1.0, dn_mul(c, u));
    double den_hi = up_add(1.0, up_mul(c, u));
    iv_t dt;
    if (num_lo >= 0.0) {
        double tl = dn_div(num_lo, den_hi), th = up_div(num_hi, den_lo);
        dt = iv_atan_small_nonneg(tl, th);
    } else if (num_hi <= 0.0) {
        double sl = dn_div(-num_hi, den_hi), sh = up_div(-num_lo, den_lo);
        iv_t a = iv_atan_small_nonneg(sl, sh);
        dt = (iv_t){ -a.hi, -a.lo };
    } else {
        double sl = 0.0, sh = up_div(-num_lo, den_lo);
        double tl = 0.0, th = up_div(num_hi, den_lo);
        iv_t an = iv_atan_small_nonneg(sl, sh);
        iv_t ap = iv_atan_small_nonneg(tl, th);
        dt = (iv_t){ -an.hi, ap.hi };
    }
    iv_t r = { dn_add(ATAN_TAB_LO[idx], dt.lo), up_add(ATAN_TAB_HI[idx], dt.hi) };
    if (r.lo < 0.0) r.lo = 0.0;
    return r;
}

AI_INLINE iv_t iv_atan_pos_pt(double u) {
    if (u <= 0.0) return iv_pt(0.0);
    if (u <= 1.0) return iv_atan_unit_pt(u);
    double inv_lo = dn_div(1.0, u), inv_hi = up_div(1.0, u);
    if (inv_hi > 1.0) inv_hi = 1.0;
    double a_lo = iv_atan_unit_pt(inv_lo).lo;
    double a_hi = iv_atan_unit_pt(inv_hi).hi;
    double hp_lo = dn_mul(0.5, PI_LO), hp_hi = up_mul(0.5, PI_UP);
    double r_lo = dn_sub(hp_lo, a_hi); if (r_lo < 0.0) r_lo = 0.0;
    double r_hi = up_sub(hp_hi, a_lo);
    return (iv_t){ r_lo, r_hi };
}

AI_INLINE double atan2_iv_up(double y_lo, double y_hi, double x_lo, double x_hi) {
    (void)x_hi;
    if (y_lo < 0.0) y_lo = 0.0;
    double y_use = (x_lo < 0.0) ? y_lo : y_hi;
    double x_use = x_lo;
    if (y_use <= 0.0) return (x_use >= 0.0) ? 0.0 : PI_UP;
    if (x_use == 0.0) return up_mul(0.5, PI_UP);
    if (x_use > 0.0) {
        double r_up = up_div(y_use, x_use);
        double a = iv_atan_pos_pt(r_up).hi;
        return a > PI_UP ? PI_UP : a;
    } else {
        double r_dn = dn_div(y_use, -x_use);
        double a_lo = iv_atan_pos_pt(r_dn).lo;
        double res = up_sub(PI_UP, a_lo);
        return res > PI_UP ? PI_UP : res;
    }
}

/* Cancellation-free outward tanh(x) for x >= 0 using u = 2x/256, d = e^u - 1, d_{m+1} = 2d + d^2 */
static iv_t iv_tanh_nonneg(double x_lo, double x_hi) {
    if (x_hi <= 0.0) return iv_pt(0.0);
    if (x_lo < 0.0) x_lo = 0.0;
    if (x_lo >= 25.0) return (iv_t){ next_down_pos(1.0), 1.0 };
    double u_hi_cap = x_hi >= 25.0 ? 25.0 : x_hi;
    double ul = dn_mul(x_lo, 2.0 / 256.0), uh = up_mul(u_hi_cap, 2.0 / 256.0);
    double pl = ul, ph = uh;
    double sl = ul, sh = uh;
    for (int k = 2; k <= 12; k++) {
        pl = dn_mul(pl, ul); ph = up_mul(ph, uh);
        sl = dn_add(sl, dn_mul(pl, INV_FACT_LO[k]));
        sh = up_add(sh, up_mul(ph, INV_FACT_HI[k]));
    }
    /* Remainder <= u^13 / (13! * (1 - u/14)) <= 1.02 * u^13 / 13! since u < 0.2 */
    double rem_hi = up_mul(up_mul(up_mul(ph, uh), INV_FACT_HI[13]), 1.02);
    double dl = sl, dh = up_add(sh, rem_hi);
    for (int m = 0; m < 8; m++) {
        double d2l = dn_mul(dl, dl), d2h = up_mul(dh, dh);
        dl = dn_add(dn_mul(2.0, dl), d2l);
        dh = up_add(up_mul(2.0, dh), d2h);
    }
    double tl = dn_div(dl, up_add(2.0, dl));
    double th = up_div(dh, dn_add(2.0, dh));
    if (x_hi >= 25.0 && th < 1.0) th = 1.0;
    if (tl < 0.0) tl = 0.0;
    if (th > 1.0) th = 1.0;
    return (iv_t){ tl, th };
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
        double ad = sw_fabs(M->d_lo[j]); if (sw_fabs(M->d_hi[j]) > ad) ad = sw_fabs(M->d_hi[j]);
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
    double alam = sw_fabs(lam) + 1.0;
    double delta = up_add(up_add(up_mul(0x1p-49, up_add(up_add(up_add(M->dmax, schur_hi), alam), up_mul(2.0, M->emax))),
                                 up_mul(2.0, M->ewid)), 1e-150);
    double mu = up_add(lam, delta);
    double delta2 = up_add(up_add(up_mul(0x1p-49, up_add(up_add(up_add(M->dmax, schur_hi), sw_fabs(mu) + 1.0), up_mul(2.0, M->emax))),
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
    iv_t T_iv = iv_tanh_nonneg(x_lo, x_hi);
    double T_lo = T_iv.lo, T_hi = T_iv.hi;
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
    int S = sw_ceil_int(fac * phase) + 16;
    double h = up_div(s0_hi, (double)S);
    PruferPhase ph;
    ph.k_pi = 0;
    ph.rem = p ? 0.0 : up_mul(0.5, PI_UP);
    double sL = 0.0;
    double uL_dn = 1.0, suL_dn = 1.0;
    for (int i = 0; i < S; i++) {
        double sR = (i == S - 1) ? s0_hi : up_mul((double)(i + 1), h);
        if (sR > s0_hi) sR = s0_hi;
        double hh = up_sub(sR, sL);
        double uR_dn = dn_add(1.0, dn_mul(sR, sR));
        double uR_up = up_add(1.0, up_mul(sR, sR));
        double suR_dn, suR_up;
        iv_sqrt_pair(uR_dn, uR_up, &suR_dn, &suR_up);
        double P_lo = dn_mul(uL_dn, suL_dn);
        double B_hi = up_sub(up_add(up_mul(c2_hi, up_mul(sR, sR)), up_div(ll, uL_dn)), Lam_lb);
        if (B_hi < 0.0) {
            /* q <= sqrt(1+sL^2) B_hi < 0 on the slab */
            double m2 = dn_mul(suL_dn, -B_hi);
            if (m2 > 0.0) phase_step_neg_up(&ph, dn_sub(sR, sL), hh, P_lo, m2);
            else phase_step_free_up(&ph, up_div(hh, P_lo));
        } else if (B_hi == 0.0) {
            phase_step_free_up(&ph, up_div(hh, P_lo));
        } else {
            double Q_hi = up_mul(suR_up, B_hi);
            double k_lo, k_hi;
            iv_sqrt_pair(dn_mul(P_lo, Q_hi), up_mul(P_lo, Q_hi), &k_lo, &k_hi);
            double w_hi = up_div(k_hi, P_lo);
            phase_step_const_up(&ph, hh, k_lo, k_hi, w_hi);
        }
        sL = sR; /* next slab starts exactly at this sR: slabs cover [0, s0] */
        uL_dn = uR_dn;
        suL_dn = suR_dn;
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
    int r_need = sw_ceil_int(up_sqrt(target)) + 24;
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
    double step = 1.0 + sw_fabs(lo) * 1e-9;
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
                if (up_sub(hi, lo) <= tol * (1.0 + sw_fabs(hi))) break;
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
    double a2_lo = sw_sqrt_approx(1.0 / g);
    if (a2_lo <= 0.0) a2_lo = 1.0;
    double a2_hi = a2_lo;
    while (up_mul(up_mul(a2_lo, a2_lo), g) > 1.0) a2_lo = next_down_pos(a2_lo);
    double a2_next = next_up_pos(a2_lo);
    while (up_mul(up_mul(a2_next, a2_next), g) <= 1.0) { a2_lo = a2_next; a2_next = next_up_pos(a2_next); }
    while (dn_mul(dn_mul(a2_hi, a2_hi), g) < 1.0) a2_hi = next_up_pos(a2_hi);
    double a2_prev = next_down_pos(a2_hi);
    while (a2_prev > 0.0 && dn_mul(dn_mul(a2_prev, a2_prev), g) >= 1.0) { a2_hi = a2_prev; a2_prev = next_down_pos(a2_prev); }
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
    init_trig_tables();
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
        double weyl = (R * R * R * R) / 64.0;
        printf("{\"mode\":\"eval\",\"gamma\":%.17g,\"k\":%.17g,\"slab_fac\":%.3f,\"N_ub\":%lld,\"weyl\":%.6f,"
               "\"N_ub_over_weyl\":%.8f,\"ang_tol\":%.3g,\"tol_fine\":%.3g,\"slab_fine\":%.3g,\"tau\":%.3g,\"tau_z\":%.3g,\"l_end\":%d,\"pairs\":%lld,\"sturm_rows\":%lld,\"slabs\":%lld}\n",
               g, R, SLAB_FAC, r.N_ub, weyl, (double)r.N_ub / weyl, ANG_TOL, ANG_TOL_FINE, SLAB_FAC_FINE, REM_TAU, REM_TAU_Z, r.l_end, r.pairs, r.rows, r.slabs);
        fprintf(stderr, "eval g=%.6g k=%.6g threads=%d wall_s=%.3f\n", g, R, omp_get_max_threads(), t1 - t0);
        return 0;
    }
    if (strcmp(argv[1], "cover") == 0 && argc >= 6) {
        double ga = next_down_pos(atof(argv[2])), gb = next_up_pos(atof(argv[3]));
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
