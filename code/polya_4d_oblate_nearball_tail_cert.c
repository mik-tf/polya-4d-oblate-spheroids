/*
 * polya_4d_oblate_nearball_tail_cert.c
 *
 * Directed-rounding C99 interval certifier for the near-ball asymptotic tail
 * on [0.97, 1.0] across four contiguous sub-bands:
 *   [0.97, 0.98]  at R0 = 156     (overlaps ball transfer k_cov(0.97)  = 156.73)
 *   [0.98, 0.99]  at R0 = 226     (overlaps ball transfer k_cov(0.98)  = 226.57)
 *   [0.99, 0.995] at R0 = 473     (overlaps ball transfer k_cov(0.99)  = 473.12)
 *   [0.995, 1.0]  at R0 = 925.41  (overlaps ball transfer k_cov(0.995) = 925.41)
 *
 * Hybrid trust base: every 4D term and the 4D turning-point contribution v_tv4
 * are certified in outward-rounded C99 (fenv directed rounding, 0 FMA); the
 * transferred 3D oblate constants (v_sep, v_bot, v_lin, err_1) are imported
 * from the mpmath.iv interval certificates of [Per26c] and widened outward by
 * 1 ulp before transfer via the per-cell factor T_cell.
 *
 * Build:
 *   gcc -std=c99 -D_XOPEN_SOURCE=700 -frounding-math -fno-fast-math \
 *       -ffp-contract=off -mno-fma -O0|-O2 polya_4d_oblate_nearball_tail_cert.c -lm
 */
#include <fenv.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#pragma STDC FENV_ACCESS ON

static double up_add_i(volatile double a, volatile double b) { fesetround(FE_UPWARD); volatile double r = a + b; return r; }
static double dn_add_i(volatile double a, volatile double b) { fesetround(FE_DOWNWARD); volatile double r = a + b; return r; }
static double up_sub_i(volatile double a, volatile double b) { fesetround(FE_UPWARD); volatile double r = a - b; return r; }
static double dn_sub_i(volatile double a, volatile double b) { fesetround(FE_DOWNWARD); volatile double r = a - b; return r; }
static double up_mul_i(volatile double a, volatile double b) { fesetround(FE_UPWARD); volatile double r = a * b; return r; }
static double dn_mul_i(volatile double a, volatile double b) { fesetround(FE_DOWNWARD); volatile double r = a * b; return r; }
static double up_div_i(volatile double a, volatile double b) { fesetround(FE_UPWARD); volatile double r = a / b; return r; }
static double dn_div_i(volatile double a, volatile double b) { fesetround(FE_DOWNWARD); volatile double r = a / b; return r; }
static double up_sqrt_i(volatile double a) { fesetround(FE_UPWARD); volatile double r = sqrt(a); return r; }
static double dn_sqrt_i(volatile double a) { fesetround(FE_DOWNWARD); volatile double r = sqrt(a); return r; }
/* Every directed operation goes through a volatile function pointer, so the compiler can neither
   inline it nor merge an upward and a downward product of the same operands (GCC -O2 does that
   to inlined helpers even with -frounding-math). */
static double (*volatile up_add)(double, double) = up_add_i;
static double (*volatile dn_add)(double, double) = dn_add_i;
static double (*volatile up_sub)(double, double) = up_sub_i;
static double (*volatile dn_sub)(double, double) = dn_sub_i;
static double (*volatile up_mul)(double, double) = up_mul_i;
static double (*volatile dn_mul)(double, double) = dn_mul_i;
static double (*volatile up_div)(double, double) = up_div_i;
static double (*volatile dn_div)(double, double) = dn_div_i;
static double (*volatile up_sqrt)(double) = up_sqrt_i;
static double (*volatile dn_sqrt)(double) = dn_sqrt_i;
static double dmax(double a, double b) { return a > b ? a : b; }
static double nneg(double a) { return a > 0.0 ? a : 0.0; }       /* max(0, a), never -0 */
static double dmin(double a, double b) { return a < b ? a : b; }

static const double PI_LO = 3.141592653589793115997963468544;
static const double PI_HI = 3.141592653589793560087173318607;

/* libm under round to nearest. sin, cos: absolute pad 1e-15 (values in [0, 1]).
   asin on [0, 1]: RELATIVE pad 1e-15 (>= 4.5 ulp; glibc asin error <= 1 ulp), so that the
   small gamma cancellation in G keeps its relative accuracy. */
static const double PAD = 1e-15;
static const double RPAD = 1e-15;
static double sin_dn_i(volatile double x) { fesetround(FE_TONEAREST); volatile double r = sin(x); return dmax(0.0, dn_sub(r, PAD)); }
static double cos_dn_i(volatile double x) { fesetround(FE_TONEAREST); volatile double r = cos(x); return dmax(0.0, dn_sub(r, PAD)); }
static double asin_up_i(volatile double x) { fesetround(FE_TONEAREST); volatile double r = asin(x); return up_add(r, up_mul(r, RPAD)); }
static double asin_dn_i(volatile double x) { fesetround(FE_TONEAREST); volatile double r = asin(x); return dmax(0.0, dn_sub(r, up_mul(r, RPAD))); }
static double (*volatile sin_dn)(double) = sin_dn_i;
static double (*volatile cos_dn)(double) = cos_dn_i;
static double (*volatile asin_up)(double) = asin_up_i;
static double (*volatile asin_dn)(double) = asin_dn_i;

static int n_fail = 0, n_check = 0;
static void check(int ok, const char *what) {
    n_check++;
    if (!ok) { n_fail++; fesetround(FE_TONEAREST); printf("  \"FAIL\": \"%s\",\n", what); }
}

/* ---------------- intervals (lo, hi), outward rounded ---------------- */
typedef struct { double lo, hi; } iv;
static iv mk(double lo, double hi) { iv r; r.lo = lo; r.hi = hi; return r; }
static iv ip(double x) { return mk(x, x); }
static iv iadd(iv x, iv y) { return mk(dn_add(x.lo, y.lo), up_add(x.hi, y.hi)); }
static iv isub(iv x, iv y) { return mk(dn_sub(x.lo, y.hi), up_sub(x.hi, y.lo)); }
static iv imul(iv x, iv y) {
    double l = dmin(dmin(dn_mul(x.lo, y.lo), dn_mul(x.lo, y.hi)), dmin(dn_mul(x.hi, y.lo), dn_mul(x.hi, y.hi)));
    double h = dmax(dmax(up_mul(x.lo, y.lo), up_mul(x.lo, y.hi)), dmax(up_mul(x.hi, y.lo), up_mul(x.hi, y.hi)));
    return mk(l, h);
}
static iv iscal(double k, iv x) { return imul(ip(k), x); }               /* k exact */
static iv isqrt(iv x) { return mk(dn_sqrt(dmax(0.0, x.lo)), up_sqrt(dmax(0.0, x.hi))); }
static iv iasin(iv x) { return mk(asin_dn(x.lo), asin_up(x.hi)); }       /* 0 <= x <= 1 */

/* e^2 = 1 - g^2, e, e^3 on a g interval inside [0, 1] */
static iv ie2(iv g) { return mk(dmax(0.0, dn_sub(1.0, up_mul(g.hi, g.hi))), up_sub(1.0, dn_mul(g.lo, g.lo))); }
static iv ie3(iv g) { iv e2 = ie2(g); return imul(e2, isqrt(e2)); }
/* G = g^3 - 3 e^2 g + 3 e^3 asin g */
static iv iG(iv g) {
    iv g3 = imul(imul(g, g), g);
    return iadd(isub(g3, iscal(3.0, imul(ie2(g), g))), iscal(3.0, imul(ie3(g), iasin(g))));
}
/* D = 2 e^3 - (1 - g)^2 (2 + g) */
static iv iD(iv g) {
    iv om = isub(ip(1.0), g);
    return isub(iscal(2.0, ie3(g)), imul(imul(om, om), iadd(ip(2.0), g)));
}
/* a^3 = g^{-3/4}, decreasing */
static double a3_up(double g0) { return up_div(1.0, dn_mul(dn_sqrt(g0), dn_sqrt(dn_sqrt(g0)))); }
static double a3_dn(double g1) { return dn_div(1.0, up_mul(up_sqrt(g1), up_sqrt(up_sqrt(g1)))); }

/* ---------------- |dE| lower bound (directed rounding) ---------------- */
#define NT 4096
static double a_dn(double g1) { return dn_sqrt(dn_sqrt(dn_div(1.0, g1))); }
static double c_dn(double g0) { return dn_sqrt(dn_sqrt(dn_mul(dn_mul(g0, g0), g0))); }
static double dE_lo(double g0, double g1) {
    int i;
    double a = a_dn(g1), c = c_dn(g0), a2 = dn_mul(a, a), c2 = dn_mul(c, c);
    double ht = dn_div(dn_div(PI_LO, 2.0), (double)NT), sum = 0.0, t0 = 0.0;
    double num, iso, proj;
    for (i = 0; i < NT; i++) {
        double t1 = dn_mul((double)(i + 1), ht);
        double w = dn_sub(t1, t0);
        double s0 = sin_dn(t0), c1 = cos_dn(t1);
        double q = dn_add(dn_mul(a2, dn_mul(c1, c1)), dn_mul(c2, dn_mul(s0, s0)));
        double v = dn_mul(dn_mul(a2, dn_mul(s0, s0)), dn_sqrt(q));
        if (w > 0.0) sum = dn_add(sum, dn_mul(w, v));
        t0 = t1;
    }
    num = dn_mul(dn_mul(8.0, PI_LO), sum);
    iso = dn_mul(2.0, dn_mul(PI_LO, PI_LO));
    proj = dn_div(dn_mul(dn_mul(8.0, PI_LO), dn_mul(a2, a)), 3.0);
    return dmax(num, dmax(iso, proj));
}

/* ---------------- cell bounds ---------------- */
typedef struct { iv T, G, L, W, P; double A4; } cellb;   /* T4 Gtc4 Ltc4 Dw4 Drop4, A4_lo */

static cellb cell(double g0, double g1, int want_area) {
    cellb b;
    double K_up = up_div(2.0, dn_mul(9.0, PI_LO)), K_dn = dn_div(2.0, up_mul(9.0, PI_HI));
    double H_up = up_div(1.0, dn_mul(9.0, PI_LO)), H_dn = dn_div(1.0, up_mul(9.0, PI_HI));
    double A_up = a3_up(g0), A_dn = a3_dn(g1);
    iv E0 = ie3(ip(g0)), E1 = ie3(ip(g1));
    iv G0 = iG(ip(g0)), G1 = iG(ip(g1));
    double om_up = dmax(0.0, up_sub(1.0, E1.lo)), om_dn = dmax(0.0, dn_sub(1.0, E0.hi));
    double Dhi, Dlo;
    iv D0 = iD(ip(g0)), D1 = iD(ip(g1));
    /* T4 */
    b.T = mk(dn_mul(dn_mul(K_dn, A_dn), om_dn), up_mul(up_mul(K_up, A_up), om_up));
    /* Gtc4 */
    b.G = mk(dn_mul(dn_mul(K_dn, A_dn), dmax(0.0, G0.lo)), up_mul(up_mul(K_up, A_up), dmax(0.0, G1.hi)));
    /* Ltc4 = K a^3 ((1 - e^3) - G) */
    b.L = mk(dn_mul(dn_mul(K_dn, A_dn), dmax(0.0, dn_sub(om_dn, G1.hi))),
             up_mul(up_mul(K_up, A_up), dmax(0.0, up_sub(om_up, G0.lo))));
    /* Drop4 = (K/2) a^3 D */
    if (up_mul(5.0, up_mul(g1, g1)) <= 1.0) Dhi = D1.hi;              /* cell in [0, 1/sqrt5] */
    else if (dn_mul(5.0, dn_mul(g0, g0)) >= 1.0) Dhi = D0.hi;         /* cell in [1/sqrt5, 1] */
    else Dhi = iD(mk(g0, g1)).hi;                                     /* natural extension */
    Dlo = dmin(D0.lo, D1.lo);
    b.P = mk(dn_mul(dn_mul(H_dn, A_dn), nneg(Dlo)), up_mul(up_mul(H_up, A_up), nneg(Dhi)));
    /* Dw4 = Ltc4 + Drop4 */
    b.W = iadd(b.L, b.P);
    b.A4 = want_area ? dn_div(dE_lo(g0, g1), up_mul(6.0, up_mul(PI_HI, PI_HI))) : 0.0;
    return b;
}


/* ======================= Near-ball R_tail assembly ======================= */
/* Every decimal UPPER bound constant goes one ulp up (round to nearest may land below the
   decimal); every decimal LOWER bound constant goes one ulp down. */
#define UB(x) nextafter((x), HUGE_VAL)
#define LB(x) nextafter((x), -HUGE_VAL)

static double KB;
#define MMAX 100

/* ---- radial Zone 3 Riccati keys (osc.json radial_zone3_riccati, every one decreasing in M, A, C) ---- */
typedef struct { int M; double A, C, v; } rkey;
static rkey RK[18];
static int NRK = 0;
static void addk(int M, double A, double C, double v) { RK[NRK].M = M; RK[NRK].A = A; RK[NRK].C = C; RK[NRK].v = UB(v); NRK++; }
static void init_keys(void) {
    addk(1, 1.5, 0, 0.11508872050035243);
    addk(12, 1.5, 0, 0.11295870415369862); addk(16, 1.5, 0, 0.11295870415369862); addk(20, 1.5, 0, 0.11295870415369862);
    addk(1, 2, 0, 0.099285906629090412);
    addk(12, 2, 0, 0.096488360919163865); addk(16, 2, 0, 0.096488360919163865); addk(20, 2, 0, 0.096488360919163865);
    addk(16, 4, 0, 0.05400415849260954); addk(20, 4, 0, 0.05400415849260954);
    addk(20, 8, 0, 0.02274203549744061);
    addk(12, 16, 0, 0.016573408596877965); addk(16, 16, 0, 0.014510020905760543);
    addk(20, 16, 0, 0.014047082449754134); addk(40, 16, 0, 0.013199295577768392);
    addk(1, 16, 2, 0.025975750867291703); addk(1, 16, 5, 0.020855463483416447);
    addk(1, 16, 15, 0.015926153800805708);
}
static double C_TS_LO, C_TS_HI;
/* get_eps_r_z3(m, alpha0 = 16, c_lo), m an integer order (the real order mu >= m) */
static double eps_r(int m, double c_lo) {
    int k;
    double lead = HUGE_VAL, s_lo, osc;
    for (k = 0; k < NRK; k++)
        if (m >= RK[k].M && 16.0 >= RK[k].A && c_lo >= RK[k].C && RK[k].v < lead) lead = RK[k].v;
    if (c_lo >= 40.0 && UB(0.013467796926940518) < lead) lead = UB(0.013467796926940518);   /* m1_a16_c40 */
    check(lead < HUGE_VAL, "eps_r: a Riccati key applies");
    s_lo = dn_sqrt(dn_add(dn_mul(16.0, c_lo), dn_mul(0.5, dn_mul((double)m, (double)m))));
    osc = dmax(up_div(C_TS_LO, 16.0), up_div(C_TS_HI, s_lo));
    return up_add(osc, lead);
}

/* ---- get_eps_a_sw(m, alpha0 = 16), (ea_16, ea_ca) ---- */
static double EA16[MMAX + 1], EACA[MMAX + 1];
static void eps_a(int m, double *ea16, double *eaca) {
    int it;
    double I = LB(1.08), b2 = 1.0, ea_k0 = m >= 20 ? UB(0.08) : UB(0.50);
    double c_b2 = up_mul(2.0, UB(0.11992461716011771)), r_b2 = up_mul(2.0, UB(0.0033413675919291546));
    double c_b1 = up_mul(2.0, UB(1.9152601147304527)), r_b1, case_a, case_b, c_ab;
    double t18 = up_mul(up_mul(UB(1.8), UB(1.8)), UB(1.8));       /* >= 1.8^3 */
    for (it = 0; it < 6; it++) {
        double I_new;
        /* 1.75 I^{2/3} >= 1.8  <=>  1.75^3 I^2 >= 1.8^3 (1.75^3 = 5.359375 exact) */
        check(dn_mul(5.359375, dn_mul(I, I)) >= t18, "eps_a: 1.75 I^(2/3) >= 1.8");
        b2 = up_add(up_div(c_b2, I), r_b2);
        I_new = dn_sub(1.5, b2);
        if (I_new > I) I = I_new;
    }
    if (m >= 20) r_b1 = up_mul(2.0, UB(0.025938198470838));
    else if (m >= 10) r_b1 = up_mul(2.0, UB(0.056331758896973977));
    else r_b1 = up_mul(2.0, UB(0.15369940494194376));
    case_a = dmax(dmax(ea_k0, b2), up_add(up_div(c_b1, (double)m), r_b1));
    c_ab = m >= 40 ? UB(0.55278506918391745) : UB(4.1631762838445328);
    case_b = up_div(up_mul(2.0, c_ab), 16.0);
    *ea16 = dmax(case_a, case_b);
    *eaca = case_a;
}

/* ---- dw charge 2 (dw_edge1/asep + dw_R_B1/ms + dw_ld + b1_R) ---- */
static double dw_cs(int ms, double asep) {
    double ld, b1;
    if (asep == 8.0 && ms >= 20) ld = UB(0.13592031107833805);
    else if (asep == 4.0 && ms >= 16) ld = UB(0.15380064357760892);
    else if (asep == 2.0 && ms >= 16) ld = UB(0.16146400834099364);
    else ld = UB(0.16310845179992503);
    b1 = ms >= 10 ? UB(0.025938198470838) : UB(0.11209225761321512);
    return up_mul(2.0, up_add(up_add(up_div(UB(0.90587158773733101), asep), up_div(UB(2.150852460119038), (double)ms)),
                              up_add(ld, b1)));
}

/* ---- certified I_dw : I_dw(s) = (1/pi)((1 + s^2) atan(1/s) - s) = int_0^1 F,
   F(r) = (1/pi) atan(sqrt(1 - r)/s), s = g/e. dI/ds = (2/pi)(s atan(1/s) - 1) < 0, so I_dw is
   decreasing in s and s is increasing in g: on a cell [g0, g1] use s_lo = g0 / e(g0) (down).
   Bounds used: min of 1/2 (F <= 1/2), the interval closed form, and 2/(3 pi s) (atan x <= x
   inside the integral). A 64 bin Riemann bracket of the decreasing F checks the closed form. ---- */
static iv idivp(iv x, iv y) { return imul(x, mk(dn_div(1.0, y.hi), up_div(1.0, y.lo))); }   /* y > 0 */
static const iv IV_PI_ = { 3.141592653589793115997963468544, 3.141592653589793560087173318607 };
/* odd alternating series sum_{k<24} (-1)^k u^{2k+1}/(2k+1), |u| <= umax < 1; remainder
   |u|^49/49 (alternating, decreasing terms) */
static iv atan_series(iv u) {
    iv u2 = imul(u, u), p = u, sum = ip(0.0);
    double am, tail;
    int k;
    for (k = 0; k < 24; k++) {
        double d = (double)(2 * k + 1);
        iv term = imul(p, mk(dn_div(1.0, d), up_div(1.0, d)));
        sum = (k % 2 == 0) ? iadd(sum, term) : isub(sum, term);
        p = imul(p, u2);
    }
    am = dmax(-p.lo, p.hi);
    tail = up_div(nneg(am), 49.0);
    return mk(dn_sub(sum.lo, tail), up_add(sum.hi, tail));
}
/* atan on a point x >= 0 (enclosure) */
static iv atan_pt(double x) {
    iv X = ip(x);
    if (x <= 0.0) return ip(0.0);
    if (x > 1.0) {                                    /* pi/2 - atan(1/x), 1/x in (0, 1) */
        iv inv = mk(dn_div(1.0, x), up_div(1.0, x));
        iv lo = atan_pt(inv.lo), hi = atan_pt(inv.hi);
        return isub(iscal(0.5, IV_PI_), mk(lo.lo, hi.hi));
    }
    if (x > 0.4) {                                    /* pi/4 + atan((x - 1)/(x + 1)), |u| <= 3/7 */
        iv u = idivp(isub(X, ip(1.0)), iadd(X, ip(1.0)));
        return iadd(iscal(0.25, IV_PI_), atan_series(u));
    }
    return atan_series(X);                            /* 0 < x <= 0.4 */
}
static iv iatan(iv x) { iv a = atan_pt(x.lo), b = atan_pt(x.hi); return mk(a.lo, b.hi); }   /* x >= 0 */
/* interval closed form at a point s > 0 */
static iv idw_closed(double s) {
    iv S = ip(s), inv = mk(dn_div(1.0, s), up_div(1.0, s));
    iv v = isub(imul(iadd(ip(1.0), imul(S, S)), iatan(inv)), S);
    return idivp(v, IV_PI_);
}
/* Riemann bracket of int_0^1 F, F decreasing: right sum <= I <= left sum */
static void idw_riemann(double s, double *lo, double *hi) {
    double sl = 0.0, sh = 0.0;
    int k, N = 64;
    for (k = 0; k <= N; k++) {
        double r = (double)k / (double)N;               /* exact */
        double w = 1.0 - r;                             /* exact */
        iv q = idivp(isqrt(ip(w)), ip(s));
        iv F = idivp(iatan(mk(nneg(q.lo), q.hi)), IV_PI_);
        if (k >= 1) sl = dn_add(sl, F.lo);
        if (k <= N - 1) sh = up_add(sh, F.hi);
    }
    *lo = dn_div(sl, (double)N); *hi = up_div(sh, (double)N);
}
static double idw_cert(double g0) {
    double e_hi, s, best = 0.5, c3;
    if (g0 <= 0.0) return 0.5;
    e_hi = up_sqrt(up_sub(1.0, dn_mul(g0, g0)));
    if (!(e_hi > 0.0)) return 0.0;                    /* g0 = 1: e = 0, the TV strip is empty */
    s = dn_div(g0, e_hi);
    if (!(s > 0.0)) return 0.5;
    c3 = up_div(2.0, dn_mul(dn_mul(3.0, PI_LO), s));
    best = dmin(best, c3);
    if (s < 1e6) {
        iv c = idw_closed(s);
        double rl, rh;
        check(c.lo <= c.hi && c.hi - c.lo < 1e-12, "I_dw closed form width");
        idw_riemann(s, &rl, &rh);
        check(rl <= c.hi && c.lo <= rh, "I_dw Riemann bracket");
        check(c.lo <= c3, "I_dw <= 2/(3 pi s)");
        best = dmin(best, c.hi);
    }
    return best;
}

/* g^{1/6} upward: t >= sqrt(x) (up), x6 with x6^3 >= t checked in downward arithmetic */
static double g16_up(double x) {
    volatile double t = up_sqrt(x), c;
    fesetround(FE_TONEAREST); c = cbrt(t);
    while (dn_mul(dn_mul(c, c), c) < t) { fesetround(FE_TONEAREST); c = nextafter(c, HUGE_VAL); }
    return c;
}

/* atanh(x)/x upward, 0 <= x < 1 (increasing in x) */
static double atanh_over_up(double x) {
    volatile double r, vx = x;
    if (x < 1e-8) return up_add(1.0, up_mul(x, x));           /* atanh(x)/x <= 1 + x^2 there */
    fesetround(FE_TONEAREST); r = atanh(vx);
    return up_div(up_add(r, up_mul(r, RPAD)), x);
}

/* ---- Near-ball budget for one fixed config (ms, asep) at rung R0 on one cell ---- */
typedef struct { double bud, vtv, margA4, gterm, lterm, pterm, L1, vtop, vsm, idw; int ok; } c8;
static c8 bud7(double g0, double g1, double R0, int ms, double asep) {
    c8 out;
    cellb b = cell(g0, g1, 1);
    double R0c = dn_mul(dn_mul(R0, R0), R0);
    double a_ub = up_div(1.0, dn_sqrt(dn_sqrt(g0))), a_lb = a_dn(g1);
    double e_lo = dn_sqrt(dmax(0.0, dn_sub(1.0, up_mul(g1, g1))));
    double e_ub = up_sqrt(up_sub(1.0, dn_mul(g0, g0)));
    double c_lo = dn_mul(dn_mul(e_lo, a_lb), R0);
    double cax4 = up_mul(up_sqrt(g1), up_sqrt(up_sqrt(g1)));
    double aR = up_mul(a_ub, R0), Imax0 = up_add(aR, 1.0), aRh = up_add(aR, 0.5), aRh2 = up_mul(aRh, aRh);
    double h_ub, S3, L1, erb, deltab, margin, topb, dw, vtop, vsm = 0.0, kap, ER[MMAX + 1];
    double kb4 = up_div(KB, dn_mul(4.0, R0));
    int k;
    out.ok = 0; out.bud = -HUGE_VAL; out.vtv = HUGE_VAL;
    if (!(dn_mul(a_lb, R0) >= (double)ms)) return out;
    for (k = 1; k <= ms; k++) ER[k] = eps_r(k, c_lo);
    erb = ER[ms];
    deltab = dn_sub(0.25, erb);
    margin = dn_sub(deltab, kb4);
    if (!(margin > 0.0)) return out;
    h_ub = e_ub >= 1.0 ? 1.0 : dmin(1.0, up_mul(up_mul(g1, g1), atanh_over_up(e_ub)));
    S3 = up_mul(up_div(up_mul(a_ub, a_ub), 2.0), up_add(1.0, h_ub));
    L1 = up_div(up_mul(0.25, up_add(up_mul(2.25, Imax0), up_div(up_mul(S3, up_mul(R0, R0)), 2.0))), R0c);
    topb = up_mul(up_add(0.5, EA16[ms]), up_add(0.25, erb));
    dw = dw_cs(ms, asep);
    vtop = up_div(up_mul(topb, aRh2), R0c);
    for (k = 1; k < ms; k++) {
        double dea = nneg(up_sub(EA16[k], EA16[ms]));
        double dtop = nneg(up_sub(up_mul(up_add(0.5, EA16[k]), up_add(0.25, ER[k])), topb));
        double t = up_add(up_add(up_div(up_mul(ER[k], Imax0), R0), up_div(up_mul(dea, cax4), PI_LO)), up_div(dtop, R0));
        vsm = up_add(vsm, up_mul((double)(2 * k + 1), t));
    }
    vsm = up_div(vsm, dn_mul(R0, R0));
    kap = dn_sub(dn_sub(dn_sub(dn_mul(margin, b.A4), up_mul(EACA[ms], b.G.hi)), up_mul(EA16[ms], b.L.hi)), up_mul(dw, b.P.hi));
    check(b.A4 > 0.0 && L1 >= 0.0 && vtop >= 0.0 && vsm >= 0.0, "bud7 term signs");
    out.bud = dn_sub(kap, up_add(up_add(L1, vtop), vsm));
    out.margA4 = dn_mul(margin, b.A4); out.gterm = up_mul(EACA[ms], b.G.hi);
    out.lterm = up_mul(EA16[ms], b.L.hi); out.pterm = up_mul(dw, b.P.hi);
    out.L1 = L1; out.vtop = vtop; out.vsm = vsm;
    /* certified v_tv4 : (aRh^2 e_ub I_dw + (1 + 1/4) aRh) / R0^3 */
    out.idw = idw_cert(g0);
    out.vtv = up_div(up_add(up_mul(up_mul(aRh2, e_ub), out.idw), up_mul(1.25, aRh)), R0c);
    out.ok = 1;
    return out;
}

/* ---- one near-ball band row: strip [g0, g1], rung R0, config (ms, asep), imported 3D upper ends ---- */
typedef struct {
    const char *name; double g0, g1, R0; int ms; double asep;
    double R0p, vlin3, vbot3, vsep3, err1;
} row8;
#define NCELL 50
static const row8 ROWS[] = {
  {"g_0.97_0.98_R156_ms80_a2", 0.97, 0.98, 156, 80, 2.0, 155.6044, 0.0037182560036263363, 0.002273175118105572, 0.020002790634925778, 0.0},
  {"g_0.98_0.99_R226_ms60_a2", 0.98, 0.99, 226, 60, 2.0, 225.6197, 0.0025703022267541697, 0.001217424434866599, 0.021527617382436304, 0.0},
  {"g_0.99_0.995_R473_a1.5", 0.99, 0.995, 473, 40, 1.5, 472.6039, 0.0012266857041690062, 0.0005760748081696825, 0.03805227782308697, 42.34180890787734},
  {"g_0.995_1_R925.41_a1.5", 0.995, 1, 925.41, 40, 1.5, 925.0234, 0.0006274582821415481, 0.00021373805845053908, 0.016794353409222328, 47.37572715693998},
};
#define NROWS ((int)(sizeof(ROWS) / sizeof(ROWS[0])))
static int n_closed = 0, n_closed_tv = 0;
typedef struct { double bud7, T, tsep, terr, tbot, tlin, vtv, bud9, bud9tv; c8 c; double x0, x1; } cellrep;
static void print_cell(const char *tag, const cellrep *q) {
    fesetround(FE_TONEAREST);
    printf("      \"%s\": {\"cell_g0\": %.17g, \"cell_g1\": %.17g,\n", tag, q->x0, q->x1);
    fesetround(FE_DOWNWARD);
    printf("        \"margin_A4_lo\": %.10e, \"bud7_lo\": %.10e, \"bud9_lo\": %.10e, \"bud9_minus_vtv4_lo\": %.10e,\n",
           q->c.margA4, q->bud7, q->bud9, q->bud9tv);
    fesetround(FE_UPWARD);
    printf("        \"eaca_G_ub\": %.10e, \"ea16_L_ub\": %.10e, \"dw_P_ub\": %.10e, \"L1_ub\": %.10e, \"vtop_ub\": %.10e, \"vsm_ub\": %.10e,\n",
           q->c.gterm, q->c.lterm, q->c.pterm, q->c.L1, q->c.vtop, q->c.vsm);
    printf("        \"T_cell_ub\": %.10e, \"T_vsep3_ub\": %.10e, \"T_2err1_ub\": %.10e, \"T_vbot3_ub\": %.10e, \"T_vlin3_ub\": %.10e, \"Idw_ub\": %.10e, \"vtv4_ub\": %.10e}",
           q->T, q->tsep, q->terr, q->tbot, q->tlin, q->c.idw, q->vtv);
    fesetround(FE_TONEAREST);
}
static void run_row(const row8 *r, int ncell, int last) {
    int i, ninv = 0, have_t = 0;
    volatile double vg0 = r->g0, vg1 = r->g1, vn = (double)ncell, h, x0;
    double R0p = LB(r->R0p), R0 = r->R0, p, q, v3, sep, err, bot, lin, maxtv = 0.0, Tmax = 0.0;
    double bud9 = HUGE_VAL, bud9tv = HUGE_VAL, bud7min = HUGE_VAL;
    cellrep worst_tv, at;
    int j;
    double targets[2] = { 0.25, 0.5 };
    p = R0p; for (j = 1; j < 12; j++) p = up_mul(p, R0p);
    q = R0; for (j = 1; j < 12; j++) q = dn_mul(q, R0);
    q = dn_mul(q, r->g0);
    check(p <= q && R0p > 0.0, "R0' <= R0 g_lo^(1/12)");
    sep = UB(r->vsep3);
    err = up_div(up_mul(2.0, UB(r->err1)), dn_mul(R0p, R0p));
    bot = UB(r->vbot3);
    lin = UB(r->vlin3);
    v3 = up_add(up_add(sep, err), up_add(bot, lin));
    fesetround(FE_TONEAREST);
    h = (vg1 - vg0) / vn;
    x0 = vg0;
    for (i = 0; i < ncell; i++) {
        volatile double x1, vi = (double)(i + 1);
        cellrep cr;
        double a4c;
        fesetround(FE_TONEAREST);
        if (i < ncell - 1) x1 = vg0 + h * vi; else x1 = vg1;
        cr.c = bud7(x0, x1, R0, r->ms, r->asep);
        cr.x0 = x0; cr.x1 = x1;
        if (!cr.c.ok) { ninv++; x0 = x1; continue; }
        /* per cell T: mu_max/R <= x0^{-1/4} + 1/R0, (R'/R)^2 = g^{1/6} <= x1^{1/6} */
        a4c = up_div(1.0, dn_sqrt(dn_sqrt(x0)));
        cr.T = up_mul(up_add(a4c, up_div(1.0, R0)), g16_up(x1));
        cr.bud7 = cr.c.bud;
        cr.tsep = up_mul(cr.T, sep); cr.terr = up_mul(cr.T, err); cr.tbot = up_mul(cr.T, bot); cr.tlin = up_mul(cr.T, lin);
        cr.vtv = cr.c.vtv;
        cr.bud9 = dn_sub(cr.bud7, up_mul(cr.T, v3));
        cr.bud9tv = dn_sub(cr.bud9, cr.vtv);
        if (cr.bud9 < bud9) bud9 = cr.bud9;
        if (cr.bud9tv < bud9tv) { bud9tv = cr.bud9tv; worst_tv = cr; }
        if (cr.bud7 < bud7min) bud7min = cr.bud7;
        if (cr.vtv > maxtv) maxtv = cr.vtv;
        if (cr.T > Tmax) Tmax = cr.T;
        for (j = 0; j < 2; j++) if (!have_t && x0 <= targets[j] && targets[j] <= x1 && r->g0 < r->g1) { at = cr; have_t = 1; }
        x0 = x1;
    }
    if (ninv) { bud9 = -HUGE_VAL; bud9tv = -HUGE_VAL; }
    if (bud9 >= 0.0) n_closed++;
    if (bud9tv >= 0.0) n_closed_tv++;
    fesetround(FE_TONEAREST);
    printf("    {\"row\": \"%s\", \"g0\": %.17g, \"g1\": %.17g, \"R0\": %.17g, \"ms\": %d, \"asep\": %.1f, \"cells\": %d, \"cells_invalid\": %d,\n",
           r->name, r->g0, r->g1, R0, r->ms, r->asep, ncell, ninv);
    fesetround(FE_DOWNWARD);
    printf("      \"R0p_lo\": %.10e, \"bud7_min_lo\": %.10e,", R0p, bud7min);
    fesetround(FE_UPWARD);
    printf(" \"T_max_ub\": %.10e, \"v3_sum_ub\": %.10e, \"vtv4_max_ub\": %.10e,\n", Tmax, v3, maxtv);
    fesetround(FE_DOWNWARD);
    printf("      \"bud9_lo\": %.10e, \"bud9_minus_vtv4_lo\": %.10e, \"closed_without_vtv4\": %s, \"closed\": %s",
           bud9, bud9tv, bud9 >= 0.0 ? "true" : "false", bud9tv >= 0.0 ? "true" : "false");
    if (!ninv) {
        printf(",\n");
        print_cell("worst_cell", &worst_tv);
        if (have_t) { printf(",\n"); print_cell("cell_at_spike_gamma", &at); }
    }
    printf("}%s\n", last ? "" : ",");
    fesetround(FE_TONEAREST);
}

int main(void) {
    int m, i;
    fesetround(FE_TONEAREST);
    KB = UB(3.478685975);
    C_TS_LO = UB(0.53732897402761925);
    C_TS_HI = UB(0.53449118042815247);
    init_keys();
    printf("{\n");
    printf("  \"certificate\": \"polya_4d_oblate_nearball_tail\",\n");
    check(up_mul(0.1, 0.1) > dn_mul(0.1, 0.1) && up_add(1.0, 1e-30) > dn_add(1.0, 1e-30), "directed rounding active");
    for (m = 1; m <= MMAX; m++) { eps_a(m, &EA16[m], &EACA[m]); check(EA16[m] >= EACA[m], "ea_16 >= ea_ca"); }
    printf("  \"kind\": \"HYBRID: C99 directed rounding (4D terms and v_tv4) + 3D oblate mpmath.iv constants imported from [Per26c] (v_sep, v_bot, v_lin)\",\n");
    printf("  \"rows\": [\n");
    for (i = 0; i < NROWS; i++) run_row(&ROWS[i], ROWS[i].g0 == ROWS[i].g1 ? 1 : NCELL, i == NROWS - 1);
    printf("  ],\n");
    fesetround(FE_TONEAREST);
    printf("  \"rows_closed_without_vtv4\": %d, \"rows_closed\": %d, \"n_rows\": %d,\n", n_closed, n_closed_tv, NROWS);
    printf("  \"n_check\": %d,\n", n_check);
    printf("  \"n_fail\": %d,\n", n_fail);
    printf("  \"verdict\": \"%s\"\n", n_fail == 0 ? "OK: every row printed is a certified (hybrid) bound, v_tv4 included; a row closes R_tail at its rung iff closed is true" : "FAIL");
    printf("}\n");
    return n_fail == 0 ? 0 : 1;
}
