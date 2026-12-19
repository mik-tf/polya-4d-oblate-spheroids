/*
 * polya_4d_oblate_thin_tail_cert.c
 *
 * Directed-rounding C99 interval certifier for the uniform thin-pancake
 * asymptotic tail on (0, 1/190] (x >= 79) and (0, 1/180] (x >= 500), where
 * x = gamma^{3/2} k^2 = c^2 k^2.
 *
 * Hybrid trust base: every 4D thin-pancake term and room bound is certified in
 * outward-rounded C99 (fenv directed rounding, 0 FMA); the transferred 3D
 * oblate separation/bottom/axis constants (sep, err1, bot, botg, msum) are
 * imported from the mpmath.iv interval certificates of [Per26c] and widened
 * outward by 1 ulp before transfer via Q = (1 + 1/X0)^2.
 *
 * Build:
 *   gcc -std=c99 -D_XOPEN_SOURCE=700 -frounding-math -fno-fast-math \
 *       -ffp-contract=off -mno-fma -O0|-O2 polya_4d_oblate_thin_tail_cert.c -lm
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
static double nneg(double a) { return a > 0.0 ? a : 0.0; }

static const double PI_LO = 3.141592653589793115997963468544;
static const double PI_HI = 3.141592653589793560087173318607;
static const double RPAD = 1e-15;
static double asin_up_i(volatile double x) { fesetround(FE_TONEAREST); volatile double r = asin(x); return up_add(r, up_mul(r, RPAD)); }
static double asin_dn_i(volatile double x) { fesetround(FE_TONEAREST); volatile double r = asin(x); return dmax(0.0, dn_sub(r, up_mul(r, RPAD))); }
static double (*volatile asin_up)(double) = asin_up_i;
static double (*volatile asin_dn)(double) = asin_dn_i;

static int n_fail = 0, n_check = 0;
static void check(int ok, const char *what) {
    n_check++;
    if (!ok) { n_fail++; fesetround(FE_TONEAREST); printf("  \"FAIL\": \"%s\",\n", what); }
}

typedef struct { double lo, hi; } iv;
static iv mk(double lo, double hi) { iv r; r.lo = lo; r.hi = hi; return r; }
static iv ip(double x) { return mk(x, x); }
static double dmin(double a, double b) { return a < b ? a : b; }
static iv iadd(iv x, iv y) { return mk(dn_add(x.lo, y.lo), up_add(x.hi, y.hi)); }
static iv isub(iv x, iv y) { return mk(dn_sub(x.lo, y.hi), up_sub(x.hi, y.lo)); }
static iv imul(iv x, iv y) {
    double l = dmin(dmin(dn_mul(x.lo, y.lo), dn_mul(x.lo, y.hi)), dmin(dn_mul(x.hi, y.lo), dn_mul(x.hi, y.hi)));
    double h = dmax(dmax(up_mul(x.lo, y.lo), up_mul(x.lo, y.hi)), dmax(up_mul(x.hi, y.lo), up_mul(x.hi, y.hi)));
    return mk(l, h);
}
static iv iscal(double k, iv x) { return imul(ip(k), x); }
static iv isqrt(iv x) { return mk(dn_sqrt(dmax(0.0, x.lo)), up_sqrt(dmax(0.0, x.hi))); }
static iv iasin(iv x) { return mk(asin_dn(x.lo), asin_up(x.hi)); }
static iv ie2(iv g) { return mk(dmax(0.0, dn_sub(1.0, up_mul(g.hi, g.hi))), up_sub(1.0, dn_mul(g.lo, g.lo))); }
static iv ie3(iv g) { iv e2 = ie2(g); return imul(e2, isqrt(e2)); }
static iv iG(iv g) {
    iv g3 = imul(imul(g, g), g);
    return iadd(isub(g3, iscal(3.0, imul(ie2(g), g))), iscal(3.0, imul(ie3(g), iasin(g))));
}
static iv iD(iv g) {
    iv om = isub(ip(1.0), g);
    return isub(iscal(2.0, ie3(g)), imul(imul(om, om), iadd(ip(2.0), g)));
}

#define UB(x) nextafter((x), HUGE_VAL)
#define LB(x) nextafter((x), -HUGE_VAL)
#define MMAX 100

/* ---- Thin-tail analytic constants ---- */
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
static double eps_r(int m, double c_lo) {
    int k;
    double lead = HUGE_VAL, s_lo, osc;
    for (k = 0; k < NRK; k++)
        if (m >= RK[k].M && 16.0 >= RK[k].A && c_lo >= RK[k].C && RK[k].v < lead) lead = RK[k].v;
    if (c_lo >= 40.0 && UB(0.013467796926940518) < lead) lead = UB(0.013467796926940518);
    check(lead < HUGE_VAL, "eps_r: a Riccati key applies");
    s_lo = dn_sqrt(dn_add(dn_mul(16.0, c_lo), dn_mul(0.5, dn_mul((double)m, (double)m))));
    osc = dmax(up_div(C_TS_LO, 16.0), up_div(C_TS_HI, s_lo));
    return up_add(osc, lead);
}
static double EA16[MMAX + 1], EACA[MMAX + 1];
static void eps_a(int m, double *ea16, double *eaca) {
    int it;
    double I = LB(1.08), b2 = 1.0, ea_k0 = m >= 20 ? UB(0.08) : UB(0.50);
    double c_b2 = up_mul(2.0, UB(0.11992461716011771)), r_b2 = up_mul(2.0, UB(0.0033413675919291546));
    double c_b1 = up_mul(2.0, UB(1.9152601147304527)), r_b1, case_a, case_b, c_ab;
    double t18 = up_mul(up_mul(UB(1.8), UB(1.8)), UB(1.8));
    for (it = 0; it < 6; it++) {
        double I_new;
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

/* ---- Normalized budget on (0, g1] x [x0, infinity) ---- */
typedef struct {
    double budget, bud_tv, gate, margin, deltab, kb4, gterm, lterm, pterm, L1, vtop, vsm, vtv, c_lo, aR_lo;
    int ms; double asep; int ok;
} thin;

static double KB_THIN, A4N_LO, K_UP;

static thin thin_budget(double g1, double x0, int fms, double fasep) {
    static const int MS[5] = { 20, 40, 60, 80, 100 };
    static const double AS[4] = { 1.5, 2.0, 4.0, 8.0 };
    thin best;
    double sx_lo = dn_sqrt(x0), sx_up = up_sqrt(x0);
    double x15_lo = dn_mul(x0, sx_lo);
    double e_lo = dn_sqrt(dmax(0.0, dn_sub(1.0, up_mul(g1, g1))));
    double aR_lo = dn_div(sx_lo, g1);                 /* a R = sqrt(x)/g >= sqrt(x0)/g1 */
    double c_lo = dn_mul(e_lo, aR_lo);
    double g2 = up_mul(g1, g1), g3 = up_mul(g2, g1);
    double Gn, Ln, Dn, L1, vtv, sxg, ER[MMAX + 1];
    double kb4 = up_div(up_mul(KB_THIN, g2), dn_mul(4.0, sx_lo));
    int m, i, j;
    /* K G(g1), K (1 - e^3)(g1), (K/2) D(g1); all increasing in g, all >= 0 at g = 0 */
    Gn = up_mul(K_UP, nneg(iG(ip(g1)).hi));
    Ln = up_mul(K_UP, nneg(up_sub(1.0, ie3(ip(g1)).lo)));
    check(up_mul(5.0, g2) <= 1.0, "cell inside [0, 1/sqrt5] where D is increasing");
    Dn = up_mul(up_div(K_UP, 2.0), nneg(iD(ip(g1)).hi));
    /* L1 / a^3 with h <= 1 */
    L1 = up_mul(0.25, up_add(up_mul(2.25, up_add(up_div(g2, x0), up_div(g3, x15_lo))),
                             up_div(up_mul(2.0, g1), up_mul(4.0, sx_lo))));
    sxg = up_add(sx_up, up_div(g1, 2.0));            /* sqrt x + g/2 */
    /* v_tv4 / a^3, CERTIFIED (turning-point bound, I_dw <= 1/2 since F <= 1/2, e <= 1, coefficient 1.25):
       (1/2)(sqrt x + g/2)^2 g / x^1.5 + 1.25 (sqrt x / g + 1/2) g^3 / x^1.5 */
    vtv = up_add(up_div(up_mul(up_mul(up_mul(sxg, sxg), g1), 0.5), x15_lo),
                 up_div(up_mul(up_mul(1.25, up_add(up_div(sx_up, g1), 0.5)), g3), x15_lo));
    for (m = 1; m <= MMAX; m++) ER[m] = eps_r(m, c_lo);
    best.ok = 0; best.budget = -HUGE_VAL;
    for (i = 0; i < 5; i++) for (j = 0; j < 4; j++) {
        int ms = MS[i], k;
        double asep = AS[j], erb = ER[ms], deltab, margin, topb, dw, vtop, vsm = 0.0, gate, bud;
        if (ms != fms || asep != fasep) continue;
        if (!(aR_lo >= (double)ms)) continue;
        deltab = dn_sub(0.25, erb);
        margin = dn_sub(deltab, kb4);
        if (!(margin > 0.0)) continue;
        topb = up_mul(up_add(0.5, EA16[ms]), up_add(0.25, erb));
        dw = dw_cs(ms, asep);
        vtop = up_div(up_mul(up_mul(topb, up_mul(sxg, sxg)), g1), x15_lo);
        for (k = 1; k < ms; k++) {
            double der = ER[k];
            double dea = nneg(up_sub(EA16[k], EA16[ms]));
            double dtop = nneg(up_sub(up_mul(up_add(0.5, EA16[k]), up_add(0.25, ER[k])), topb));
            double t = up_add(up_add(up_mul(der, up_add(up_div(1.0, g1), up_div(1.0, sx_lo))), up_div(dea, PI_LO)),
                              up_div(dtop, sx_lo));
            vsm = up_add(vsm, up_mul((double)(2 * k + 1), t));
        }
        /* er_k g^2 (1 + g/sqrt x) and g^3 (dea/pi + dtop/sqrt x): increasing in g, evaluated at g1 */
        vsm = up_div(up_mul(vsm, g3), x0);
        gate = dn_sub(dn_sub(dn_sub(dn_mul(margin, A4N_LO), up_mul(EACA[ms], Gn)), up_mul(EA16[ms], Ln)), up_mul(dw, Dn));
        bud = dn_sub(gate, up_add(up_add(L1, vtop), vsm));
        if (!best.ok || bud > best.budget) {
            best.ok = 1; best.budget = bud; best.bud_tv = dn_sub(bud, vtv); best.gate = gate; best.margin = margin;
            best.deltab = deltab; best.kb4 = kb4; best.gterm = up_mul(EACA[ms], Gn); best.lterm = up_mul(EA16[ms], Ln);
            best.pterm = up_mul(dw, Dn); best.L1 = L1; best.vtop = vtop; best.vsm = vsm; best.vtv = vtv;
            best.c_lo = c_lo; best.aR_lo = aR_lo; best.ms = ms; best.asep = asep;
        }
    }
    return best;
}


/* ---- Imported 3D oblate mpmath.iv constants from [Per26c] (gl = 0, gh = g1, X >= X0),
   each widened outward by 1 ulp before 4D transfer ---- */
typedef struct { const char *gname; double g1, x0, X0; int ms; double asep, sep, err1, bot, botg, msum; } imp;
static const imp IMP[] = {
  { "g1=1/190,x0=79,ms=100,asep=1.5", 1.0 / 190.0, 79.0, 1688.0, 100, 1.5, 0.020024370013647593, 15.1700849982786, 0.03385122400791607, 0.0024502607171061046, 0.00029645665213128567 },
  { "g1=1/180,x0=500,ms=100,asep=1.5", 1.0 / 180.0, 500.0, 1527.0, 100, 1.5, 0.021863421597093802, 15.064671237888781, 0.033869260051917885, 0.0026449342095569888, 0.0003277289437224258 },
};
#define NIMP ((int)(sizeof(IMP) / sizeof(IMP[0])))

static double best_g1 = 0.0, best_x0 = 0.0;

static void prow(const imp *p, int last) {
    thin t = thin_budget(p->g1, p->x0, p->ms, p->asep);
    if (!t.ok) t.bud_tv = -HUGE_VAL;
    char buf[200];
    double X0 = p->X0, sep = UB(p->sep), err1 = UB(p->err1), botg = UB(p->botg), msum = UB(p->msum);
    double Q, first, br, v4, marg;
    int ok_cell, ok_room, ok_fit;
    ok_cell = up_mul(up_mul(X0, X0), up_mul(p->g1, p->g1)) <= p->x0 && X0 >= (double)p->ms && X0 == floor(X0);
    sprintf(buf, "%s: X0^2 g1^2 <= x0, X0 >= m_split", p->gname); check(ok_cell, buf);
    Q = up_add(1.0, up_div(1.0, X0)); Q = up_mul(Q, Q);
    first = up_div(up_mul(2.0, err1), dn_mul(X0, X0));
    br = up_add(up_add(up_add(sep, first), up_mul(2.0, botg)), msum);
    v4 = up_mul(Q, br);
    ok_room = t.ok && t.bud_tv > 0.0;
    marg = ok_room ? dn_sub(t.bud_tv, v4) : -HUGE_VAL;
    ok_fit = ok_room && ok_cell && marg > 0.0;
    if (ok_fit && p->g1 > best_g1) { best_g1 = p->g1; best_x0 = p->x0; }
    fesetround(FE_TONEAREST);
    printf("    {\"case\": \"%s\", \"g1\": %.17g, \"x0\": %.17g, \"X0\": %.17g, \"ms\": %d, \"asep\": %.1f,\n",
           p->gname, p->g1, p->x0, X0, p->ms, p->asep);
    fesetround(FE_UPWARD);
    printf("      \"sep_ub\": %.10e, \"first_row_ub\": %.10e, \"botg_ub\": %.10e, \"msum_ub\": %.10e, \"Q_ub\": %.17g, \"v_sep_bot_axis4_ub\": %.10e,\n",
           sep, first, botg, msum, Q, v4);
    fesetround(FE_DOWNWARD);
    printf("      \"room_lo\": %.10e, \"margin_lo\": %.10e, \"fits\": %s}%s\n",
           t.bud_tv, marg, ok_fit ? "true" : "false", last ? "" : ",");
    fesetround(FE_TONEAREST);
}

int main(void) {
    int m, i;
    fesetround(FE_TONEAREST);
    KB_THIN = UB(8.196460726);
    C_TS_LO = UB(0.53732897402761925);
    C_TS_HI = UB(0.53449118042815247);
    init_keys();
    printf("{\n");
    printf("  \"certificate\": \"polya_4d_oblate_thin_tail\",\n");
    printf("  \"kind\": \"HYBRID: C99 directed rounding (4D thin-pancake room and transfer Q) + 3D oblate mpmath.iv constants imported from [Per26c]\",\n");
    check(up_mul(0.1, 0.1) > dn_mul(0.1, 0.1) && up_add(1.0, 1e-30) > dn_add(1.0, 1e-30), "directed rounding active");
    A4N_LO = dn_div(4.0, up_mul(9.0, PI_HI));
    K_UP = up_div(2.0, dn_mul(9.0, PI_LO));
    for (m = 1; m <= MMAX; m++) { eps_a(m, &EA16[m], &EACA[m]); check(EA16[m] >= EACA[m], "ea_16 >= ea_ca"); }
    printf("  \"pairs\": [\n");
    for (i = 0; i < NIMP; i++) prow(&IMP[i], i == NIMP - 1);
    printf("  ],\n");
    fesetround(FE_TONEAREST);
    printf("  \"largest_fitting_g1\": %.17g, \"its_x0\": %.17g,\n", best_g1, best_x0);
    printf("  \"n_check\": %d,\n", n_check);
    printf("  \"n_fail\": %d\n", n_fail);
    printf("}\n");
    return n_fail == 0 ? 0 : 1;
}
