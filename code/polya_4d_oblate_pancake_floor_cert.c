/* 4D pancake floor from [FLPS23] on the 3D ball base plus the exact
   Dirichlet slab, certified with directed rounding (no FMA, C99).

   The oblate spheroid E(g) = {(y,z) in R^3 x R : |y|^2/a^2 + z^2/c^2 < 1},
   a = g^(-1/4), c = g^(3/4), a^3 c = 1, lies in the cylinder B3(a) x (-c,c).
   Dirichlet monotonicity and separation of variables give
       N_E(lam) <= sum_{n>=1} N_B3(a)(lam - n^2 pi^2 / (4 c^2)),
   and the Polya inequality for the 3D ball [FLPS23],
       N_B3(a)(mu) <= |B3(a)| mu^(3/2) / (6 pi^2) = 2 a^3 mu^(3/2) / (9 pi),
   together with W = a^3 c lam^2 / 64 = lam^2 / 64 and x = c^2 lam give
       N_E / W <= F(x) := (128 / (9 pi)) sum_{n>=1} (x - n^2 pi^2/4)_+^(3/2) / x^2,
   which does not depend on g.

   This program certifies:
     (A) F(x) < 1 for every x in (0, X_FLOOR], X_FLOOR = 11.488 (cells of width H,
         numerator at the right end, denominator at the left end);
     (B) F(X_OVER) > 1 at X_OVER = 11.49, so the ball+slab floor cannot pass 11.49.
   Hence the ball+slab floor certifies the thin-pancake floor x <= 11.488 and gives
   nothing beyond it. Build: gcc -std=c99 -frounding-math -fno-fast-math
   -ffp-contract=off -mno-fma -O0 (or -O2) polya_4d_oblate_pancake_floor_cert.c -lm */
#include <fenv.h>
#include <math.h>
#include <stdio.h>

#pragma STDC FENV_ACCESS ON

static int n_check = 0, n_fail = 0;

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

static void check(int ok, const char *what) {
    n_check++;
    if (!ok) { n_fail++; fesetround(FE_TONEAREST); printf("  FAIL: %s\n", what); }
}

static double PI_LO, PI_HI;

/* upper bound of sum_{n>=1} (x - n^2 pi^2/4)_+^(3/2) for x >= 0 */
static double sum_up(double x) {
    double s = 0.0;
    int n;
    for (n = 1; n < 100; n++) {
        double e = dn_div(dn_mul(dn_mul((double)n * n, PI_LO), PI_LO), 4.0);
        double t;
        if (e >= x) break;
        t = up_sub(x, e);
        s = up_add(s, up_mul(t, up_sqrt(t)));
    }
    return s;
}

/* lower bound of the same sum */
static double sum_dn(double x) {
    double s = 0.0;
    int n;
    for (n = 1; n < 100; n++) {
        double e = up_div(up_mul(up_mul((double)n * n, PI_HI), PI_HI), 4.0);
        double t;
        if (e >= x) break;
        t = dn_sub(x, e);
        s = dn_add(s, dn_mul(t, dn_sqrt(t)));
    }
    return s;
}

int main(void) {
    const double X_FLOOR = 11.488, X_OVER = 11.49, X_START = 2.4;
    const long NCELL = 2000000L;
    double K_UP, K_LO, h, worst = 0.0, worst_x = 0.0, fover, f_at_floor;
    long i;
    char buf[160];

    fesetround(FE_TONEAREST);
    PI_LO = 3.141592653589793;              /* double just below pi */
    PI_HI = nextafter(PI_LO, 4.0);          /* double just above pi */
    check(up_mul(0.1, 0.1) > dn_mul(0.1, 0.1), "directed rounding active");
    check(PI_LO < PI_HI, "pi bracket");
    K_UP = up_div(128.0, dn_mul(9.0, PI_LO));
    K_LO = dn_div(128.0, up_mul(9.0, PI_HI));

    /* below pi^2/4 the sum is empty: F = 0 on (0, X_START] since X_START < pi^2/4 */
    check(X_START < dn_div(dn_mul(PI_LO, PI_LO), 4.0), "X_START < pi^2/4 so F = 0 on (0, X_START]");

    /* (A) cell sweep on [X_START, X_FLOOR] */
    h = (X_FLOOR - X_START) / (double)NCELL;
    for (i = 0; i < NCELL; i++) {
        double x1, x2, f;
        fesetround(FE_TONEAREST);
        x1 = X_START + h * (double)i;
        x2 = (i == NCELL - 1) ? X_FLOOR : X_START + h * (double)(i + 1);
        if (x2 > X_FLOOR) x2 = X_FLOOR;
        f = up_div(up_mul(K_UP, sum_up(x2)), dn_mul(x1, x1));
        if (f > worst) { worst = f; worst_x = x2; }
        if (!(f < 1.0)) { sprintf(buf, "cell %ld [%.12f, %.12f] F_up = %.12f", i, x1, x2, f); check(0, buf); }
    }
    check(worst < 1.0, "(A) sup F < 1 on (0, 11.488]");
    f_at_floor = up_div(up_mul(K_UP, sum_up(X_FLOOR)), dn_mul(X_FLOOR, X_FLOOR));

    /* (B) the floor is sharp: F(11.49) > 1 */
    fover = dn_div(dn_mul(K_LO, sum_dn(X_OVER)), up_mul(X_OVER, X_OVER));
    check(fover > 1.0, "(B) F(11.49) > 1: ball+slab floor stops below 11.49");

    fesetround(FE_TONEAREST);
    printf("{\n");
    printf("  \"certificate\": \"polya_4d_oblate_ball_slab_pancake_floor\",\n");
    printf("  \"F\": \"(128/(9 pi)) sum_n (x - n^2 pi^2/4)_+^(3/2) / x^2, g-independent\",\n");
    printf("  \"cells\": %ld, \"x_start\": %.6f, \"x_floor\": %.6f,\n", NCELL, X_START, X_FLOOR);
    fesetround(FE_UPWARD);
    printf("  \"sup_F_up_on_cells\": %.12f, \"at_x\": %.9f, \"F_up_at_x_floor\": %.12f,\n", worst, worst_x, f_at_floor);
    fesetround(FE_DOWNWARD);
    printf("  \"F_lo_at_11.49\": %.12f,\n", fover);
    fesetround(FE_TONEAREST);
    printf("  \"n_check\": %d,\n", n_check);
    printf("  \"n_fail\": %d\n", n_fail);
    printf("}\n");
    return n_fail == 0 ? 0 : 1;
}
