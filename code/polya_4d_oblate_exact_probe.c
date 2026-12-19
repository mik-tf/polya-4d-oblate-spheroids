/*
 * polya_4d_oblate_exact_probe.c
 *
 * Exact-eigenvalue verification probe for the unconditional 4D lifted
 * Prufer theorem (left-branch threshold + v_max scaling + sharpened Dirichlet
 * join caps + right-branch n >= s_join).
 *
 * Computes exact sector eigenvalues (Gegenbauer tridiagonal + Sturm bisection)
 * and exact radial Dirichlet counts (scaled Prufer RK4), then checks EVERY
 * single left pair, right row, and sector total against the exact outward-rounded
 * unconditional lifted-Prufer certifier formulas.
 *
 * Usage: ./probe30 <gamma> <k>
 */
#include <fenv.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#pragma STDC FENV_ACCESS ON

#define NV 3217
#define NV_DN 3216
#define NS 2048
#define NBIS 44

static double cos2hi[NV + 1], sin2hi[NV + 1], cos2lo[NV + 1], sin2lo[NV + 1], vstep;
static double sgrid[NS + 1], qdn[NS + 1];
static double c2hi, c2lo, fwp_up, fwp_dn, mu2, vmax_up, vmax4_up, vmax4_dn;
static double c2g, s0g;
static volatile double pi_lo = 3.141592653589793;
static volatile double pi_hi = 3.1415926535897936;
static double two_over_pi2_up;

#define NTAB 7
static const double tab_r[NTAB] = {0.06, 0.10, 0.35, 0.40, 0.50, 0.60, 1.00};
static const double tab_c[NTAB] = {0.160, 0.180, 0.285, 0.310, 0.340, 0.440, 0.510};

static double z_up_scaled(double K_dn, double s1_up, double s4_dn, double s4_up)
{
    double best = 0.0, rprev = 0.0;
    for (int i = 0; i < NTAB; i++) {
        fesetround(FE_UPWARD);
        double hi_edge = (tab_r[i] * s4_up) * fwp_up;
        if (K_dn < hi_edge) {
            fesetround(FE_DOWNWARD);
            double lo_edge = (rprev * s4_dn) * fwp_dn;
            double kmin = K_dn > lo_edge ? K_dn : lo_edge;
            fesetround(FE_UPWARD);
            double v = (tab_c[i] * s1_up) / kmin;
            if (v > best) best = v;
        }
        rprev = tab_r[i];
    }
    fesetround(FE_DOWNWARD);
    double top_lo = s4_dn * fwp_dn;
    fesetround(FE_UPWARD);
    if (K_dn >= top_lo) {
        double v = (tab_c[NTAB - 1] * s1_up) / K_dn;
        if (v > best) best = v;
    }
    return best;
}

static double z_up_of_K(double K_dn)
{
    if (!(K_dn > 0.0)) return 1e300;
    double z1 = z_up_scaled(K_dn, 1.0, 1.0, 1.0);
    if (vmax_up < 1.0 && vmax_up > 0.0) {
        double z2 = z_up_scaled(K_dn, vmax_up, vmax4_dn, vmax4_up);
        if (z2 < z1) z1 = z2;
    }
    return z1;
}

static double I_up(double t)
{
    double acc = 0.0;
    for (int i = 0; i < NV; i++) {
        double sh = sin2hi[i + 1];
        if (sh <= 0.0) continue;
        double g = t + c2hi * cos2hi[i] + (-mu2) / sh;
        if (g > 0.0) acc += sqrt(g);
    }
    return acc * vstep * (2.0 / pi_lo);
}

static double I_dn(double t)
{
    fesetround(FE_DOWNWARD);
    double acc = 0.0;
    for (int i = 1; i < NV_DN; i++) {
        double sl = sin2lo[i];
        if (sl <= 0.0) continue;
        double g = t + c2lo * cos2lo[i + 1] + (-mu2) / sl;
        if (g > 0.0) acc += sqrt(g);
    }
    double res = (acc * vstep) * (2.0 / pi_hi);
    fesetround(FE_UPWARD);
    return res;
}

static double Y_up(double t)
{
    double acc = 0.0;
    for (int i = 0; i < NS; i++) {
        double s1 = sgrid[i + 1];
        double num = c2hi * s1 * s1 + (-t) + mu2 / qdn[i];
        if (num > 0.0) acc += sqrt(num / qdn[i]) * (sgrid[i + 1] - sgrid[i]);
    }
    return acc / pi_lo;
}

static double t_lower(double level, double tbot, double *lohint, double *hint)
{
    if (level <= 0.0) return tbot;
    double lo = *lohint > tbot ? *lohint : tbot, hi = *hint;
    if (hi < lo) hi = lo + 1.0;
    while (I_up(hi) <= level) { lo = hi; hi = hi + (hi - tbot) + 1.0; }
    for (int it = 0; it < NBIS; it++) {
        double md = lo + 0.5 * (hi - lo);
        if (md <= lo || md >= hi) break;
        if (I_up(md) <= level) lo = md; else hi = md;
    }
    *hint = hi; *lohint = lo;
    return lo;
}

static double cert_left_z(double x, double t_ref, double dt_est)
{
    if (!(t_ref < mu2)) return 2.0;
    fesetround(FE_DOWNWARD);
    double K0 = (mu2 - t_ref) / fwp_up;
    fesetround(FE_UPWARD);
    if (!(K0 > 0.0)) return 2.0;
    double z0 = z_up_of_K(K0);
    if (z0 >= 1.0) return 2.0;
    double step = (dt_est > 0.0) ? (0.6 * dt_est * z0) : (0.1 * (mu2 - t_ref));
    if (step <= 0.0) step = 1e-6 * (mu2 - t_ref);
    double best_z = 2.0, tp = t_ref + step;
    for (int it = 0; it < 5; it++) {
        if (!(tp < mu2)) { tp = t_ref + 0.5 * (mu2 - t_ref); if (!(tp < mu2)) break; }
        fesetround(FE_DOWNWARD);
        double K_dn = (mu2 - tp) / fwp_up;
        fesetround(FE_UPWARD);
        if (!(K_dn > 0.0)) break;
        double zc = z_up_of_K(K_dn);
        if (zc >= best_z) break;
        double idn = I_dn(tp);
        fesetround(FE_UPWARD);
        double req = x + zc;
        if (idn >= req) { best_z = zc; break; }
        double gap = req + (-idn);
        double add = (dt_est > 0.0) ? (0.65 * dt_est * gap) : (0.35 * (mu2 - tp));
        if (add < 1e-9 * (mu2 - tp)) add = 0.25 * (mu2 - tp);
        double tp_next = tp + add;
        if (tp_next >= mu2) tp_next = tp + 0.5 * (mu2 - tp);
        if (tp_next <= tp) break;
        tp = tp_next;
    }
    return best_z;
}

static long long ceil_m1_nonneg(double v)
{
    if (!(v > 1.0)) return 0;
    long long c = (long long)ceil(v) - 1;
    return c > 0 ? c : 0;
}

static int sturm(const double *d, const double *e, int M, double x)
{
    int c = 0;
    double q = d[0] - x;
    if (q < 0) c++;
    for (int i = 1; i < M; i++) {
        if (q == 0) q = 1e-300;
        q = d[i] - x - e[i - 1] * e[i - 1] / q;
        if (q < 0) c++;
    }
    return c;
}

static double rhs(double s, double th, double sg, double ll, double Lam)
{
    double q = 1 + s * s, p = q * sqrt(q), Q = sqrt(q) * (c2g * s * s + ll / q - Lam);
    double c = cos(th), sn = sin(th);
    return sg * c * c / p + (Q / sg) * sn * sn;
}

static int radial_count(int l, double Lam, int par)
{
    double ll = l * (l + 1.0), mx = 0;
    for (int i = 0; i <= 64; i++) {
        double s = s0g * i / 64.0, q = 1 + s * s;
        double v = fabs(sqrt(q) * (c2g * s * s + ll / q - Lam)) * q * sqrt(q);
        if (v > mx) mx = v;
    }
    double sg = sqrt(mx) + 1.0, rate = sg + mx / sg;
    long nst = (long)ceil(4.0 * s0g * rate * 2.5) + 400;
    double h = s0g / nst, th = par ? 0.0 : M_PI / 2, s = 0;
    for (long i = 0; i < nst; i++) {
        double k1 = rhs(s, th, sg, ll, Lam);
        double k2 = rhs(s + h / 2, th + h / 2 * k1, sg, ll, Lam);
        double k3 = rhs(s + h / 2, th + h / 2 * k2, sg, ll, Lam);
        double k4 = rhs(s + h, th + h * k3, sg, ll, Lam);
        th += h / 6 * (k1 + 2 * k2 + 2 * k3 + k4);
        s += h;
    }
    int c = (int)floor(th / M_PI);
    return c < 0 ? 0 : c;
}

int main(int argc, char **argv)
{
    if (argc < 3) return 2;
    fesetround(FE_TONEAREST);
    double g = atof(argv[1]), k = atof(argv[2]), lam = k * k;

    fesetround(FE_DOWNWARD);
    double pi2_dn = pi_lo * pi_lo;
    fesetround(FE_UPWARD);
    two_over_pi2_up = 2.0 / pi2_dn;

    fesetround(FE_TONEAREST);
    vstep = 1.0 / 2048.0;
    for (int i = 0; i <= NV; i++) {
        double v = i * vstep, cv = cos(v), sv = sin(v);
        cos2hi[i] = cos2lo[i] = cv * cv;
        sin2hi[i] = sin2lo[i] = sv * sv;
    }
    fesetround(FE_UPWARD);
    for (int i = 0; i <= NV; i++) {
        cos2hi[i] = cos2hi[i] * (1.0 + 2.0e-15) + 1e-300;
        sin2hi[i] = sin2hi[i] * (1.0 + 2.0e-15) + 1e-300;
    }
    cos2hi[0] = 1.0; sin2hi[NV] = 1.0;
    fesetround(FE_DOWNWARD);
    for (int i = 0; i <= NV; i++) {
        cos2lo[i] *= (1.0 - 2.0e-15); if (cos2lo[i] < 0) cos2lo[i] = 0;
        sin2lo[i] *= (1.0 - 2.0e-15); if (sin2lo[i] < 0) sin2lo[i] = 0;
    }
    sin2lo[0] = 0.0;

    fesetround(FE_DOWNWARD);
    double r_lo = sqrt(sqrt(g));
    fesetround(FE_UPWARD);
    double a_up = 1.0 / r_lo, c_up = g / r_lo;
    double f2_up = a_up * a_up + (-c_up) * c_up, f_up = sqrt(f2_up);
    fesetround(FE_DOWNWARD);
    double f2_dn = a_up * a_up + (-c_up) * c_up, f_dn = sqrt(f2_dn);
    fesetround(FE_UPWARD);
    double s0_up = c_up / f_dn, hs = s0_up / NS;
    for (int i = 0; i <= NS; i++) sgrid[i] = hs * i;
    if (sgrid[NS] < s0_up) sgrid[NS] = s0_up;
    fesetround(FE_DOWNWARD);
    for (int i = 0; i <= NS; i++) qdn[i] = 1.0 + sgrid[i] * sgrid[i];

    fesetround(FE_TONEAREST);
    double a = pow(g, -0.25), cc = g * a, ec = sqrt(1 - g * g), f = ec * a;
    s0g = cc / f; c2g = f * f * lam;
    double W = lam * lam / 64.0;

    fesetround(FE_UPWARD);
    c2hi = f2_up * (k * k); fwp_up = f_up * k;
    fesetround(FE_DOWNWARD);
    c2lo = f2_dn * (k * k); fwp_dn = f_dn * k;

    int lmax = (int)floor(a_up * k) + 1;
    long long N_tot = 0, B_tot = 0;
    long v_even = 0, v_odd = 0, v_pair = 0, v_right = 0, v_sec = 0, rows_checked = 0;

    for (int l = 0; l <= lmax; l++) {
        /* 1. Exact eigenvalues for sector l in FE_TONEAREST */
        fesetround(FE_TONEAREST);
        int nmax = (int)((a * k - l) / 2) + 24;
        int M = nmax;
        double *bb = malloc(sizeof(double) * (2 * nmax + 8));
        double *d = malloc(sizeof(double) * M), *e = malloc(sizeof(double) * M);
        double al = l + 1.0;
        bb[0] = 0;
        for (int n = 1; n < 2 * nmax + 8; n++)
            bb[n] = sqrt(n * (n + 2 * al - 1) / (4 * (n + al) * (n + al - 1)));
        double vmax_e = fmax(c2g * s0g * s0g + l * (l + 1.0) / (1 + s0g * s0g), l * (l + 1.0));
        int cap_rows = 2 * M + 4;
        int *C_row = calloc(cap_rows, sizeof(int));
        int max_row = -1;
        long long N_sec = 0;

        for (int par = 0; par < 2; par++) {
            for (int i = 0; i < M; i++) {
                int id = par + 2 * i;
                double L = id + l;
                d[i] = L * (L + 2.0) - c2g * (bb[id + 1] * bb[id + 1] + bb[id] * bb[id]);
                e[i] = -c2g * bb[id + 1] * bb[id + 2];
            }
            double glo = 1e300, ghi = -1e300;
            for (int i = 0; i < M; i++) {
                double r = (i > 0 ? fabs(e[i - 1]) : 0) + (i < M - 1 ? fabs(e[i]) : 0);
                glo = fmin(glo, d[i] - r); ghi = fmax(ghi, d[i] + r);
            }
            int ncap = sturm(d, e, M, vmax_e + 4.0);
            if (ncap > M - 8) ncap = M - 8;
            for (int j = 0; j < ncap; j++) {
                double lo = glo, hi = ghi;
                for (int it = 0; it < 80; it++) {
                    double md = 0.5 * (lo + hi);
                    if (sturm(d, e, M, md) <= j) lo = md; else hi = md;
                }
                double Lam = 0.5 * (lo + hi);
                int n = 2 * j + par;
                int C = radial_count(l, Lam, par);
                if (n < cap_rows) C_row[n] = C;
                if (n > max_row) max_row = n;
                N_sec += C;
                rows_checked++;
            }
        }

        /* 2. Outward-rounded lifted-Prufer certifier bound for sector l */
        fesetround(FE_UPWARD);
        double mu = l + 0.5;
        mu2 = mu * mu;
        if (mu < fwp_up) {
            fesetround(FE_DOWNWARD);
            double ratio_dn = mu2 / c2hi;
            fesetround(FE_UPWARD);
            double vm2_up = 1.0 + (-ratio_dn);
            if (vm2_up > 1.0) vm2_up = 1.0; if (vm2_up < 0.0) vm2_up = 0.0;
            vmax_up = sqrt(vm2_up); vmax4_up = vm2_up * vm2_up;
            double ratio_up = mu2 / c2lo;
            fesetround(FE_DOWNWARD);
            double vm2_dn = 1.0 - ratio_up; if (vm2_dn < 0.0) vm2_dn = 0.0;
            vmax4_dn = vm2_dn * vm2_dn;
            fesetround(FE_UPWARD);
        } else {
            vmax_up = vmax4_up = vmax4_dn = 1.0;
        }
        double fm_up = fwp_up + (-mu), tstar_dn;
        if (fm_up > 0.0) {
            double fm2_up = fm_up * fm_up;
            fesetround(FE_DOWNWARD); tstar_dn = mu2 - fm2_up;
        } else tstar_dn = mu2;
        fesetround(FE_UPWARD);

        long long B_sec = 0;
        if (Y_up(tstar_dn) <= 0.5) {
            if (N_sec > 0) v_sec++;
        } else {
            fesetround(FE_DOWNWARD); double tbot = mu2 - c2hi; fesetround(FE_UPWARD);
            if (tstar_dn > tbot) tbot = tstar_dn;
            double s_join_up = (mu < fwp_up) ? I_up(mu2) : 0.0;
            double hint = mu2 + 1.0, lohint = tbot, prev_t = tbot, dt_est = -1.0;
            int n = 0;
            for (; (double)n < s_join_up; n += 2) {
                double x = (double)(n + 1);
                double tl = t_lower(x, tbot, &lohint, &hint);
                double t_hi_br = hint;
                double yx = Y_up(tl);
                if (n > 0) { fesetround(FE_UPWARD); dt_est = tl + (-prev_t); }
                prev_t = tl;

                int even_zero = 0;
                if (yx <= 0.5) {
                    fesetround(FE_DOWNWARD); double n_lo = (double)n - two_over_pi2_up; fesetround(FE_UPWARD);
                    double yn_lo;
                    if (n_lo <= 0.0) yn_lo = Y_up(tstar_dn);
                    else { double lo2 = tbot, hi2 = t_hi_br; yn_lo = Y_up(t_lower(n_lo, tbot, &lo2, &hi2)); }
                    if (yn_lo <= 0.5) even_zero = 1;
                }
                long long be_cap = even_zero ? 0 : (ceil_m1_nonneg(yx + (0.5 + two_over_pi2_up)) >= 1 ? ceil_m1_nonneg(yx + (0.5 + two_over_pi2_up)) : 1);
                long long bo_cap;
                if ((double)(n + 1) >= s_join_up) {
                    double lo_r = lohint, hi_r = hint;
                    bo_cap = ceil_m1_nonneg(Y_up(t_lower(x + 1.0, tbot, &lo_r, &hi_r)) + 0.5);
                } else {
                    bo_cap = ceil_m1_nonneg(yx + 0.5);
                }
                long long be = be_cap, bo = bo_cap;
                double zc = cert_left_z(x, t_hi_br, dt_est);
                if (zc < 1.0) {
                    long long be_th = even_zero ? 0 : ceil_m1_nonneg(yx + (0.5 + 0.5 * zc));
                    if (be_th < be) be = be_th;
                    long long bo_th = ceil_m1_nonneg(yx + 0.5 * zc);
                    if (bo_th < bo) bo = bo_th;
                }
                int ce = (n < cap_rows) ? C_row[n] : 0;
                int co = (n + 1 < cap_rows) ? C_row[n + 1] : 0;
                if (ce > be) v_even++;
                if (co > bo) v_odd++;
                if (ce + co > be + bo) v_pair++;
                B_sec += be + bo;
            }
            for (;; n++) {
                double tl = t_lower((double)(n + 1), tbot, &lohint, &hint);
                double y = Y_up(tl);
                long long br = (y <= 0.5) ? 0 : ceil_m1_nonneg(y + 0.5);
                int cr = (n < cap_rows) ? C_row[n] : 0;
                if (cr > br) v_right++;
                B_sec += br;
                if (y <= 0.5 && n > max_row) break;
                if (y <= 0.5) {
                    /* check remaining exact rows are 0 */
                    for (int r = n + 1; r <= max_row; r++) if (C_row[r] > 0) v_right++;
                    break;
                }
            }
            if (N_sec > B_sec) v_sec++;
        }
        N_tot += (long long)(2 * l + 1) * N_sec;
        B_tot += (long long)(2 * l + 1) * B_sec;
        free(bb); free(d); free(e); free(C_row);
    }

    fesetround(FE_TONEAREST);
    double k3 = k * k * k;
    printf("g=%.4f k=%.1f rows=%ld N=%lld B30=%lld W=%.1f (W-N)/k3=%.5f (W-B30)/k3=%.5f v_even=%ld v_odd=%ld v_pair=%ld v_right=%ld v_sec=%ld\n",
           g, k, rows_checked, N_tot, B_tot, W, (W - N_tot) / k3, (W - B_tot) / k3,
           v_even, v_odd, v_pair, v_right, v_sec);
    return (v_even || v_odd || v_pair || v_right || v_sec) ? 1 : 0;
}
