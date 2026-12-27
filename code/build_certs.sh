#!/usr/bin/env bash
# Deterministic build, zero-FMA audit, -O0 == -O2 invariance check, and seam verification
# for all 9 C99 programs (18 binaries across -O0 and -O2).
#
# Usage:
#   bash code/build_certs.sh <workdir>
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
PAPER_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
WORK="${1:-${PAPER_DIR}/build_work}"
mkdir -p "$WORK"

CFLAGS="-std=c99 -D_XOPEN_SOURCE=700 -mfpmath=sse -msse2 -frounding-math -fno-fast-math -ffp-contract=off -mno-fma -fno-builtin"

cmp_eq() {
    if ! cmp -s "$1" "$2"; then
        echo "ERROR: output mismatch between $1 and $2" >&2
        diff -u "$1" "$2" | head -n 20 >&2 || true
        exit 1
    fi
}

build_and_audit() {
    local name="$1"
    local extra="${2:-}"
    local strict_nolibm="${3:-0}"
    local short="${name#polya_4d_oblate_}"
    for opt in O0 O2; do
        local bin="$WORK/${short}_${opt}"
        local link_lm="-lm"
        if [ "$strict_nolibm" -eq 1 ]; then
            link_lm=""
        fi
        gcc $CFLAGS $extra -"$opt" "$SCRIPT_DIR/${name}.c" -o "$bin" $link_lm
        local fma
        fma=$(objdump -d "$bin" | grep -cE 'vfmadd|vfmsub|vfnmadd|vfnmsub' || true)
        printf "FMA %s_%s: %s\n" "$name" "$opt" "$fma"
        if [ "$fma" -ne 0 ]; then
            echo "ERROR: FMA instruction detected in ${name}_${opt}" >&2
            exit 1
        fi
        if [ "$strict_nolibm" -eq 1 ]; then
            local hwsqrt x87 libm_dyn libm_sym
            hwsqrt=$(objdump -d "$bin" | grep -cE $'\t(sqrtsd|sqrtss)\\b' || true)
            x87=$(objdump -d "$bin" | grep -cE $'\t(fld|fst|fadd|fmul|fdiv|fsub|fchs|fsqrt|fsin|fcos|fptan|fpatan)[a-z]*\\b' || true)
            libm_dyn=$(readelf -d "$bin" | grep -c 'libm\.so' || true)
            libm_sym=$(nm -u "$bin" | grep -cE '\b(sin|cos|tan|asin|acos|atan|atan2|sinh|cosh|tanh|asinh|acosh|atanh|exp|log|log10|pow|cbrt|hypot|sqrt|floor|ceil|fabs)@' || true)
            printf "STRICT %s_%s: hwsqrt=%s x87=%s libm_dyn=%s libm_sym=%s\n" "$name" "$opt" "$hwsqrt" "$x87" "$libm_dyn" "$libm_sym"
            if [ "$hwsqrt" -ne 0 ] || [ "$x87" -ne 0 ] || [ "$libm_dyn" -ne 0 ] || [ "$libm_sym" -ne 0 ]; then
                echo "ERROR: strict zero-libm/hwsqrt/x87 check failed in ${name}_${opt}" >&2
                exit 1
            fi
        fi
    done
}

build_and_audit polya_4d_oblate_pancake_floor_cert "" 0
build_and_audit polya_4d_oblate_pancake_slice_cert "" 0
build_and_audit polya_4d_oblate_thin_tail_cert "" 0
build_and_audit polya_4d_oblate_nearball_tail_cert "" 0
build_and_audit polya_4d_oblate_ball_transfer_cert "" 0
build_and_audit polya_4d_oblate_tail_cert "" 1
build_and_audit polya_4d_oblate_bridge_cert "" 0
build_and_audit polya_4d_oblate_lowk_cert "-fopenmp" 1
build_and_audit polya_4d_oblate_exact_probe "" 0

# 1. Pancake floor: full -O0 == -O2 run
"$WORK/pancake_floor_cert_O0" > "$WORK/pf_O0.json"
"$WORK/pancake_floor_cert_O2" > "$WORK/pf_O2.json"
cmp_eq "$WORK/pf_O0.json" "$WORK/pf_O2.json"
pf_sha=$(sha256sum "$WORK/pf_O0.json" | awk '{print $1}')
printf "pancake_floor -O0 == -O2 SHA-256: %s (match=yes)\n" "$pf_sha"

# 2. Pancake slicing: full regeneration of thin_slice_190.txt and thin_slice_180.txt
"$WORK/pancake_slice_cert_O0" 0.0052631578947369 24 1000 11 79 > "$WORK/ps190_O0.txt"
"$WORK/pancake_slice_cert_O2" 0.0052631578947369 24 1000 11 79 > "$WORK/ps190_O2.txt"
cmp_eq "$WORK/ps190_O0.txt" "$WORK/ps190_O2.txt"
cmp_eq "$WORK/ps190_O0.txt" "$PAPER_DIR/results/thin_slice_190.txt"
ps190_sha=$(sha256sum "$WORK/ps190_O0.txt" | awk '{print $1}')
printf "thin_slice_190 -O0 == -O2 == pinned SHA-256: %s\n" "$ps190_sha"

"$WORK/pancake_slice_cert_O0" 0.0055555555555555558 24 1000 11 72.5 > "$WORK/ps180_O0.txt"
"$WORK/pancake_slice_cert_O2" 0.0055555555555555558 24 1000 11 72.5 > "$WORK/ps180_O2.txt"
cmp_eq "$WORK/ps180_O0.txt" "$WORK/ps180_O2.txt"
cmp_eq "$WORK/ps180_O0.txt" "$PAPER_DIR/results/thin_slice_180.txt"
ps180_sha=$(sha256sum "$WORK/ps180_O0.txt" | awk '{print $1}')
printf "thin_slice_180 -O0 == -O2 == pinned SHA-256: %s\n" "$ps180_sha"

# 3. Thin-pancake asymptotic tail: full regeneration matching pinned SHA-256
"$WORK/thin_tail_cert_O0" > "$WORK/tt_O0.json"
"$WORK/thin_tail_cert_O2" > "$WORK/tt_O2.json"
cmp_eq "$WORK/tt_O0.json" "$WORK/tt_O2.json"
cmp_eq "$WORK/tt_O0.json" "$PAPER_DIR/results/thin_tail_cert.json"
tt_sha=$(sha256sum "$WORK/tt_O0.json" | awk '{print $1}')
printf "thin_tail -O0 == -O2 == pinned SHA-256: %s\n" "$tt_sha"

# 4. Near-ball asymptotic tail (all 4 bands [0.97, 1.0]): full regeneration matching pinned SHA-256
"$WORK/nearball_tail_cert_O0" > "$WORK/nbt_O0.json"
"$WORK/nearball_tail_cert_O2" > "$WORK/nbt_O2.json"
cmp_eq "$WORK/nbt_O0.json" "$WORK/nbt_O2.json"
cmp_eq "$WORK/nbt_O0.json" "$PAPER_DIR/results/nearball_tail_cert.json"
nbt_sha=$(sha256sum "$WORK/nbt_O0.json" | awk '{print $1}')
printf "nearball_tail -O0 == -O2 == pinned SHA-256: %s\n" "$nbt_sha"

# 5. Ball transfer: live -O0 == -O2 spot check (mu_top=20000, h=0.0002)
"$WORK/ball_transfer_cert_O0" 20000 0.0002 > "$WORK/bt_O0.json"
"$WORK/ball_transfer_cert_O2" 20000 0.0002 > "$WORK/bt_O2.json"
cmp_eq "$WORK/bt_O0.json" "$WORK/bt_O2.json"
bt_sha=$(sha256sum "$WORK/bt_O0.json" | awk '{print $1}')
printf "ball_transfer_20k -O0 == -O2 SHA-256: %s\n" "$bt_sha"

# 6. Lifted-Prufer tail spot check on [0.945, 0.970] R0=420: -O0 == -O2
"$WORK/tail_cert_O0" 0.945 0.970 420 12 180 > "$WORK/tail_O0.txt"
"$WORK/tail_cert_O2" 0.945 0.970 420 12 180 > "$WORK/tail_O2.txt"
cmp_eq "$WORK/tail_O0.txt" "$WORK/tail_O2.txt"
tail_sha=$(sha256sum "$WORK/tail_O0.txt" | awk '{print $1}')
printf "tail_945_970 -O0 == -O2 SHA-256: %s\n" "$tail_sha"

# 7. Carlson lifted-Prufer bridge spot check on [0.9675, 0.9700] k in [50, 420]: -O0 == -O2
"$WORK/bridge_cert_O0" cover 0.9675 0.9700 50.0 420.0 1536 > "$WORK/br_O0.txt"
"$WORK/bridge_cert_O2" cover 0.9675 0.9700 50.0 420.0 1536 > "$WORK/br_O2.txt"
cmp_eq "$WORK/br_O0.txt" "$WORK/br_O2.txt"
br_sha=$(sha256sum "$WORK/br_O0.txt" | awk '{print $1}')
printf "bridge_9675_9700 -O0 == -O2 SHA-256: %s\n" "$br_sha"

# 8. Low-k finite-k certifier spot check on [0.80, 0.945] k=20: -O0 == -O2
OMP_NUM_THREADS=1 "$WORK/lowk_cert_O0" cover 0.80 0.945 1e-3 20 1 1 1e-3 1e-7 8 0.2 0.01 > "$WORK/lk_O0.jsonl" 2>/dev/null
OMP_NUM_THREADS=1 "$WORK/lowk_cert_O2" cover 0.80 0.945 1e-3 20 1 1 1e-3 1e-7 8 0.2 0.01 > "$WORK/lk_O2.jsonl" 2>/dev/null
cmp_eq "$WORK/lk_O0.jsonl" "$WORK/lk_O2.jsonl"
lk_sha=$(sha256sum "$WORK/lk_O0.jsonl" | awk '{print $1}')
printf "lowk_80_945_k20 -O0 == -O2 SHA-256: %s\n" "$lk_sha"

# 9. Independent seam, parity, SHA-256, pillar, and Lean table verification
python3 "$SCRIPT_DIR/verify_all_seams.py"
echo "BUILD_CERTS_ALL_PASS"
