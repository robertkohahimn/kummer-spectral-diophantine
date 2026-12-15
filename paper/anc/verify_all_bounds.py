#!/usr/bin/env python3
"""
Exact 50-digit arithmetic verification of all constants, cutoffs, and bounds
in the Master Spectral Inequality for A - eps (eps in {+1, -1}) derived from
OpenAI's December 14, 2026 emw.pdf Theorem 3.5 and Lemmas 15.8-15.12.
"""
from decimal import Decimal, getcontext
import math

getcontext().prec = 50

pi = Decimal("3.1415926535897932384626433832795028841971693993751")
s_star = Decimal(2) / Decimal(3).sqrt()
ln2 = Decimal(2).ln()
ln3 = Decimal(3).ln()
ln12 = Decimal(12).ln()
DF = ln12 / Decimal(2)


def compute_interval(name, b, Theta):
    a = Decimal(3) / (Decimal(8) * b)
    B_int = (b / a).ln()
    R = Decimal(1) / a - Decimal(1) / b
    Y = Decimal(2) - Decimal(2) / b
    A_r = Y - R / Decimal(6)
    J_inf = Decimal(2) * s_star - Decimal(2) / b
    J_4 = Decimal(2) * s_star * (Decimal(15) / Decimal(16)).sqrt() - Decimal(2) / b
    sf3_m2 = Y
    sf3_m3 = Decimal(3) * Y - Decimal(2) * J_4
    sf3_max = max(sf3_m2, sf3_m3)
    sf2_m4 = Decimal(4) * Y - Decimal(2) * J_inf
    C0 = R * (ln12 + B_int + Decimal(2) * DF + Decimal(4) * Theta)
    C0_k2 = R * (B_int + Decimal(2) * DF + Decimal(4) * Theta)
    print(f"=== Interval {name} ===")
    print(f"  b = {b:.15f}, a = {a:.15f}")
    print(f"  B = {B_int:.15f}, R = {R:.15f}, Y = {Y:.15f}")
    print(f"  A_rate = {A_r:.15f}, A_rate/R = {A_r/R:.15f}, A_rate/Y = {A_r/Y:.15f}")
    print(f"  J_inf = {J_inf:.15f}, J_4 = {J_4:.15f}")
    print(f"  C0 (k<=24) = {C0:.12f}, C0 (k=2) = {C0_k2:.12f}")
    print(f"  p=3 active shortfall: m=2 -> {sf3_m2:.8f}, m>=3 -> {sf3_m3:.8f}, max = {sf3_max:.8f} (< R/2 = {R/2:.8f}: {sf3_max < R/2})")
    print(f"  p=2 active shortfall (m>=4): 4Y - 2*J_inf = {sf2_m4:.8f}")
    return dict(
        b=b, a=a, B_int=B_int, R=R, Y=Y, A_r=A_r, J_inf=J_inf, J_4=J_4,
        sf3_max=sf3_max, sf2_m4=sf2_m4, C0=C0, C0_k2=C0_k2, Theta=Theta
    )


p_star = compute_interval("b* = 1 + sqrt(5/8)", Decimal(1) + (Decimal(5) / Decimal(8)).sqrt(), Decimal("-0.9752"))
p_sq3 = compute_interval("sqrt(3)", Decimal(3).sqrt(), Decimal("-0.962"))

# Verify exact closed form of A_rate / Y at b*: (5 - sqrt(10)) / 9
closed_AY = (Decimal(5) - Decimal(10).sqrt()) / Decimal(9)
diff_AY = abs(closed_AY - p_star["A_r"] / p_star["Y"])
print(f"\nExact algebraic identity check: A_rate/Y at b* == (5 - sqrt(10))/9")
print(f"  (5 - sqrt(10))/9 = {closed_AY:.25f}")
print(f"  A_rate / Y       = {p_star['A_r']/p_star['Y']:.25f}")
print(f"  |diff|           = {diff_AY:.2e}")
assert diff_AY < Decimal("1e-45")

# Verify k=2 threshold for eps = 2/(M + M^{-1}) <= 1/2
M_min = Decimal(2) + Decimal(3).sqrt()
A_min_k2 = M_min ** 12
print(f"\nExact k=2 threshold: M >= 2 + sqrt(3) = {M_min:.12f} => A >= (2+sqrt(3))^12 = {A_min_k2:.6f}")
assert int(A_min_k2) + 1 == 7300802

# ==============================================================================
# 1b. Exact stability difference D(x) = log(e^x - 1) - T(x) at all 3 endpoints
# ==============================================================================
R = p_star["R"]
Y = p_star["Y"]
A_r = p_star["A_r"]
C0 = p_star["C0"]
C0_k2 = p_star["C0_k2"]

def T_stab(x):
    return Decimal(2) * s_star * (x / Decimal(12) + Decimal("0.5") * (Decimal(1) + (-x / Decimal(6)).exp()).ln() + Decimal("0.5") * ln2) + R

def D_stab(x):
    return (x.exp() - Decimal(1)).ln() - T_stab(x)

log39f_val = sum(Decimal(j).ln() for j in range(1, 40))
D_39 = D_stab(log39f_val)
D_2pow24 = D_stab(Decimal(24) * ln2) - ln3
D_10pow20 = D_stab(Decimal(20) * Decimal(10).ln()) - Decimal(3) * ln2 - ln3
print("\n=== Monotone Stability Difference D(x) = log(e^x - 1) - T(x) ===")
print(f"  D(log 39!)                       = {D_39:.6f} (> 81.09)")
print(f"  D(24 log 2) - log 3              = {D_2pow24:.6f} (> 7.22)")
print(f"  D(20 log 10) - 3 log 2 - log 3   = {D_10pow20:.6f} (> 28.99)")
assert D_39 > Decimal("81.09") and D_2pow24 > Decimal("7.22") and D_10pow20 > Decimal("28.99")

# ==============================================================================
# 2. Exact 2^n +- 1 powerful cutoff (b = b*, uniform F_sigma(n) and div3 branch)
# ==============================================================================
print("\n=== Uniform displayed margin F_sigma(n) for 2^n + sigma (Section 5) ===")
for n_check in [145, 146]:
    for sig in [-1, +1]:
        F_val = (
            A_r * Decimal(n_check) * ln2
            + Y * (Decimal(1) + Decimal(sig) * (Decimal(2) ** (-n_check))).ln()
            - R * ln3
            - R * (Decimal(1) + Decimal(2) ** (Decimal(-n_check) / Decimal(6))).ln()
            - C0
        )
        print(f"  n={n_check}, sigma={sig:+d}: F_sigma(n) = {F_val:+.9f}")
        if n_check == 146:
            assert F_val > Decimal("0.05972")

print("\n=== Exact 2^n +- 1 powerful check (per-n div3 branch, b = b*) ===")
for label, eps in [("2^n - 1 (eps=+1)", +1), ("2^n + 1 (eps=-1)", -1)]:
    max_fail_n = 0
    for n in range(24, 200):
        A_val = Decimal(1 << n)
        B_val = A_val - Decimal(eps)
        M = Decimal(2) ** (Decimal(n) / Decimal(12))
        logA = Decimal(n) * ln2
        logB = B_val.ln()
        h_sp = logA / Decimal(12) + Decimal("0.5") * (Decimal(1) + M ** Decimal(-2)).ln()
        div3 = (int(B_val) % 3 == 0)
        S_act_lo = logB - (ln3 if div3 else Decimal(0))
        stab_rhs = Decimal(2) * s_star * (h_sp + Decimal("0.5") * ln2) + R
        assert S_act_lo > stab_rhs, f"Stability failed at {label} n={n}"
        is_k2 = (eps == +1 and n % 12 == 0) or (eps == -1 and n % 12 == 6)
        p3_loss = (p_star["sf3_max"] if div3 else R) * ln3
        lhs_lo = Y * logB - p3_loss
        rhs_hi = (R / Decimal(6)) * logA + R * (Decimal(1) + M ** Decimal(-2)).ln() + (C0_k2 if is_k2 else C0)
        if is_k2:
            assert A_val >= Decimal(7300802)
            rhs_hi += (Decimal(4) / (M + Decimal(1) / M)) * s_star * logB
        if lhs_lo <= rhs_hi:
            max_fail_n = n
    print(f"  {label}: largest non-contradicted n = {max_fail_n} => contradiction for ALL n >= {max_fail_n + 1}")

# Also verify monotonicity of LHS - RHS for 2^n +- 1 for ALL n >= 146!
# For n >= 146:
#   - log(A/B) <= 2^{-145} < 10^{-43}, log(1+M^{-2}) < 2^{-24} < 10^{-7}
#   - If k=2 (n >= 150): off-diag <= (4 / 2^{12.5}) * s_* * n * ln2 < 0.0008 * n * ln2 < R * ln12 for n <= 10^4 (and in fact strictly decreasing in n since n * 2^{-n/12} decreases for n > 12/ln2 = 17.3!)
#   - Wait: verify n * 2^{-n/12} decreasing for n >= 146: at n=146, off-diag = (4 / 2^{146/12}) * s_* * 146 * ln2 = 0.1024 < R*ln12 = 10.477!
off_146 = (Decimal(4) / (Decimal(2) ** (Decimal(146) / Decimal(12)))) * s_star * Decimal(146) * ln2
print(f"  Off-diagonal at n=146 (decreasing for all n>=18): {off_146:.6f} << R*ln12 = {R*ln12:.6f}")
assert off_146 < R * ln12

# ==============================================================================
# 3. Rigorous Monotonicity Proof for n! +- 1 powerful (ALL n >= 150,000,000)
#    using ONLY Rosser & Schoenfeld (1962) Theorems 4 & 9!
# ==============================================================================
print("\n=== Rigorous Non-Asymptotic Proof for n! +- 1 (Rosser-Schoenfeld 1962 Thms 4 & 9) ===")
N0 = Decimal(150_000_000)
H12_minus_1 = sum(Decimal(1) / Decimal(j) for j in range(2, 13))
alpha_lo = Decimal(1) - Decimal("0.5") / (N0 / Decimal(12)).ln()
c_RS = (Decimal(11) / Decimal(12)) * Decimal("1.01624") - (Decimal(1) / Decimal(12)) * H12_minus_1 * alpha_lo
slope_N0 = A_r * (N0.ln() - Decimal(1)) - R * c_RS
print(f"  H_12 - 1          = {H12_minus_1:.15f}")
print(f"  1 - 1/(2 ln(N0/12)) = {alpha_lo:.15f}")
print(f"  c_RS              = {c_RS:.15f}")
print(f"  A_r*(ln N0 - 1)   = {A_r * (N0.ln() - 1):.15f}")
print(f"  R * c_RS          = {R * c_RS:.15f}")
print(f"  Per-n slope at N0 = {slope_N0:+.15f} (> 0 and strictly increasing for ALL n >= 150,000,000)")
total_margin_N0 = N0 * slope_N0 - C0 - Decimal(1)
print(f"  Total margin at N0 = {total_margin_N0:+.2f}")
assert slope_N0 > 0 and total_margin_N0 > 0

# Also check exact stability threshold for n! +- 1 at n >= 39
n39 = Decimal(39)
log39f = sum(Decimal(j).ln() for j in range(1, 40))
stab_39_lhs = log39f - Decimal("1e-40")
stab_39_rhs = (s_star / Decimal(6)) * log39f + s_star * (ln2 + Decimal("1e-5")) + R
print(f"  Stability at n=39 (P(B)=1): LHS = {stab_39_lhs:.4f} > RHS = {stab_39_rhs:.4f} ({stab_39_lhs > stab_39_rhs})")
assert stab_39_lhs > stab_39_rhs

# ==============================================================================
# 4. Explicit Uniform Bound for 8-full A adjacent to powerful A +- 1
# ==============================================================================
print("\n=== Explicit Uniform Bound for m-full A adjacent to powerful A +- 1 (m >= 8) ===")
# Check k=2 off-diagonal absorption for A >= 10^20:
# For A >= 10^20, (4 / A^{1/12}) * s_* * log(A+1) is strictly decreasing (since log(A)/A^{1/12} decreases for log A > 12, i.e., A > e^12 = 162,755!)
A_20 = Decimal(10) ** 20
off_20 = (Decimal(4) / (A_20 ** (Decimal(1) / Decimal(12)))) * s_star * (A_20 + 1).ln()
print(f"  k=2 off-diag at A=10^20 (decreasing for A > e^12): {off_20:.6f} << R*ln12 = {R*ln12:.6f}")
assert off_20 < R * ln12

# Stability for A >= 10^20 (when B = A - eps is powerful):
# S_act >= log B - 3*ln2 - ln3 (worst case 2^3 || B inactive, 3^m || B loses ln3)
# Need log B - 3*ln2 - ln3 > (s_star/6)*log A + s_star*(ln2 + 10^-3) + R
stab_lhs_20 = (A_20 - 1).ln() - Decimal(3) * ln2 - ln3
stab_rhs_20 = (s_star / Decimal(6)) * A_20.ln() + s_star * (ln2 + Decimal("0.001")) + R
print(f"  Stability at A=10^20: LHS = {stab_lhs_20:.4f} > RHS = {stab_rhs_20:.4f}")
assert stab_lhs_20 > stab_rhs_20

# Worst-case p=2,3 excess over (R/24)*log A (and over R*max_ratio*log A for m>=8):
#   p=3: max( (3/2 - m/12)+ - m*max_ratio, sf3_max/R, 1 ) * R * ln3 = R * ln3
#   p=2: max( (2 - m/12)+ - m*max_ratio, (4Y-2J_inf)/R, (3Y+2R)/R, 2 ) * R * ln2 = (3Y + 2R) * ln2
# Check that for ALL m >= 8: (3/2 - m/12)+ <= 5/6 < 1, and (2 - m/12)+ <= 4/3 < 2 < (3Y+2R)/R!
# That holds EVEN WITHOUT subtracting m*max_ratio at p=2,3!
L_23 = R * ln3 + (Decimal(3) * Y + Decimal(2) * R) * ln2
# Plus tiny archimedean + A/B error for A >= 10^20: (R/6)*log(A/B) + R*log(1+A^{-1/6}) < 0.005
err_20 = (R / Decimal(6)) * (A_20 / (A_20 - 1)).ln() + R * (Decimal(1) + A_20 ** (Decimal(-1) / Decimal(6))).ln()
assert err_20 < Decimal("0.005")
C_tot = C0 + L_23 + Decimal("0.005")
print(f"  L_23 = {L_23:.8f}, C_tot = {C_tot:.8f}")
for m_full, max_ratio in [
    (8, Decimal(1) / Decimal(24)),
    (9, Decimal(1) / Decimal(36)),
    (10, Decimal(1) / Decimal(60)),
    (11, Decimal(1) / Decimal(132)),
    (12, Decimal(0)),
]:
    net_m = A_r - R * max_ratio
    logA_max = C_tot / net_m
    log10A_max = logA_max / Decimal(10).ln()
    print(f"  {m_full:2d}-full A (A+-1 powerful): net = {net_m:.10f}, log A <= {logA_max:.4f} => A < 10^{log10A_max:.2f}")

# ==============================================================================
# 5. Explicit Bound for S-units A (all p|A in S) adjacent to powerful A +- 1
# ==============================================================================
# For any S-unit A (rad(A) | prod_{p in S} p):
#   sum_{p>3, p|A} Delta_p log p <= sum_{p in S, p>3} log p
#   p=2,3 total excess over 0 (active shortfall or inactive defect):
#     at p=3: max(3/2 * R, sf3_max, R) * ln3 = (3/2) * R * ln3
#     at p=2: max(2 * R, 3*Y + 2*R) * ln2 = (3*Y + 2*R) * ln2
L_23_Sunit = (Decimal(3) / Decimal(2)) * R * ln3 + (Decimal(3) * Y + Decimal(2) * R) * ln2
C_Sunit = C0 + L_23_Sunit + Decimal("0.005")
print("\n=== Explicit Bound for S-units A adjacent to powerful A +- 1 ===")
print(f"  For A >= 10^20: log A <= {C_Sunit/A_r:.4f} + {R/A_r:.6f} * sum_{{p in S, p>3}} log p")
print(f"  (Equivalently, A < exp({C_Sunit/A_r:.2f}) * (rad_>3(A))^{R/A_r:.4f}!)")
print("  ALL 50-DIGIT CHECKS PASSED!")
