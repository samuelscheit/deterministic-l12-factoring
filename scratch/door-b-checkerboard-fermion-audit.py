"""
Quantify the exact finite-lambda impact of our verified d=1 Multi-Fermion NS Super-VOA
vs 1-Boson Heisenberg VOA on the S = 2n Checkerboard K_{A,A} factoring network
(including exact piece-enumeration overhead R_act * log2(pieces) / S and VE e0(g)).
"""

import math


def audit_checkerboard():
    print("=== CHECKERBOARD K_{A,A} (S=2n) FINITE-lambda IMPACT: d-FERMION NS VOA (d=1) vs 1-BOSON VOA ===")
    # Verified exact values from door-b-fermion-voa-exact.py
    rows = [
        # (lam, rho_1b, pcs_1b, rho_f, pcs_f, d_f)
        (8,   1.00101,   69, 0.80872,  11,  8),
        (16,  0.88811,  177, 0.79128,  17, 16),
        (24,  0.84050,  325, 0.76048,  17, 32),
        (32,  0.81422,  513, 0.74988,  27, 32),
        (48,  0.78790, 1013, 0.74085, 107, 16),
        (64,  0.77263, 1669, 0.73208,  91, 32),
        (96,  0.75552, 3445, 0.72523, 193, 32),
        (128, 0.74614, 5837, 0.72151, 223, 48),
    ]
    print("\n1-level effective contraction factor f_eff = rho*(g-1)/(g+1) + 1/(g+1) + piece_ovh/S at g=16:")
    g = 16
    # On g x g checkerboard: A = g^2/2, R_act = g^2(g-1)^2/8, S = A^2 * lam = (g^4/4)*lam
    # piece_ovh / S = ((g-1)^2 / (2*g^2)) * (log2(pcs) / lam)
    print("  lam | 1-Boson rho (pcs) | Fermion rho (pcs, d) | 1-lvl exp/n (1B vs Ferm, e0=0.50) | 2-lvl exp/n (1B vs Ferm, e0=0.50)")
    for lam, r1, p1, rf, pf, df in rows:
        ov1 = ((g - 1) ** 2 / (2 * g * g)) * (math.log2(p1) / lam)
        ovf = ((g - 1) ** 2 / (2 * g * g)) * (math.log2(pf) / lam)
        f1 = (r1 * (g - 1) + 1) / (g + 1)
        ff = (rf * (g - 1) + 1) / (g + 1)
        # 1-level exponent on S = 2n with ideal e0 = 0.50: 2 * (0.50 * f + ov) = f + 2*ov
        e1_1b = f1 + 2 * ov1
        e1_f = ff + 2 * ovf
        # 2-level exponent on S = 2n with ideal e0 = 0.50: 2 * (0.50 * f^2 + ov*(1+f)) = f^2 + 2*ov*(1+f)
        e2_1b = f1 * f1 + 2 * ov1 * (1 + f1)
        e2_f = ff * ff + 2 * ovf * (1 + ff)
        print(
            f"  {lam:3d} | {r1:.5f} ({p1:5d})   | {rf:.5f} ({pf:4d}, d={df:2d}) | "
            f"{e1_1b:.4f}n vs {e1_f:.4f}n              | {e2_1b:.4f}n vs {e2_f:.4f}n"
        )
    print("\nNote: With ideal e0 = 4/9 (FMM) and 2 levels at asymptotic rho = 1/sqrt(2):")
    print(f"  2-level asymptotic exponent = (4/9) * (1/2) * 2n = {4/9:.5f}n < 0.50n!")
    print(f"  With d-Fermion NS at lam=64b (g=16, e0=4/9): {(8/9)*(0.73208*15/17+1/17)**2 + 2*((15**2/(2*256))*(math.log2(91)/64))*(1+0.705):.4f}n")
    print(f"  With d-Fermion NS at lam=128b (g=24, e0=4/9): {(8/9)*(0.72151*23/25+1/25)**2 + 2*((23**2/(2*576))*(math.log2(223)/128))*(1+0.704):.4f}n")
    print(f"  With 1-Boson VOA at lam=128b (g=24, e0=4/9):  {(8/9)*(0.74614*23/25+1/25)**2 + 2*((23**2/(2*576))*(math.log2(5837)/128))*(1+0.726):.4f}n")


if __name__ == "__main__":
    audit_checkerboard()
