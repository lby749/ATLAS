"""
Symbolic & Analytic Verification Companion for Research_Portfolio_v11_Rigorous (Papers 1-7).
Independently verifies all V10 + V11 calculus, trigonometric, matrix-limit, FPC, prior-crossover,
and ODE/Jacobian identities complementing the machine-checked Lean 4.35.0 proofs.
"""
import sympy as sp

def check(name, expr):
    simplified = sp.simplify(expr.rewrite(sp.exp))
    assert simplified == 0, f"FAILED {name}: got {simplified}"
    print(f"[PASS] {name}")

# 1. Paper 2: Exact angular velocity d(phi)/d(alpha) & equiangular d(alpha)/d(phi)
alpha, rho, psi0, phi = sp.symbols("alpha rho psi0 phi", real=True, positive=True)
phi_of_alpha = sp.atan2(alpha * rho * sp.sin(psi0), 1 + alpha * rho * sp.cos(psi0))
dphi_dalpha = sp.trigsimp(sp.diff(phi_of_alpha, alpha))
expected_dphi = rho * sp.sin(psi0) / (1 + 2 * alpha * rho * sp.cos(psi0) + alpha**2 * rho**2)
check("Paper 2 Eq.(3): d/dalpha atan2(alpha*rho*sin(psi0), 1+alpha*rho*cos(psi0))",
      dphi_dalpha - expected_dphi)

alpha_of_phi = sp.sin(phi) / (rho * sp.sin(psi0 - phi))
dalpha_dphi = sp.trigsimp(sp.diff(alpha_of_phi, phi))
expected_dalpha = sp.sin(psi0) / (rho * sp.sin(psi0 - phi)**2)
check("Paper 2 Eq.(4a): d(alpha)/d(phi) = sin(psi0)/(rho*sin^2(psi0-phi))",
      dalpha_dphi - expected_dalpha)

jac_prod = sp.trigsimp(expected_dphi.subs(alpha, alpha_of_phi) * expected_dalpha)
check("Paper 2 Eq.(4b): Unit-speed equiangular Jacobian (dphi/dalpha)*(dalpha/dphi) == 1",
      jac_prod - 1)

# 2. Paper 5: Strong-protection matrix inversion limit beta -> oo for G(beta) = beta * u u^T + I
beta = sp.symbols("beta", positive=True)
u1, u2, k1, k2 = sp.symbols("u1 u2 k1 k2", real=True)
# Normalize u = (u1, u2) with u1^2 + u2^2 = 1 -> rank-1 Sherman-Morrison exact inverse
u_vec = sp.Matrix([u1, u2])
norm2 = u1**2 + u2**2
G_mat = sp.eye(2) + beta * (u_vec * u_vec.T) / norm2
G_inv = sp.simplify(G_mat.inv())
G_inv_lim = G_inv.applyfunc(lambda e: sp.limit(e, beta, sp.oo))
P_perp = sp.eye(2) - (u_vec * u_vec.T) / norm2
check("Paper 5 Eq.(4): lim_{beta->oo} (I + beta * u u^T / ||u||^2)^(-1) == P_perp",
      sp.simplify(G_inv_lim - P_perp).norm())

# Check surviving key norm limit ||dW*||_F / ||d_t||_2 = 1 / ||P_perp k_t||_2
k_vec = sp.Matrix([k1, k2])
M_beta = (k_vec.T * G_inv * k_vec)[0, 0]
q_beta = (G_inv * k_vec) / M_beta
q_norm2_lim = sp.factor(sp.limit(sp.simplify((q_beta.T * q_beta)[0, 0]), beta, sp.oo))
pperp_k_norm2 = sp.factor(sp.simplify(((P_perp * k_vec).T * (P_perp * k_vec))[0, 0]))
check("Paper 5 Eq.(4b): lim_{beta->oo} ||q(beta)||_2^2 == 1 / ||P_perp k_t||_2^2",
      sp.simplify(q_norm2_lim * pperp_k_norm2 - 1))

# 3. Paper 6: Exact DEFF derivative vanishing uniquely at Neyman p* = sqrt(rho)/(1+sqrt(rho))
p, s = sp.symbols("p s", positive=True)
rho_s = s**2
DEFF = (1 / (2 * (1 + rho_s))) * (1 / (1 - p) + rho_s / p)
dDEFF_dp = sp.factor(sp.diff(DEFF, p))
p_star = s / (1 + s)
check("Paper 6 Prop.3: d(DEFF)/dp |_{p = s/(1+s)} == 0", dDEFF_dp.subs(p, p_star))
check("Paper 6 Prop.3: DEFF(p*, s^2) == (1+s)^2 / (2(1+s^2))",
      DEFF.subs(p, p_star) - (1 + s)**2 / (2 * (1 + s**2)))

# 4. Paper 7: Exact calculus derivative of tanh and Hadamard bilinear head
z, R, u_c, w_f, f = sp.symbols("z R u_c w_f f", real=True)
check("Paper 7 Thm.3a: d/dz tanh(z) == 4 / (exp(z) + exp(-z))^2",
      sp.diff(sp.tanh(z), z) - 4 / (sp.exp(z) + sp.exp(-z))**2)
u_add = sp.tanh(R * u_c + w_f * f)
check("Paper 7 Thm.3b: d(u_add)/df == sech^2(R u_c + w_f f) * w_f",
      sp.diff(u_add, f) - sp.sech(R * u_c + w_f * f)**2 * w_f)
sigma_z = 1 / (1 + sp.exp(-R * u_c))
u_bil = sigma_z * (w_f * f)
check("Paper 7 Thm.3c: d(u_bil)/df == sigma(R u_c) * w_f",
      sp.diff(u_bil, f) - sigma_z * w_f)
check("Paper 7 Thm.3d (Rigor Catch): lim_{R->oo} sigma(-R * |u_c|) == 0 for negative context",
      sp.limit(1 / (1 + sp.exp(R * sp.Symbol("u_pos", positive=True))), R, sp.oo))

# 5. Paper 8 (AMR): Continuous complex-exponential Heisenberg-Weyl gauge transport
I = sp.I
om, phi0, n_sym, tp = sp.symbols("omega phi0 n tp", real=True)
tau = sp.Symbol("tau", integer=True)
U_ph = sp.exp(I * om)
Z_n = sp.exp(I * (om * (n_sym + tau) + phi0))
check("Paper 8 Eq.(6): conj(exp(i*om))^tau * exp(i*(om*(n+tau)+phi0)) == exp(i*(om*n+phi0))",
      sp.conjugate(U_ph)**tau * Z_n - sp.exp(I * (om * n_sym + phi0)))

# 6. Paper 9 (RFFI): Geometric-connection STFT integer-bin hop phase cancellation
H_hop, K_fft = sp.symbols("H K", real=True, positive=True)
c_idx, k_sh, t_fr = sp.symbols("c k t", integer=True)
w_hop = sp.exp(I * 2 * sp.pi * H_hop / K_fft)
lhs_giq = (w_hop**(k_sh * t_fr))**2 * sp.conjugate(w_hop)**(2 * (c_idx + k_sh) * t_fr)
rhs_giq = sp.conjugate(w_hop)**(2 * c_idx * t_fr)
check("Paper 9 Eq.(7): STFT hop phase exp(i*4*pi*(H/K)*k*t) cancels geometric connection at c'=c+k",
      lhs_giq - rhs_giq)

# 7. Paper 10 (Multi-Ref F1): Quadratic minimum at t = sqrt(x)/(sqrt(x)+sqrt(y)) and scanline_126007
x_pos, y_pos, t_var = sp.symbols("x y t", positive=True)
g_t = x_pos / t_var + y_pos / (1 - t_var)
t_opt = sp.sqrt(x_pos) / (sp.sqrt(x_pos) + sp.sqrt(y_pos))
check("Paper 10 Sec.1: d/dt (x/t + y/(1-t)) |_{t=sqrt(x)/(sqrt(x)+sqrt(y))} == 0",
      sp.diff(g_t, t_var).subs(t_var, t_opt))
check("Paper 10 Sec.1: min_{0<t<1} (x/t + y/(1-t)) == (sqrt(x) + sqrt(y))^2",
      g_t.subs(t_var, t_opt) - (sp.sqrt(x_pos) + sp.sqrt(y_pos))**2)

# 8. Paper 11B (Astro Multi-Band Aliasing): Exact additional-observation discrepancy & blind-phase det
A_amp, f_freq, m_int, t_obs, tau_b, ph = sp.symbols("A f m t tau_b phi", real=True)
s_true = A_amp * sp.cos(2 * sp.pi * f_freq * t_obs + ph)
s_alias = A_amp * sp.cos(2 * sp.pi * (f_freq + m_int) * t_obs + ph - 2 * sp.pi * m_int * tau_b)
expected_diff = -2 * A_amp * sp.sin(sp.pi * m_int * (t_obs - tau_b)) * sp.sin(
    2 * sp.pi * f_freq * t_obs + ph + sp.pi * m_int * (t_obs - tau_b)
)
check("Paper 11B Eq.(1): cos(2pi(f+m)t + phi - 2pi*m*tau_b) - cos(2pi*f*t + phi) == -2 sin[pi*m(t-tau_b)] sin[2pi*f*t+phi+pi*m(t-tau_b)]",
      (s_alias - s_true) - expected_diff)

t1, t2 = sp.symbols("t1 t2", real=True)
th1 = 2 * sp.pi * f_freq * t1 + sp.pi * m_int * (t1 - tau_b)
th2 = 2 * sp.pi * f_freq * t2 + sp.pi * m_int * (t2 - tau_b)
det_2x2 = sp.sin(th1) * sp.cos(th2) - sp.cos(th1) * sp.sin(th2)
check("Paper 11B Sec.2: 2-obs blind-phase determinant sin(th1)cos(th2)-cos(th1)sin(th2) == -sin(pi*(2f+m)*(t2-t1))",
      det_2x2 + sp.sin(sp.pi * (2 * f_freq + m_int) * (t2 - t1)))

# 9. V11 Upgrades across Papers 1-7
# 9a. Paper 2 V11: Regularized RMSNorm scale-invariance residual & radial derivative
x_norm, eps_r, gamma_w = sp.symbols("x_norm eps_r gamma_w", positive=True)
rmsnorm_1d = gamma_w * x_norm / sp.sqrt(x_norm**2 + eps_r)
check("Paper 2 V11: lim_{eps_r->0+} gamma*x/sqrt(x^2+eps_r) == gamma for x > 0",
      sp.limit(rmsnorm_1d, eps_r, 0, "+") - gamma_w)
check("Paper 2 V11: d/dx [x/sqrt(x^2+eps_r)] == eps_r / (x^2+eps_r)^(3/2)",
      sp.diff(x_norm / sp.sqrt(x_norm**2 + eps_r), x_norm) - eps_r / (x_norm**2 + eps_r)**sp.Rational(3, 2))

# 9b. Paper 3 V11: Exact alternating leaky-integrator recurrence closed form
lam = sp.Symbol("lam", positive=True)
t_int = sp.Symbol("t_int", integer=True, nonnegative=True)
s_t_closed = ((-1)**t_int + lam**(t_int + 1)) / (1 + lam)
s_tm1_closed = ((-1)**(t_int - 1) + lam**t_int) / (1 + lam)
check("Paper 3 V11: s_t = ((-1)^t + lam^(t+1))/(1+lam) satisfies s_t - lam*s_{t-1} - (-1)^t == 0",
      sp.simplify(s_t_closed - lam * s_tm1_closed - (-1)**t_int))

# 9c. Paper 4 V11: Exact CAST prior-shift crossover pi_u*
tpr_s, fpr_s, dg_s, dh_s = sp.symbols("tpr fpr dg dh", positive=True)
pi_star = (fpr_s * dh_s) / (tpr_s * dg_s + fpr_s * dh_s)
delta_acc = pi_star * tpr_s * dg_s - (1 - pi_star) * fpr_s * dh_s
check("Paper 4 V11: DeltaAcc(pi_u*) == 0 at exact prior-shift crossover", delta_acc)

# 9d. Paper 5 V11: Softmax exact constant-shift invariance
z1, z2, c_shift = sp.symbols("z1 z2 c_shift", real=True)
sm1 = sp.exp(z1) / (sp.exp(z1) + sp.exp(z2))
sm1_shift = sp.exp(z1 + c_shift) / (sp.exp(z1 + c_shift) + sp.exp(z2 + c_shift))
check("Paper 5 V11: Softmax(z + c*1) == Softmax(z)", sm1_shift - sm1)

# 9e. Paper 6 V11: Equal-stratum FPC amplification & unequal-cost Neyman optimum
f_samp = sp.Symbol("f_samp", positive=True)
s1_sq, s2_sq = sp.symbols("s1_sq s2_sq", positive=True)
var_fpc_p = ((1 / (1 - p) - 2 * f_samp) * s1_sq + (1 / p - 2 * f_samp) * s2_sq)
var_fpc_half = 2 * (1 - f_samp) * (s1_sq + s2_sq)
deff_fpc_exact = sp.simplify(var_fpc_p / var_fpc_half)
deff_inf_expr = (1 / (1 - p) * s1_sq + 1 / p * s2_sq) / (2 * (s1_sq + s2_sq))
deff_fpc_formula = 1 + (deff_inf_expr - 1) / (1 - f_samp)
check("Paper 6 V11: DEFF_FPC(p, rho, f) == 1 + (DEFF_inf - 1)/(1 - f)",
      deff_fpc_exact - deff_fpc_formula)

c1_cost, c2_cost, sig1, sig2 = sp.symbols("c1 c2 sig1 sig2", positive=True)
# Minimize sig1^2/n1 + sig2^2/n2 subject to c1*n1 + c2*n2 = 1 -> n2 = (1 - c1*n1)/c2
n1_v = sp.Symbol("n1_v", positive=True)
var_cost = sig1**2 / n1_v + sig2**2 * c2_cost / (1 - c1_cost * n1_v)
n1_opt = (sig1 / sp.sqrt(c1_cost)) / (sig1 * sp.sqrt(c1_cost) + sig2 * sp.sqrt(c2_cost))
check("Paper 6 V11: Unequal-cost Neyman optimum dVar/dn1 == 0",
      sp.diff(var_cost, n1_v).subs(n1_v, n1_opt))

# 9f. Paper 7 V11: Pre-gate RMSNorm scale invariance (R*h -> h for eps=0)
h1, h2 = sp.symbols("h1 h2", real=True)
R_pos = sp.Symbol("R_pos", positive=True)
rms_Rh = (R_pos * h1) / sp.sqrt(((R_pos * h1)**2 + (R_pos * h2)**2) / 2)
rms_h = h1 / sp.sqrt((h1**2 + h2**2) / 2)
check("Paper 7 V11: Pre-gate RMSNorm(R*h) == RMSNorm(h) for R > 0", rms_Rh - rms_h)

print("\nALL 25 SYMBOLIC & ANALYTIC SYMPY CHECKS PASSED (0 FAILURES).")
