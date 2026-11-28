# R7.3b: what the sign of kappa changes. Light sympy, reuses the two-knob algebra of two_knob_check.py.
# Units: c = 1, momentum measured so that kappa = 1/b^2 has units 1/force^2.
import sympy as sp

k, th, v, f, Edot = sp.symbols('kappa theta v f Edot', real=True)

# 1. Proper time from Re h = x^T g x + kappa p^T g p, g = diag(-1,1,1,1), along a worldline (t, x(t), E(t), p(t)).
#    dtau^2 = -Re h(dz, dz) = dt^2 (1 - v^2 - kappa (f^2 - Edot^2)).
g = sp.diag(-1, 1, 1, 1)
dx = sp.Matrix([1, v, 0, 0]); dp = sp.Matrix([Edot, f, 0, 0])
reh = (dx.T * g * dx)[0] + k * (dp.T * g * dp)[0]
print('1. dtau^2/dt^2 =', sp.expand(-reh))
print('   rest frame (v=0, Edot=f.v=0):', sp.expand(-reh.subs({v: 0, Edot: 0})))

# 2. The reciprocal 'force boost': generator eps*B with B g-selfadjoint mixing t and p_x.
#    On (x, p) the embedding is x -> -kappa B p, p -> B x (two_knob_check.emb). Restrict to the plane (t, p_x).
def E(i, j):
    M = sp.zeros(4); M[i, j] = 1; return M
B = E(0, 1) - E(1, 0)          # g B symmetric for g0 = -1
assert (g * B - (g * B).T) == sp.zeros(4)
Ee = sp.Matrix([[0, -k], [1, 0]])
G = sp.kronecker_product(Ee, B)  # acts on (t, x, y, z, E, px, py, pz)
idx = [0, 5]                     # t and p_x
Gr = G.extract(idx, idx)
print('2. generator on (t, p_x):', Gr.tolist())
for kv in (1, 0, -1):
    M = sp.simplify((th * Gr.subs(k, kv)).exp())
    print('   kappa=%2d exp:' % kv, M.tolist())
# force carried by the boosted frame: an inertial worldline (t, p_x = 0) maps to (t', p') with f = dp'/dt'
for kv in (sp.Symbol('k', positive=True), 0, -sp.Symbol('k', positive=True)):
    M = (th * Gr.subs(k, kv)).exp()
    tp, pp = M * sp.Matrix([1, 0])
    print('   kappa=%s force f(theta) = dp/dt =' % kv, sp.simplify(pp / tp))
# composition law of forces: f = tanh-type for kappa>0, sum for 0, tan-type for kappa<0
a, b2 = sp.symbols('f1 f2', real=True)
for kv, law in ((1, (a + b2) / (1 + a * b2)), (-1, (a + b2) / (1 - a * b2))):
    s = sp.Symbol('s', positive=True)
    t1, t2 = sp.symbols('t1 t2', real=True)
    if kv == 1:
        lhs = sp.tanh(t1 + t2); rhs = law.subs({a: sp.tanh(t1), b2: sp.tanh(t2)})
    else:
        lhs = -sp.tan(t1 + t2); rhs = law.subs({a: -sp.tan(t1), b2: -sp.tan(t2)})
    print('   kappa=%2d addition law check:' % kv, sp.simplify(sp.expand_trig(lhs - rhs)) == 0)

# 3. Heisenberg sector: omega = Im h does not contain kappa; invariant antisymmetric and symmetric 2-forms per corner.
import itertools
def gens(kappa, g0):
    gg = sp.diag(g0, 1, 1, 1)
    so = [E(i, j) - E(j, i) for i in range(1, 4) for j in range(i + 1, 4)] + [E(0, i) - g0 * E(i, 0) for i in range(1, 4)]
    syms = sp.symbols('b0:16'); Bm = sp.Matrix(4, 4, syms)
    sol = list(sp.linsolve(list(gg * Bm - Bm.T * gg), syms))[0]
    free = sorted(set().union(*[s.free_symbols for s in sol]), key=str)
    sa = [sp.Matrix(4, 4, [s.subs({x: (1 if x == fr else 0) for x in free}) for s in sol]) for fr in free]
    Ek = sp.Matrix([[0, -kappa], [1, 0]])
    emb = lambda A, Bb: sp.kronecker_product(sp.eye(2), A) + sp.kronecker_product(Ek, Bb)
    return [emb(A, sp.zeros(4)) for A in so] + [emb(sp.zeros(4), Bb) for Bb in sa]
def inv_forms(Ms, sym):
    w = sp.symbols('w0:64'); W = sp.Matrix(8, 8, w)
    eqs = list(W - (W.T if sym else -W.T))
    for M in Ms: eqs += list(M.T * W + W * M)
    sol = list(sp.linsolve(eqs, w))[0]
    return len(set().union(*[s.free_symbols for s in sol]))
print('3. invariant 2-forms on the 8-vector (antisym = possible Heisenberg brackets, sym = Born metrics)')
for kv in (1, 0, -1):
    for g0 in (-1, 1, 0):
        Ms = gens(kv, g0)
        print('   kappa=%2d g0=%2d antisym dim=%d sym dim=%d' % (kv, g0, inv_forms(Ms, False), inv_forms(Ms, True)))

# 4. Born's reciprocal invariant x^2 + kappa p^2 with [x,p] = i hbar: discrete for kappa>0, continuous for kappa<0.
#    Check the canonical maps: kappa>0: x^2 + kappa p^2 = s (2 N + 1) hbar with s = sqrt(kappa), N = a^dag a;
#    kappa<0: x^2 - s^2 p^2 = s (u w + w u) with u = (x + s p)/sqrt(2 s), w = (x - s p)/sqrt(2 s) ... [u, w] = -i hbar.
x, p = sp.symbols('x p', commutative=False)
s, hb = sp.symbols('s hbar', positive=True)
def normal(expr):  # reduce with p x = x p - i hbar
    expr = sp.expand(expr)
    for _ in range(6):
        expr = sp.expand(expr.subs(p * x, x * p - sp.I * hb))
    return sp.simplify(expr)
ad = (x - sp.I * s * p) / sp.sqrt(2 * s * hb); an = (x + sp.I * s * p) / sp.sqrt(2 * s * hb)
print('4. kappa>0: x^2 + s^2 p^2 - s hbar (2 a^dag a + 1) =', normal(x**2 + s**2 * p**2 - s * hb * (2 * ad * an + 1)))
print('   [a, a^dag] - 1 =', normal(an * ad - ad * an - 1))
u = (x + s * p) / sp.sqrt(2 * s); w = (x - s * p) / sp.sqrt(2 * s)
print('   kappa<0: x^2 - s^2 p^2 - s (u w + w u) =', normal(x**2 - s**2 * p**2 - s * (u * w + w * u)))
print('   [u, w] =', normal(u * w - w * u), ' (canonical pair up to sign: u w + w u is the dilation generator, spectrum all of R)')

# 5. Sizes (KNOWN constants, rough). b = c^4/4G.
c, G, hbar = 2.99792458e8, 6.674e-11, 1.0546e-34
b = c**4 / (4 * G); FP = c**4 / G; EP = (hbar * c**5 / G) ** 0.5
print('5. b = c^4/4G = %.3g N, Planck force %.3g N, E_P = %.3g J' % (b, FP, EP))
for name, F in (('QCD string tension ~1 GeV/fm', 1.602e-10 / 1e-15), ('LHC 14 TeV over its own time E^2/(hbar c)', (14e12 * 1.602e-19) ** 2 / (hbar * c)),
                ('UHECR 3e20 eV, E^2/(hbar c)', (3e20 * 1.602e-19) ** 2 / (hbar * c)), ('1s electron in U91+ (eE)', 1.602e-19 * 8.99e9 * 92 * 1.602e-19 / (5.29e-11 / 92) ** 2),
                ('muon in the CERN g-2 ring (gamma m v^2/r)', 29.3 * 1.8835e-28 * c**2 / 7.0)):
    print('   %-45s F = %.2g N, (F/b)^2 = %.2g' % (name, F, (F / b) ** 2))
# Caianiello vs Low: F_Caianiello(m) = 2 m^2 c^3/hbar; ratio b / F_C = m_P^2/(8 m^2)
mP = (hbar * c / G) ** 0.5
for name, m in (('electron', 9.109e-31), ('proton', 1.6726e-27), ('Planck mass', mP)):
    FC = 2 * m**2 * c**3 / hbar
    print('   Caianiello force bound for %-11s = %.2g N, b/F_C = %.2g' % (name, FC, b / FC))
# Hovering at Schwarzschild r: local force on mass m, F = m GM/(r^2 sqrt(1 - rs/r)); radius where F = b for m = proton, M = 10 Msun
M = 10 * 1.989e30; rs = 2 * G * M / c**2; m = 1.6726e-27
eps = (m * G * M / (rs**2 * b)) ** 2
print('   proton hovering at a 10 Msun hole reaches F = b at r - rs ~ %.2g m (rs = %.3g m)' % (eps * rs, rs))
# proper distance from the horizon where F = b: ell = 2 sqrt(rs (r - rs)); compare with 4 G m / c^2 (twice the Schwarzschild radius of m)
ell = 2 * (rs * eps * rs) ** 0.5
print('   proper distance ell = %.3g m; 4 G m/c^2 = %.3g m (Rindler: F = m c^2/ell = c^4/4G  <=>  ell = 4 G m/c^2)' % (ell, 4 * G * m / c**2))
