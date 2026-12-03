# Born-constant note, mathematical core: exact sympy checks of the paper's core statements.
# Light: pure sympy over Q, n <= 4, runs in well under a minute. No files written.
import sympy as sp, itertools
k = sp.symbols('kappa', real=True)

def E(n, i, j):
    M = sp.zeros(n); M[i, j] = 1; return M

def blocks(P, Q, R, S):
    return sp.Matrix(sp.BlockMatrix([[P, Q], [R, S]]))

def J(n, kap):          # Born's unit 1 (x) m_kappa, m_kappa = [[0,-kappa],[1,0]], on (x, p)
    return blocks(sp.zeros(n), -kap*sp.eye(n), sp.eye(n), sp.zeros(n))

def Om(g):
    n = g.shape[0]; return blocks(sp.zeros(n), g, -g, sp.zeros(n))

def nullity(n, g, kap):
    """dim { M in gl(2n): M^T Om + Om M = 0, M J = J M } (centraliser of J_kappa in the stabiliser of omega)."""
    xs = sp.symbols('m0:%d' % (4*n*n)); M = sp.Matrix(2*n, 2*n, xs)
    eqs = list(M.T*Om(g) + Om(g)*M) + list(M*J(n, kap) - J(n, kap)*M)
    A = sp.Matrix([[sp.diff(e, x) for x in xs] for e in eqs])
    return 4*n*n - A.rank(simplify=True)

print('# 1. Central lemma: dim Z_{stab(omega)}(J_kappa)')
for n in (1, 2, 3, 4):
    for sig in sorted({tuple([-1]*q + [1]*(n-q)) for q in range(n+1)}):
        g = sp.diag(*sig)
        dims = [nullity(n, g, kv) for kv in (1, 0, -1, sp.Rational(5, 3))]
        print('  n=%d g=%s kappa in (1,0,-1,5/3): dim Z = %s, n^2 = %d' % (n, sig, dims, n*n))
    for r in range(1, n):                     # degenerate: corank r
        g = sp.diag(*([0]*r + [1]*(n-r)))
        dims = [nullity(n, g, kv) for kv in (1, 0, -1)]
        print('  n=%d corank %d: dim Z = %s, n^2 + r^2 = %d' % (n, r, dims, n*n + r*r))
# symbolic kappa: commutant condition by hand-free elimination
n = 3; xs = sp.symbols('q0:%d' % (4*n*n)); M = sp.Matrix(2*n, 2*n, xs)
sol = sp.solve(list(M*J(n, k) - J(n, k)*M), xs, dict=True)[0]
Ms = M.subs(sol)
print('  symbolic kappa, n=3: commutant = [[P,-kappa R],[R,P]]:',
      sp.simplify(Ms[:n, :n] - Ms[n:, n:]) == sp.zeros(n) and sp.simplify(Ms[:n, n:] + k*Ms[n:, :n]) == sp.zeros(n))

# explicit isomorphisms
print('# 1b. Explicit isomorphisms of g16(kappa)')
def g16_basis(g, kap):
    n = g.shape[0]; so, sa = [], []
    xs = sp.symbols('a0:%d' % (n*n)); A = sp.Matrix(n, n, xs)
    for cond, out in ((A.T*g + g*A, so), (g*A - A.T*g, sa)):
        s = sp.linsolve(list(cond), xs); s = list(s)[0]
        free = sorted(set().union(*[e.free_symbols for e in s]) & set(xs), key=str)
        for f in free:
            out.append(sp.Matrix(n, n, [e.subs({x: (1 if x == f else 0) for x in free}) for e in s]))
    return so, sa
for sig in ((-1, 1, 1), (-1, -1, 1)):
    g = sp.diag(*sig); n = 3; so, sa = g16_basis(g, 1)
    # kappa = mu^2 > 0: A + eps B -> A + i mu B is in u(g): X^dagger g + g X = 0
    mu = sp.Rational(3, 2)
    ok = all(sp.simplify((X.H)*g + g*X) == sp.zeros(3) for X in [A for A in so] + [sp.I*mu*B for B in sa])
    print('  g=%s kappa=9/4: A + i*mu*B lies in u(p,q) for all basis elements: %s' % (sig, ok))
    # kappa = -mu^2 < 0: restriction to V (x) l_+, l_+ = R(mu,1), is A + mu B; M_- = -g^-1 M_+^T g
    kap = -mu**2; ep = sp.Matrix([mu, 1]); em = sp.Matrix([-mu, 1])
    m = sp.Matrix([[0, -kap], [1, 0]])
    print('  m_kappa e_+ = mu e_+, m_kappa e_- = -mu e_-:', m*ep == mu*ep, m*em == -mu*em,
          ' sigma(e_+,e_-) =', (ep.T*sp.Matrix([[0, 1], [-1, 0]])*em)[0])
    ok2 = True
    for A in so + sa:
        isA = A in so
        Mfull = sp.kronecker_product(sp.eye(2), A) if isA else sp.kronecker_product(m, A)
        # Mfull acts on R^2 (x) R^n with kron(m,B): reorder to (x,p) = kron(.,.) convention: kron(m, B) is [[0,-kap B],[B,0]]
        v = sp.kronecker_product(ep, sp.eye(3))  # columns span V (x) e_+
        Mp = A if isA else mu*A
        ok2 &= (Mfull*v == v*Mp)
    print('  g=%s kappa=-9/4: M restricted to V(x)e_+ equals A + mu B: %s' % (sig, ok2))
# contraction: [eps B1, eps B2] = -kappa [B1,B2] (x) 1
B1, B2 = sp.Matrix(2, 2, sp.symbols('b1:5')), sp.Matrix(2, 2, sp.symbols('c1:5'))
m = sp.Matrix([[0, -k], [1, 0]])
X1, X2 = sp.kronecker_product(m, B1), sp.kronecker_product(m, B2)
print('  [B1 (x) m, B2 (x) m] = -kappa [B1,B2] (x) 1:',
      sp.expand(X1*X2 - X2*X1 + k*sp.kronecker_product(sp.eye(2), B1*B2 - B2*B1)) == sp.zeros(4))

print('# 3. hbar = 0')
for sig in ((-1, 1, 1, 1),):
    g = sp.diag(*sig); n = 4
    for kap in (1, 4):
        Jc = J(n, kap)/sp.sqrt(kap)
        print('  kappa=%s: exp(pi J_kappa/sqrt kappa) = -1: %s' % (kap, sp.simplify((sp.pi*Jc).exp()) == -sp.eye(2*n)))
    so, sa = g16_basis(g, 1)
    for kap in (1, 0, -1):
        # character phi(A (x) 1 + B (x) m) = tr B vanishes on brackets
        gens = [sp.kronecker_product(sp.eye(2), A) for A in so] + [sp.kronecker_product(sp.Matrix([[0, -kap], [1, 0]]), B) for B in sa]
        def trB(M):  # B = lower-left block
            return M[n:, :n].trace()
        ok = all(trB(X*Y - Y*X) == 0 for X, Y in itertools.combinations(gens, 2))
        print('  kappa=%d: tr B vanishes on [g16,g16] (so g16 has a character, nonzero on J_kappa where tr B = %d): %s' % (kap, n, ok))
# GL+ moves used in the kappa < 0 orbit argument (n = 2, 3)
for n in (2, 3):
    w = sp.Matrix([1] + [0]*(n-1)); phi = sp.Matrix([[0] + list(sp.symbols('f1:%d' % n))])
    A = sp.eye(n) + w*phi
    u = sp.Matrix([list(sp.symbols('u0:%d' % n))])
    s = (u*w)[0]
    print('  n=%d transvection A = 1 + w phi (phi(w)=0): det A = %s, A w = w: %s, u A^-1 = u - u(w) phi: %s'
          % (n, sp.simplify(A.det()), A*w == w, sp.simplify(u*A.inv() - (u - s*phi)) == sp.zeros(1, n)))

print('# 4. [x,x] no-go: cocycle restrictions to W x W for g25 = g16 |x Heis')
def h2_restriction(g, kap):
    n = g.shape[0]; so, sa = g16_basis(g, kap)
    m = sp.Matrix([[0, -kap], [1, 0]])
    G = [sp.kronecker_product(sp.eye(2), A) for A in so] + [sp.kronecker_product(m, B) for B in sa]
    d16 = len(G); W = [sp.Matrix(2*n, 1, lambda i, j: 1 if i == a else 0) for a in range(2*n)]
    O = Om(g); dim = d16 + 2*n + 1
    F = sp.Matrix.hstack(*[sp.Matrix(list(X)) for X in G]); FtF_inv = (F.T*F).inv()
    def coords16(X): return FtF_inv*F.T*sp.Matrix(list(X))
    # bracket table: br[a][b] = vector in R^dim
    br = [[sp.zeros(dim, 1) for _ in range(dim)] for _ in range(dim)]
    for a in range(d16):
        for b in range(d16):
            br[a][b][:d16, 0] = coords16(G[a]*G[b] - G[b]*G[a])
        for i in range(2*n):
            v = G[a]*W[i]
            br[a][d16+i][d16:d16+2*n, 0] = v; br[d16+i][a][d16:d16+2*n, 0] = -v
    for i in range(2*n):
        for j in range(2*n):
            br[d16+i][d16+j][dim-1, 0] = (W[i].T*O*W[j])[0]
    pairs = list(itertools.combinations(range(dim), 2)); idx = {p: t for t, p in enumerate(pairs)}
    def phi_coeff(vec, c):  # linear form phi(vec, e_c) as row over unknowns
        row = [0]*len(pairs)
        for a in range(dim):
            if vec[a] != 0 and a != c:
                if a < c: row[idx[(a, c)]] += vec[a]
                else: row[idx[(c, a)]] -= vec[a]
        return row
    rows = []
    for a, b, c in itertools.combinations(range(dim), 3):
        r1, r2, r3 = phi_coeff(br[a][b], c), phi_coeff(br[b][c], a), phi_coeff(br[c][a], b)
        rows.append([x+y+z for x, y, z in zip(r1, r2, r3)])
    Z = sp.Matrix(rows).nullspace()
    wpairs = [idx[(d16+i, d16+j)] for i, j in itertools.combinations(range(2*n), 2)]
    R = sp.Matrix([[z[t] for t in wpairs] for z in Z]) if Z else sp.zeros(1, len(wpairs))
    omega_row = sp.Matrix([[O[i, j] for i, j in itertools.combinations(range(2*n), 2)]])
    rk = R.rank(); rk2 = sp.Matrix.vstack(R, omega_row).rank()
    # x-x and p-p support of the restrictions
    xx = [t for t, (i, j) in enumerate(itertools.combinations(range(2*n), 2)) if (i < n) == (j < n)]
    xxrank = sp.Matrix([[R[r, t] for t in xx] for r in range(R.rows)]).rank()
    return dim, len(Z), rk, rk2, xxrank
for sig in ((1, 1), (-1, 1), (-1, 1, 1), (1, 1, 1)):
    g = sp.diag(*sig)
    for kap in (1, 0, -1):
        dim, nz, rk, rk2, xxr = h2_restriction(g, kap)
        print('  g=%s kappa=%2d: dim g25=%d, dim Z^2=%d, dim {phi|WxW}=%d (contains omega: %s), rank of x-x/p-p part=%d'
              % (sig, kap, dim, nz, rk, rk == rk2, xxr))
# the exceptional n=2, kappa=0 form: beta(u,v) = omega((A0 (x) m0) u, v) is x-x and invariant
for sig in ((-1, 1), (1, 1)):
    g = sp.diag(*sig); so, sa = g16_basis(g, 0); A0 = so[0]; m0 = sp.Matrix([[0, 0], [1, 0]])
    T = sp.kronecker_product(m0, A0); O = Om(g); beta = (T.T*O).T  # beta(u,v) = (Tu)^T O v -> matrix T^T O
    beta = T.T*O
    G = [sp.kronecker_product(sp.eye(2), A) for A in so] + [sp.kronecker_product(m0, B) for B in sa]
    inv = all(sp.expand(X.T*beta + beta*X) == sp.zeros(4) for X in G)
    print('  n=2 g=%s kappa=0: beta = omega((A0 (x) m0).,.) antisymmetric %s, g16-invariant %s, matrix %s'
          % (sig, beta.T == -beta, inv, beta.tolist()))

print('# 5. n = 4 Howe sectors (3 spatial dimensions) in the Bargmann-Fock model (g = diag(-1,1,1,1))')
z = sp.symbols('z0:4'); z0, zs = z[0], z[1:]
D = lambda f, v, o=1: sp.diff(f, v, o)
K0 = lambda f: sp.Rational(1, 2)*(sum(v*D(f, v) for v in zs) + sp.Rational(3, 2)*f - z0*D(f, z0) - sp.Rational(1, 2)*f)
Km = lambda f: sp.Rational(1, 2)*(sum(D(f, v, 2) for v in zs) - z0**2*f)
Kp = lambda f: sp.Rational(1, 2)*(sum(v**2*f for v in zs) - D(f, z0, 2))
Jr = lambda i, j: (lambda f: z[i]*D(f, z[j]) - z[j]*D(f, z[i]))
Kb = lambda i: (lambda f: z[i]*z0*f - D(D(f, z[i]), z0))
mons = [sp.Mul(*[z[i]**e[i] for i in range(4)]) for e in itertools.product(range(5), repeat=4) if sum(e) <= 4]
def op_zero(Op):  # differential operator of order <= 4 vanishes iff it kills all monomials of degree <= 4
    return all(sp.expand(Op(t)) == 0 for t in mons)
comm = lambda A, B: (lambda f: A(B(f)) - B(A(f)))
lor = [Jr(1, 2), Jr(1, 3), Jr(2, 3), Kb(1), Kb(2), Kb(3)]
print('  Lorentz generators commute with K0, K+, K-:', all(op_zero(comm(L, S)) for L in lor for S in (K0, Kp, Km)))
print('  boost algebra [K1,K2] = +J12 (so(1,3): boosts close on rotations with the Lorentzian sign):', op_zero(lambda f: comm(Kb(1), Kb(2))(f) - Jr(1, 2)(f)))
Csl = lambda f: K0(K0(f)) - K0(f) - Kp(Km(f))
CL = lambda f: -(sum(Jr(i, j)(Jr(i, j)(f)) for i, j in ((1, 2), (1, 3), (2, 3)))) + sum(Kb(i)(Kb(i)(f)) for i in (1, 2, 3))
PL = lambda f: Jr(2, 3)(Kb(1)(f)) - Jr(1, 3)(Kb(2)(f)) + Jr(1, 2)(Kb(3)(f))
for a in (4, 2, 1):
    for b in (0, 1, -1):
        if op_zero(lambda f: CL(f) - a*Csl(f) - b*f):
            print('  operator identity: L^2 - M^2 := -sum J_ij^2 + sum K_i^2 = %d * C_sl2 + (%d), C_sl2 = K0^2 - K0 - K+K-' % (a, b))
print('  pseudo-Casimir J.K vanishes identically:', op_zero(PL))
# lowest-weight vectors (the series of Lemma 8) truncated: check K-psi = 0 to order, K0 eigenvalue, SO(3) type
r2 = sum(v**2 for v in zs)
def psi(h, d, e, M=6):
    s = sum((z0**2*r2)**mm / sp.Mul(*[2*kk*(2*kk + 2*d + 1) for kk in range(1, mm+1)]) for mm in range(M))
    return sp.expand(h*z0**e*s)
for h, d, e in ((z[3], 1, 0), (z[3]**2 - (z[1]**2 + z[2]**2)/2, 2, 0), (z[3]**2 - (z[1]**2 + z[2]**2)/2, 2, 1), (sp.Integer(1), 0, 0), (z[3], 1, 1)):
    M = 6; p = psi(h, d, e, M); lam = sp.Rational(2*d + 3 - 2*e - 1, 4)
    res = sp.Poly(sp.expand(Km(p)), *z); top = 2*M + d + e
    lowdeg = min((sum(mon) for mon in res.monoms()), default=None)
    k0ok = sp.expand(K0(p) - lam*p) == 0
    J2 = sp.expand(-sum(Jr(i, j)(Jr(i, j)(p)) for i, j in ((1, 2), (1, 3), (2, 3))))
    print('  d=%d e=%d: lambda=%s, K0 psi = lambda psi %s, K-psi residual starts at degree %s (truncation order %d), SO(3) J^2 = %s'
          % (d, e, lam, k0ok, lowdeg, 2*(M-1) + d + e, sp.simplify(J2/p) if p != 0 else None))

# 5b. Fock norm of the lowest-weight ansatz and its (ab)normalisability.
# Term m of psi = h z0^e sum_m (z0^2 r^2)^m / P_m, P_m = prod_{k<=m} 2k(2k+2d+1), has Fock norm^2
#   t_m = ||h||^2 (2m+e)! / P_m   (orthogonal for different m: different z0-degree).
H2 = z[3]**2 - (z[1]**2 + z[2]**2)/2; H3 = z[3]**3 - sp.Rational(3, 2)*z[3]*(z[1]**2 + z[2]**2)  # harmonic of degree 2, 3
assert sp.expand(sum(D(H3, v, 2) for v in zs)) == 0
print('# 5b. Fock norms of the ansatz terms, Raabe test, borderline lambda = 1/2')
def fock_norm2(f):  # <f,f> in the Bargmann-Fock space of polynomials: sum |c_alpha|^2 alpha!
    P = sp.Poly(sp.expand(f), *z)
    return sum(c**2*sp.Mul(*[sp.factorial(a) for a in mon]) for mon, c in zip(P.monoms(), P.coeffs()))
mm_ = sp.symbols('m', integer=True, nonnegative=True)
for h, d, e in ((z[3], 1, 0), (z[3]**2 - (z[1]**2 + z[2]**2)/2, 2, 1), (sp.Integer(1), 0, 0), (z[3], 1, 1), (H3, 3, 2)):
    lam = sp.Rational(d + 1 - e, 2)
    Pm = lambda k: sp.Mul(*[2*kk*(2*kk + 2*d + 1) for kk in range(1, k+1)])
    h2 = fock_norm2(h)
    direct = [fock_norm2(h*z0**e*(z0**2*r2)**k/Pm(k)) for k in range(4)]
    closed = [h2*sp.factorial(2*k + e)/Pm(k) for k in range(4)]
    # closed form of t_m/||h||^2 with Pochhammer symbols: P_m = 4^m m! (d+3/2)_m
    tm = sp.factorial(2*mm_ + e)/(4**mm_*sp.factorial(mm_)*sp.rf(sp.Rational(2*d + 3, 2), mm_))
    ratio = sp.simplify(sp.combsimp(tm.subs(mm_, mm_ + 1)/tm))
    lim = sp.limit(mm_*(1/ratio - 1), mm_, sp.oo)
    print('  d=%d e=%d lambda=%s: direct Fock norms == closed form (m<=3): %s; Raabe limit m(t_m/t_{m+1}-1) = %s (= 2 lambda: %s)'
          % (d, e, lam, direct == closed, lim, lim == 2*lam))
    if lam == sp.Rational(1, 2):
        # Raabe is inconclusive at limit 1; use the exact closed form: t_m/||h||^2 = c/(m+c') and the series diverges
        tmc = sp.simplify(sp.combsimp(tm))
        print('     borderline: t_m/||h||^2 = %s, sum_m t_m diverges: %s' % (tmc, sp.summation(tmc, (mm_, 0, sp.oo)) == sp.oo))
    else:
        tmc = sp.simplify(sp.combsimp(tm))
        print('     t_m/||h||^2 = %s, sum_m t_m converges: %s' % (tmc, sp.summation(tmc, (mm_, 0, sp.oo)).is_finite))

# 5c. same recursion for every e >= 0: K- psi = 0 up to the truncation edge, lambda = (d+1-e)/2
print('# 5c. lowest-weight vectors with e >= 2 (same coefficients c_m)')
for h, d, e in ((H2, 2, 2), (H3, 3, 2), (H3, 3, 0), (H3, 3, 4)):
    M = 5; p = psi(h, d, e, M); lam = sp.Rational(d + 1 - e, 2)
    res = sp.Poly(sp.expand(Km(p)), *z); lowdeg = min((sum(mon) for mon in res.monoms()), default=None)
    print('  d=%d e=%d: lambda=%s, K0 psi = lambda psi %s, K-psi residual starts at degree %s (truncation order %d)'
          % (d, e, lam, sp.expand(K0(p) - lam*p) == 0, lowdeg, 2*(M-1) + d + e))
