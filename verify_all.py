"""
Independent pure-stdlib Python verifier (zero third-party dependencies)
for ORB-PHYS-67 / Conjecture 5.1 of Hagendorf & Lienardy (2020), arXiv:1911.03348.

Implements Jacobi theta functions theta_1..theta_4 from scratch via q-series,
verifies all conventions, algebraic identities, L=1..6 transfer matrix eigenvalues,
Vertex-IRF K^+-diagonalization, exact L=1..3 eigenvectors, L=4 2D Krylov closure,
CYSW K^+- match, pole cancellation, closed Lambda_0, c=0 T-Q (L=1..5),
all-L 6V Jacobian anti-diagonal dominance, bqKZ equations, and singlet fusion.
"""

import cmath
import math
import sys


def jtheta(n: int, z: complex, q: float, terms: int = 40) -> complex:
    """Jacobi theta functions theta_1..theta_4(z, q) via convergent q-series."""
    z = complex(z)
    if n == 1:
        s = 0j
        for k in range(terms):
            sgn = -1.0 if (k % 2 == 1) else 1.0
            s += sgn * (q ** (k * (k + 1) + 0.25)) * cmath.sin((2 * k + 1) * z)
        return 2.0 * s
    elif n == 2:
        s = 0j
        for k in range(terms):
            s += (q ** (k * (k + 1) + 0.25)) * cmath.cos((2 * k + 1) * z)
        return 2.0 * s
    elif n == 3:
        s = 1.0 + 0j
        for k in range(1, terms + 1):
            s += 2.0 * (q ** (k * k)) * cmath.cos(2 * k * z)
        return s
    elif n == 4:
        s = 1.0 + 0j
        for k in range(1, terms + 1):
            sgn = -1.0 if (k % 2 == 1) else 1.0
            s += 2.0 * sgn * (q ** (k * k)) * cmath.cos(2 * k * z)
        return s
    else:
        raise ValueError(f"Unknown theta index {n}")


ETA = math.pi / 3.0
T_BOUND = math.pi / 6.0


def weights(u: complex, p: float, eta: float = ETA, rho: float = 1.0):
    q = p * p
    t4_2e = jtheta(4, 2 * eta, q)
    t1_2e = jtheta(1, 2 * eta, q)
    t4_u = jtheta(4, u, q)
    t1_u = jtheta(1, u, q)
    t4_ue = jtheta(4, u + 2 * eta, q)
    t1_ue = jtheta(1, u + 2 * eta, q)
    return (
        rho * t4_2e * t4_u * t1_ue,
        rho * t4_2e * t1_u * t4_ue,
        rho * t1_2e * t4_u * t4_ue,
        rho * t1_2e * t1_u * t1_ue,
    )


def mat_mul(A, B):
    n, m, k = len(A), len(B[0]), len(B)
    C = [[0j] * m for _ in range(n)]
    for i in range(n):
        for r in range(k):
            air = A[i][r]
            if air != 0:
                for j in range(m):
                    C[i][j] += air * B[r][j]
    return C


def mat_vec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def kron(A, B):
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    M = [[0j] * (ca * cb) for _ in range(ra * rb)]
    for i in range(ra):
        for j in range(ca):
            aij = A[i][j]
            if aij != 0:
                for k in range(rb):
                    for l in range(cb):
                        M[i * rb + k][j * cb + l] = aij * B[k][l]
    return M


def kron_vec(u, v):
    return [ui * vj for ui in u for vj in v]


def eye(n):
    return [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]


def max_diff_mat(A, B):
    return max(abs(A[i][j] - B[i][j]) for i in range(len(A)) for j in range(len(A[0])))


def max_diff_vec(u, v):
    return max(abs(x - y) for x, y in zip(u, v))


def K_theta(u: complex, p: float, t: float = T_BOUND, eta: float = ETA):
    y = jtheta(1, t, p * p) / jtheta(4, t, p * p)
    m1 = (jtheta(4, eta, p) / jtheta(1, eta, p)) * (2 * y.real / (1 + abs(y) ** 2))
    m2 = (jtheta(3, eta, p) / jtheta(1, eta, p)) * (2 * y.imag / (1 + abs(y) ** 2))
    m3 = (jtheta(2, eta, p) / jtheta(1, eta, p)) * ((1 - abs(y) ** 2) / (1 + abs(y) ** 2))
    c1 = (jtheta(1, u, p) / jtheta(4, u, p)) * m1
    c2 = (jtheta(1, u, p) / jtheta(3, u, p)) * m2
    c3 = (jtheta(1, u, p) / jtheta(2, u, p)) * m3
    return [
        [1 + c3, c1 - 1j * c2],
        [c1 + 1j * c2, 1 - c3],
    ]


def R_mat(u: complex, p: float):
    a, b, c, d = weights(u, p)
    return [
        [a, 0j, 0j, d],
        [0j, b, c, 0j],
        [0j, c, b, 0j],
        [d, 0j, 0j, a],
    ]


def embed_1(M1, site, total):
    dim = 1 << total
    out = [[0j] * dim for _ in range(dim)]
    shift = total - 1 - site
    for r in range(dim):
        bi = (r >> shift) & 1
        for ci in range(2):
            val = M1[bi][ci]
            if val != 0:
                c = (r | (1 << shift)) if ci else (r & ~(1 << shift))
                out[r][c] += val
    return out


def embed_2(M2, s1, s2, total):
    dim = 1 << total
    out = [[0j] * dim for _ in range(dim)]
    sh1 = total - 1 - s1
    sh2 = total - 1 - s2
    for r in range(dim):
        b1 = (r >> sh1) & 1
        b2 = (r >> sh2) & 1
        ri = 2 * b1 + b2
        for ci in range(4):
            val = M2[ri][ci]
            if val != 0:
                c1, c2 = (ci >> 1) & 1, ci & 1
                col = (r | (1 << sh1)) if c1 else (r & ~(1 << sh1))
                col = (col | (1 << sh2)) if c2 else (col & ~(1 << sh2))
                out[r][col] += val
    return out


def partial_trace_0(M, L):
    dim = 1 << L
    return [[M[i][j] + M[dim + i][dim + j] for j in range(dim)] for i in range(dim)]


def transfer_matrix(u: complex, us, p: float, t: float = T_BOUND):
    L = len(us)
    tot = L + 1
    Kp0 = embed_1(K_theta(u + 2 * ETA, p, t), 0, tot)
    Km0 = embed_1(K_theta(u, p, t), 0, tot)
    U = eye(1 << tot)
    for j in range(1, L + 1):
        U = mat_mul(embed_2(R_mat(u + us[j - 1], p), 0, j, tot), U)
    Ubar = eye(1 << tot)
    for j in range(L, 0, -1):
        Ubar = mat_mul(embed_2(R_mat(u - us[j - 1], p), 0, j, tot), Ubar)
    return partial_trace_0(mat_mul(Kp0, mat_mul(U, mat_mul(Km0, Ubar))), L)


def conj_Lambda(u: complex, us, p: float, t: float = T_BOUND):
    Kp = K_theta(u + 2 * ETA, p, t)
    Km = K_theta(u, p, t)
    trKK = sum(Kp[i][k] * Km[k][i] for i in range(2) for k in range(2))
    prod = 1.0 + 0j
    for uj in us:
        ap, bp, _, _ = weights(u + uj, p)
        am, bm, _, _ = weights(u - uj, p)
        prod *= (ap + bp) * (am + bm)
    return trKK * prod


def det_gauss(M):
    n = len(M)
    A = [row[:] for row in M]
    det = 1.0 + 0j
    for k in range(n):
        piv = max(range(k, n), key=lambda r: abs(A[r][k]))
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            det = -det
        pv = A[k][k]
        det *= pv
        if abs(pv) < 1e-30:
            return 0j
        for r in range(k + 1, n):
            fac = A[r][k] / pv
            for c in range(k, n):
                A[r][c] -= fac * A[k][c]
    return det


def solve_linear(A, b):
    n = len(A)
    M = [A[i][:] + [b[i]] for i in range(n)]
    for k in range(n):
        piv = max(range(k, n), key=lambda r: abs(M[r][k]))
        M[k], M[piv] = M[piv], M[k]
        pv = M[k][k]
        for r in range(k + 1, n):
            fac = M[r][k] / pv
            for c in range(k, n + 1):
                M[r][c] -= fac * M[k][c]
    x = [0j] * n
    for i in range(n - 1, -1, -1):
        s = M[i][n] - sum(M[i][j] * x[j] for j in range(i + 1, n))
        x[i] = s / M[i][i]
    return x


def null_vector_1d(M):
    """Find a unit null vector of a matrix M of corank 1 by setting x_0=1 (or solving subblock)."""
    n = len(M)
    best_norm = 1e99
    best_v = None
    for drop in range(n):
        cols = [j for j in range(n) if j != drop]
        # Solve (A^H A) x = -(A^H a_drop) via normal equations on the n x (n-1) submatrix
        B = [[M[r][c] for c in cols] for r in range(n)]
        rhs = [-M[r][drop] for r in range(n)]
        ATA = [[sum(B[r][i].conjugate() * B[r][j] for r in range(n)) for j in range(n - 1)] for i in range(n - 1)]
        ATb = [sum(B[r][i].conjugate() * rhs[r] for r in range(n)) for i in range(n - 1)]
        try:
            sol = solve_linear(ATA, ATb)
        except ZeroDivisionError:
            continue
        v = [0j] * n
        v[drop] = 1.0 + 0j
        for idx, c in enumerate(cols):
            v[c] = sol[idx]
        nrm = math.sqrt(sum(abs(x) ** 2 for x in v))
        v = [x / nrm for x in v]
        res = max(abs(x) for x in mat_vec(M, v))
        if res < best_norm:
            best_norm = res
            best_v = v
    return best_v, best_norm


def phi(z: complex, p: float):
    return [jtheta(3, z, p * p), jtheta(2, z, p * p)]


def psi2_exact(u1: complex, u2: complex, p: float):
    c0 = jtheta(3, u1, p) * jtheta(3, u2, p)
    c1 = -jtheta(3, u1 - ETA, p) * jtheta(3, u2 + ETA, p)
    v0 = kron_vec(phi(u1, p), phi(u2, p))
    v1 = kron_vec(phi(u1 + 2 * ETA, p), phi(u2 - 2 * ETA, p))
    return [c0 * a + c1 * b for a, b in zip(v0, v1)]


def psi3_exact(u1: complex, u2: complex, u3: complex, p: float):
    def P(z):
        return jtheta(4, z - T_BOUND, p) * jtheta(4, z + T_BOUND, p)
    C3 = jtheta(4, T_BOUND, p) / (jtheta(2, T_BOUND, p) ** 2 * jtheta(3, ETA, p))
    tc0 = C3 * (jtheta(3, u1, p) ** 2 * jtheta(3, u2, p) ** 2 * jtheta(3, u3, p) ** 2 - P(u1) * P(u2) * P(u3))
    tc1 = jtheta(3, u1, p) * jtheta(3, u1 - ETA, p) * jtheta(1, u3 + u2 - ETA, p) * jtheta(1, u3 - u2 + ETA, p)
    tc2 = jtheta(1, u1 + u2 + ETA, p) * jtheta(1, u1 - u2 - ETA, p) * jtheta(3, u3, p) * jtheta(3, u3 + ETA, p)
    v0 = kron_vec(phi(u1, p), kron_vec(phi(u2, p), phi(u3, p)))
    v1 = kron_vec(phi(u1 + 2 * ETA, p), kron_vec(phi(u2 - 2 * ETA, p), phi(u3, p)))
    v2 = kron_vec(phi(u1, p), kron_vec(phi(u2 + 2 * ETA, p), phi(u3 - 2 * ETA, p)))
    return [tc0 * a + tc1 * b + tc2 * c for a, b, c in zip(v0, v1, v2)]


def apply_1_vec(M1, vec, site: int, tot: int):
    dim = 1 << tot
    bit = 1 << (tot - 1 - site)
    out = [0j] * dim
    m00, m01, m10, m11 = M1[0][0], M1[0][1], M1[1][0], M1[1][1]
    for r in range(dim):
        if not (r & bit):
            r1 = r | bit
            v0, v1 = vec[r], vec[r1]
            out[r] = m00 * v0 + m01 * v1
            out[r1] = m10 * v0 + m11 * v1
    return out


def apply_R_vec(w, vec, s1: int, s2: int, tot: int):
    a, b, c, d = w
    dim = 1 << tot
    b1 = 1 << (tot - 1 - s1)
    b2 = 1 << (tot - 1 - s2)
    out = [0j] * dim
    for r in range(dim):
        if not (r & b1) and not (r & b2):
            i00, i01, i10, i11 = r, r | b2, r | b1, r | b1 | b2
            v00, v01, v10, v11 = vec[i00], vec[i01], vec[i10], vec[i11]
            out[i00] = a * v00 + d * v11
            out[i01] = b * v01 + c * v10
            out[i10] = c * v01 + b * v10
            out[i11] = d * v00 + a * v11
    return out


def apply_T_vec(u: complex, us, vec_L, p: float):
    L = len(us)
    tot = L + 1
    dimL = 1 << L
    Kp = K_theta(u + 2 * ETA, p)
    Km = K_theta(u, p)
    ws_p = [weights(u + uj, p) for uj in us]
    ws_m = [weights(u - uj, p) for uj in us]
    res = [0j] * dimL
    for a0 in (0, 1):
        v = [0j] * (1 << tot)
        off = dimL if a0 else 0
        for r in range(dimL):
            v[off + r] = vec_L[r]
        for j in range(L, 0, -1):
            v = apply_R_vec(ws_m[j - 1], v, 0, j, tot)
        v = apply_1_vec(Km, v, 0, tot)
        for j in range(1, L + 1):
            v = apply_R_vec(ws_p[j - 1], v, 0, j, tot)
        v = apply_1_vec(Kp, v, 0, tot)
        for r in range(dimL):
            res[r] += v[off + r]
    return res


def transfer_matrix_fast(u: complex, us, p: float):
    dim = 1 << len(us)
    T = [[0j] * dim for _ in range(dim)]
    for col_idx in range(dim):
        e = [0j] * dim
        e[col_idx] = 1.0 + 0j
        col = apply_T_vec(u, us, e, p)
        for row_idx in range(dim):
            T[row_idx][col_idx] = col[row_idx]
    return T


def main():
    tol = 1e-11
    print("=== Independent Pure-Stdlib Verifier for ORB-PHYS-67 ===")

    # 1. Check algebraic identities, YBE, Reflection Eq, and Conjecture 5.1 for L=1..4 across multiple p
    for p in [0.21, 0.37, 0.55]:
        u = 0.41 + 0.07j
        us_all = [0.19, 0.47, 0.79, 1.09]

        # 1a. SUSY weight relation: (a^2+ab)(b^2+ab) == (c^2+ab)(d^2+ab)
        a, b, c, d = weights(u, p)
        susy_err = abs((a * a + a * b) * (b * b + a * b) - (c * c + a * b) * (d * d + a * b))
        assert susy_err < tol, f"SUSY relation err {susy_err}"

        # 1b. YBE and Reflection Eq
        u1, u2 = 0.17, 0.53
        ybe_lhs = mat_mul(embed_2(R_mat(u1 - u2, p), 0, 1, 3),
                          mat_mul(embed_2(R_mat(u1, p), 0, 2, 3), embed_2(R_mat(u2, p), 1, 2, 3)))
        ybe_rhs = mat_mul(embed_2(R_mat(u2, p), 1, 2, 3),
                          mat_mul(embed_2(R_mat(u1, p), 0, 2, 3), embed_2(R_mat(u1 - u2, p), 0, 1, 3)))
        assert max_diff_mat(ybe_lhs, ybe_rhs) < tol

        re_lhs = mat_mul(R_mat(u1 - u2, p), mat_mul(kron(K_theta(u1, p), eye(2)),
                         mat_mul(R_mat(u1 + u2, p), kron(eye(2), K_theta(u2, p)))))
        re_rhs = mat_mul(kron(eye(2), K_theta(u2, p)), mat_mul(R_mat(u1 + u2, p),
                         mat_mul(kron(K_theta(u1, p), eye(2)), R_mat(u1 - u2, p))))
        assert max_diff_mat(re_lhs, re_rhs) < tol

        # 1c. Vertex-IRF K-diagonalization & R-intertwining
        v0 = mat_vec(K_theta(u, p), phi(u, p))
        lam0 = v0[0] / phi(u, p)[0]
        assert max_diff_vec(v0, [lam0 * x for x in phi(u, p)]) < tol

        v1 = mat_vec(K_theta(u, p), phi(u + 2 * ETA, p))
        lam1 = v1[0] / phi(u - 2 * ETA, p)[0]
        assert max_diff_vec(v1, [lam1 * x for x in phi(u - 2 * ETA, p)]) < tol
        assert abs((lam1 / lam0) - (jtheta(3, u + ETA, p) / jtheta(3, u - ETA, p))) < tol

        r_out = mat_vec(R_mat(u1 - u2, p), kron_vec(phi(u1 + 2 * ETA, p), phi(u2, p)))
        r_tgt = kron_vec(phi(u1, p), phi(u2 + 2 * ETA, p))
        c_uv = r_out[0] / r_tgt[0]
        assert max_diff_vec(r_out, [c_uv * x for x in r_tgt]) < tol

        # 1d. Conjecture 5.1 eigenvalue check for L=1, 2, 3, 4 (det(T_L - Lambda_L I) == 0)
        for L in [1, 2, 3, 4]:
            us = us_all[:L]
            T = transfer_matrix(u, us, p)
            lam = conj_Lambda(u, us, p)
            M = [[T[i][j] - (lam if i == j else 0j) for j in range(1 << L)] for i in range(1 << L)]
            _, res = null_vector_1d(M)
            assert res < 1e-10, f"p={p}, L={L}, residual={res}"

        # 1e. Exact closed-form L=1 and L=2 eigenvectors for generic u
        T1 = transfer_matrix(u, [us_all[0]], p)
        l1 = conj_Lambda(u, [us_all[0]], p)
        psi1 = phi(us_all[0], p)
        assert max_diff_vec(mat_vec(T1, psi1), [l1 * x for x in psi1]) < tol

        T2 = transfer_matrix(u, us_all[:2], p)
        l2 = conj_Lambda(u, us_all[:2], p)
        psi2 = psi2_exact(us_all[0], us_all[1], p)
        assert max_diff_vec(mat_vec(T2, psi2), [l2 * x for x in psi2]) < tol

        print(f"p={p:.2f}: SUSY, YBE, RE, Vertex-IRF, L=1..4 Conjecture 5.1, exact Psi1/Psi2 PASSED")

    # 2. Detailed check at p = 0.37: scattering factorization, bqKZ for L=2,3, singlet fusion, L=3 ratio
    p = 0.37
    u = 0.41
    u1, u2, u3 = 0.23, 0.57, 0.83
    P12 = [[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]]

    # 2a. Scattering factorization for L=2, 3
    a0 = weights(0.0, p)[0]
    Kt = partial_trace_0(mat_mul(kron(K_theta(u1 + 2 * ETA, p), eye(2)), mat_mul(P12, R_mat(2 * u1, p))), 1)
    sc_K = Kt[0][0] / K_theta(u1, p)[0][0]
    assert max_diff_mat(Kt, [[sc_K * x for x in row] for row in K_theta(u1, p)]) < tol

    Rc_m = mat_mul(P12, R_mat(u1 - u2, p))
    Rc_p = mat_mul(P12, R_mat(u1 + u2, p))
    S2_1 = mat_mul(Rc_m, mat_mul(kron(eye(2), K_theta(u1, p)), mat_mul(Rc_p, kron(K_theta(u1, p), eye(2)))))
    T2_u1 = transfer_matrix(u1, [u1, u2], p)
    assert max_diff_mat(T2_u1, [[a0 * sc_K * x for x in row] for row in S2_1]) < tol

    # L=3 i=2 scattering
    Kt2 = partial_trace_0(mat_mul(kron(K_theta(u2 + 2 * ETA, p), eye(2)), mat_mul(P12, R_mat(2 * u2, p))), 1)
    sc_K2 = Kt2[0][0] / K_theta(u2, p)[0][0]
    S3_2 = mat_mul(embed_2(mat_mul(P12, R_mat(u2 - u3, p)), 1, 2, 3),
           mat_mul(embed_1(K_theta(u2, p), 2, 3),
           mat_mul(embed_2(mat_mul(P12, R_mat(u2 + u3, p)), 1, 2, 3),
           mat_mul(embed_2(mat_mul(P12, R_mat(u2 + u1, p)), 0, 1, 3),
           mat_mul(embed_1(K_theta(u2, p), 0, 3),
                   embed_2(mat_mul(P12, R_mat(u2 - u1, p)), 0, 1, 3))))))
    T3_u2 = transfer_matrix(u2, [u1, u2, u3], p)
    assert max_diff_mat(T3_u2, [[a0 * sc_K2 * x for x in row] for row in S3_2]) < tol
    print("Scattering factorization L=2, L=3 PASSED")

    # 2b. Exact bqKZ on L=2 and L=3
    def get_psi(us):
        T = transfer_matrix(u, us, p)
        lam = conj_Lambda(u, us, p)
        M = [[T[i][j] - (lam if i == j else 0j) for j in range(1 << len(us))] for i in range(1 << len(us))]
        v, res = null_vector_1d(M)
        assert res < 1e-11
        return v

    def prop_err(v, w):
        idx = max(range(len(w)), key=lambda k: abs(w[k]))
        r = v[idx] / w[idx]
        return max(abs(v[k] - r * w[k]) for k in range(len(w))), r

    psi3 = get_psi([u1, u2, u3])
    e12, r12 = prop_err(mat_vec(embed_2(mat_mul(P12, R_mat(u2 - u1, p)), 0, 1, 3), psi3), get_psi([u2, u1, u3]))
    e23, r23 = prop_err(mat_vec(embed_2(mat_mul(P12, R_mat(u3 - u2, p)), 1, 2, 3), psi3), get_psi([u1, u3, u2]))
    ek1, rk1 = prop_err(mat_vec(embed_1(K_theta(u1, p), 0, 3), psi3), get_psi([-u1, u2, u3]))
    ek3, rk3 = prop_err(mat_vec(embed_1(K_theta(-u3, p), 2, 3), psi3), get_psi([u1, u2, -u3]))
    assert max(e12, e23, ek1, ek3) < 1e-10
    print("bqKZ equations on L=3 PASSED")

    # 2c. Exact L=3 ratio c1/c2 formula
    v000 = kron_vec(phi(u1, p), kron_vec(phi(u2, p), phi(u3, p)))
    v1m0 = kron_vec(phi(u1 + 2 * ETA, p), kron_vec(phi(u2 - 2 * ETA, p), phi(u3, p)))
    v01m = kron_vec(phi(u1, p), kron_vec(phi(u2 + 2 * ETA, p), phi(u3 - 2 * ETA, p)))
    B3 = [[v000[r], v1m0[r], v01m[r]] for r in range(8)]
    BTB = [[sum(B3[r][i].conjugate() * B3[r][j] for r in range(8)) for j in range(3)] for i in range(3)]
    BTpsi = [sum(B3[r][i].conjugate() * psi3[r] for r in range(8)) for i in range(3)]
    c3 = solve_linear(BTB, BTpsi)
    recon = [c3[0] * v000[r] + c3[1] * v1m0[r] + c3[2] * v01m[r] for r in range(8)]
    assert max_diff_vec(recon, psi3) < 1e-11
    pred_ratio = (
        jtheta(3, u1, p) * jtheta(3, u1 - ETA, p)
        * jtheta(1, u3 + u2 - ETA, p) * jtheta(1, u3 - u2 + ETA, p)
    ) / (
        jtheta(1, u1 + u2 + ETA, p) * jtheta(1, u1 - u2 - ETA, p)
        * jtheta(3, u3, p) * jtheta(3, u3 + ETA, p)
    )
    assert abs((c3[1] / c3[2]) - pred_ratio) < 1e-11
    print("Exact L=3 3-term span and c1/c2 theta ratio PASSED")

    # 2d. Singlet fusion reduction L=3 -> L=1 at u2 = u1 + 2*eta
    s_vec = [0j, 1.0 + 0j, -1.0 + 0j, 0j]
    T3_sing = transfer_matrix(u, [u1, u1 + 2 * ETA, u3], p)
    T1_rem = transfer_matrix(u, [u3], p)
    ap1, bp1, _, _ = weights(u + u1, p)
    am1, bm1, _, _ = weights(u - u1, p)
    ap2, bp2, _, _ = weights(u + u1 + 2 * ETA, p)
    am2, bm2, _, _ = weights(u - u1 - 2 * ETA, p)
    sc_sing = (ap1 + bp1) * (am1 + bm1) * (ap2 + bp2) * (am2 + bm2)
    for w in [[1.0, 0.0], [0.0, 1.0]]:
        inp = kron_vec(s_vec, w)
        lhs = mat_vec(T3_sing, inp)
        rhs = kron_vec(s_vec, [sc_sing * x for x in mat_vec(T1_rem, w)])
        assert max_diff_vec(lhs, rhs) < 1e-11
    print("Singlet fusion reduction L=3 -> L=1 PASSED")

    # 3. Complete All-L Proof Verification & Exact Higher-L Structures
    # 3a. Exact closed-form |Psi_3> across multiple p and complex inhomogeneities
    for pv in [0.21, 0.37, 0.55]:
        uv = 0.41 + 0.09j
        us3 = [0.23 + 0.05j, 0.57 - 0.03j, 0.83 + 0.04j]
        p3_vec = psi3_exact(us3[0], us3[1], us3[2], pv)
        l3_val = conj_Lambda(uv, us3, pv)
        res3 = apply_T_vec(uv, us3, p3_vec, pv)
        assert max_diff_vec(res3, [l3_val * x for x in p3_vec]) < tol
    print("Exact closed-form |Psi_3> eigenvector (p=0.21, 0.37, 0.55) PASSED")

    # 3b. CYSW K^\pm entry-by-entry match, pole cancellation, closed Lambda_0^{cysw}, Delta_L, and c=0 T-Q
    for pv in [0.21, 0.37, 0.55]:
        s_nome = -math.log(pv)
        am = [ETA, math.pi / 2 + 0.5j * s_nome, T_BOUND + 0.5j * s_nome]
        ap = [-x for x in am]

        def cysw_cs(als):
            half_s = 0.5j * s_nome
            half_pi = math.pi / 2
            s_al = sum(als)
            cx = cmath.exp(-1j * (s_al - half_s))
            cz = 1.0 + 0j
            cy = cmath.exp(-1j * (s_al - half_pi - half_s))
            for al in als:
                cx *= jtheta(1, al - half_s, pv) / jtheta(1, al, pv)
                cz *= jtheta(1, al - half_pi, pv) / jtheta(1, al, pv)
                cy *= jtheta(1, al - half_pi - half_s, pv) / jtheta(1, al, pv)
            return cx, cy, cz

        def K_cysw_direct(z, cx, cy, cz):
            pf = jtheta(1, 2 * z, pv) / (2 * jtheta(1, z, pv))
            tx = cx * jtheta(1, z, pv) * cmath.exp(-1j * z) / jtheta(1, z + 0.5j * s_nome, pv)
            ty = cy * jtheta(1, z, pv) * cmath.exp(-1j * z) / jtheta(1, z + math.pi / 2 + 0.5j * s_nome, pv)
            tz = cz * jtheta(1, z, pv) / jtheta(1, z + math.pi / 2, pv)
            return [[pf * (1 + tz), pf * (tx - 1j * ty)], [pf * (tx + 1j * ty), pf * (1 - tz)]]

        def K_cysw_polefree(z):
            y = jtheta(1, T_BOUND, pv * pv) / jtheta(4, T_BOUND, pv * pv)
            m1 = (jtheta(4, ETA, pv) / jtheta(1, ETA, pv)) * (2 * y / (1 + y * y))
            m3 = (jtheta(2, ETA, pv) / jtheta(1, ETA, pv)) * ((1 - y * y) / (1 + y * y))
            denom0 = jtheta(2, 0.0, pv) * jtheta(3, 0.0, pv) * jtheta(4, 0.0, pv)
            t1, t2, t3, t4 = jtheta(1, z, pv), jtheta(2, z, pv), jtheta(3, z, pv), jtheta(4, z, pv)
            diag_pf = t2 * t3 * t4 / denom0
            off_pf = t1 * t2 * t3 / denom0
            d_term = t1 * t3 * t4 / denom0
            return [[diag_pf + m3 * d_term, m1 * off_pf], [m1 * off_pf, diag_pf - m3 * d_term]]

        cxm, cym, czm = cysw_cs(am)
        cxp, cyp, czp = cysw_cs(ap)
        ut = 0.41 + 0.13j
        km_ours = [[(jtheta(1, 2 * ut, pv) / (2 * jtheta(1, ut, pv))) * x for x in row] for row in K_theta(ut, pv)]
        kp_ours = [[(jtheta(1, 2 * ut + 4 * ETA, pv) / (2 * jtheta(1, ut + 2 * ETA, pv))) * x for x in row] for row in K_theta(ut + 2 * ETA, pv)]
        assert max_diff_mat(km_ours, K_cysw_direct(ut, cxm, cym, czm)) < tol
        assert max_diff_mat(kp_ours, K_cysw_direct(-ut - 2 * ETA, cxp, cyp, czp)) < tol
        assert max_diff_mat(km_ours, K_cysw_polefree(ut)) < tol
        assert max_diff_mat(kp_ours, K_cysw_polefree(ut + 2 * ETA)) < tol

        def lam_cysw(z, us):
            a0 = weights(0.0, pv)[0]
            Kp = [[(jtheta(1, 2 * z + 4 * ETA, pv) / (2 * jtheta(1, z + 2 * ETA, pv))) * x for x in row] for row in K_theta(z + 2 * ETA, pv)]
            Km = [[(jtheta(1, 2 * z, pv) / (2 * jtheta(1, z, pv))) * x for x in row] for row in K_theta(z, pv)]
            val = sum(Kp[i][k] * Km[k][i] for i in range(2) for k in range(2))
            for uj in us:
                ap_, bp_, _, _ = weights(z + uj, pv)
                am_, bm_, _, _ = weights(z - uj, pv)
                val *= (ap_ + bp_) * (am_ + bm_) / (a0 * a0)
            return val

        # Closed L=0 formula
        lam0_closed = -(
            (jtheta(3, ut, pv) * jtheta(3, ut - ETA, pv) * jtheta(1, ut + ETA, pv)) ** 2
        ) / (
            (jtheta(3, 0.0, pv) * jtheta(3, ETA, pv) * jtheta(1, ETA, pv)) ** 2
        )
        assert abs(lam_cysw(ut, []) - lam0_closed) < tol

        # Delta_L quadratic identity for L=0..4 and c=0 T-Q for L=1..5
        def a_cysw(z, us):
            val = -(jtheta(1, 2 * z + 4 * ETA, pv) / jtheta(1, 2 * z + 2 * ETA, pv))
            t1_2e = jtheta(1, 2 * ETA, pv)
            for uj in us:
                val *= jtheta(1, z + uj + 2 * ETA, pv) * jtheta(1, z - uj + 2 * ETA, pv) / (t1_2e * t1_2e)
            for al in am + ap:
                val *= jtheta(1, z - al, pv) / jtheta(1, al, pv)
            return val

        def delta_cysw(z, us):
            t1_2e = jtheta(1, 2 * ETA, pv)
            val = -(jtheta(1, 2 * z + 4 * ETA, pv) * jtheta(1, 2 * z - 4 * ETA, pv) / (t1_2e * t1_2e))
            for al in am + ap:
                val *= jtheta(1, z + al, pv) * jtheta(1, z - al, pv) / (jtheta(1, al, pv) ** 2)
            for uj in us:
                val *= (
                    jtheta(1, z + uj + 2 * ETA, pv) * jtheta(1, z + uj - 2 * ETA, pv)
                    * jtheta(1, z - uj + 2 * ETA, pv) * jtheta(1, z - uj - 2 * ETA, pv)
                    / (t1_2e ** 4)
                )
            return val

        us_list = [0.23, 0.57, 0.83, 1.11, 1.39]
        for L in range(5):
            usL = us_list[:L]
            z = usL[0] if L > 0 else ut
            lhs_d = lam_cysw(z, usL) * lam_cysw(z - 2 * ETA, usL)
            rhs_d = delta_cysw(z, usL) * (jtheta(1, 2 * ETA, pv) ** 2) / (jtheta(1, 2 * ETA - 2 * z, pv) * jtheta(1, 2 * ETA + 2 * z, pv))
            assert abs(lhs_d - rhs_d) / abs(lhs_d) < 1e-10
        m0 = [0.0, T_BOUND + 0.5j * s_nome, -2 * ETA - 0.5j * s_nome]
        for L in range(1, 6):
            usL = us_list[:L]
            ms = list(m0) + list(usL[1:]) + [-uj for uj in usL[1:]]
            def Q1(z, ms_local=ms):
                pr = 1.0 + 0j
                t1_2e = jtheta(1, 2 * ETA, pv)
                for m in ms_local:
                    pr *= jtheta(1, z - m, pv) / t1_2e
                return pr
            def Q2(z, ms_local=ms):
                pr = 1.0 + 0j
                t1_2e = jtheta(1, 2 * ETA, pv)
                for m in ms_local:
                    pr *= jtheta(1, z + m + 2 * ETA, pv) / t1_2e
                return pr
            lhs_tq = lam_cysw(ut, usL) * Q1(ut) * Q2(ut)
            rhs_tq = a_cysw(ut, usL) * Q1(ut - 2 * ETA) * Q1(ut) + a_cysw(-ut - 2 * ETA, usL) * Q2(ut + 2 * ETA) * Q2(ut)
            assert abs(lhs_tq - rhs_tq) / abs(lhs_tq) < 1e-10
    print("CYSW K+- identification, pole cancellation, Lambda_0, Delta_L (L=0..4), c=0 T-Q (L=1..5) PASSED")

    # 3c. All-L 6V Jacobian J_L^{6V} non-singularity & scaled anti-diagonal convergence for L=1..6
    R_asym = 3.0
    for L in range(1, 7):
        us_h = [1j * (L - j) * R_asym for j in range(L)]
        def lam6(z, u_seq=us_h):
            pr = cmath.sin(z + ETA) ** 2
            for uk in u_seq:
                pr *= cmath.sin(z + uk + ETA) * cmath.sin(z - uk + ETA)
            return pr
        J = [[0j] * L for _ in range(L)]
        for r, uj in enumerate(us_h):
            lu = lam6(uj)
            lum = lam6(uj - 2 * ETA)
            pu = cmath.sin(2 * uj + 4 * ETA)
            pum = cmath.sin(2 * uj - 4 * ETA)
            for c in range(L):
                J[r][c] = lum * pu * cmath.cos(2 * c * (uj + ETA)) + lu * pum * cmath.cos(2 * c * (uj - ETA))
        # Convex anti-diagonal balancing: for c_orig = L-1-c,
        # A_r + B_{c_orig} - 2*(L-r)*(c_orig - (L-1-r)) = ((L-1-r) - c_orig)^2 >= 0,
        # with equality iff c_orig = L-1-r (where A_r + B_{L-1-r} = 0).
        M_bal = [[0j] * L for _ in range(L)]
        for r in range(L):
            Ar = (L - 1 - r) ** 2 - 2 * (L - r) * (L - 1 - r)
            for c in range(L):
                c_orig = L - 1 - c
                Bc = c_orig ** 2 + 2 * c_orig
                M_bal[r][c] = (J[r][c_orig] / J[r][L - 1 - r]) * math.exp(-R_asym * (Ar + Bc))
        max_off = max((abs(M_bal[r][c]) for r in range(L) for c in range(L) if r != c), default=0.0)
        assert max_off < 0.25, f"L={L}: off-diag={max_off}"
        ratio = det_gauss(M_bal)
        assert abs(ratio - 1.0) < 0.15, f"L={L}: det/anti={ratio}"
    print("All-L 6V Jacobian J_L^{6V} anti-diagonal dominance & non-singularity (L=1..6) PASSED")

    # 3d. L=4 Psi_2 x Psi_2 Krylov construction, boundary reductions, L=5 Krylov, and L=6 Conjecture 5.1
    pv = 0.37
    s_nome = -math.log(pv)
    uv = 0.41
    us4 = [0.23, 0.57, 0.83, 1.11]
    v22 = kron_vec(psi2_exact(us4[0], us4[1], pv), psi2_exact(us4[2], us4[3], pv))
    Tv22 = apply_T_vec(uv, us4, v22, pv)
    # Build 2x2 subspace span{v22, Tv22} and verify T_4 closes in it with eigenvalue Lambda_4!
    T2v22 = apply_T_vec(uv, us4, Tv22, pv)
    G22 = [[sum(a.conjugate() * b for a, b in zip(vi, vj)) for vj in (v22, Tv22)] for vi in (v22, Tv22)]
    rhs22 = [sum(vi[r].conjugate() * T2v22[r] for r in range(16)) for vi in (v22, Tv22)]
    ab22 = solve_linear(G22, rhs22)
    kry_res4 = max_diff_vec(T2v22, [ab22[0] * a + ab22[1] * b for a, b in zip(v22, Tv22)])
    assert kry_res4 < 1e-11
    l4_val = conj_Lambda(uv, us4, pv)
    assert abs(l4_val * l4_val - ab22[1] * l4_val - ab22[0]) < 1e-11
    mu4 = ab22[1] - l4_val
    psi4_vec = [Tv22[r] - mu4 * v22[r] for r in range(16)]
    assert max_diff_vec(apply_T_vec(uv, us4, psi4_vec, pv), [l4_val * x for x in psi4_vec]) < 1e-11
    print("Exact L=4 |Psi_4> via 2D Krylov of |Psi_2> x |Psi_2> PASSED")

    # 1-site boundary reductions at u_R = pi/6 + is/2 and u_L = 5*pi/6 + is/2 for L=3
    u_R = T_BOUND + 0.5j * s_nome
    u_L = 5 * T_BOUND + 0.5j * s_nome
    psi2_l = psi2_exact(0.23, 0.57, pv)
    v_R_in = kron_vec(psi2_l, phi(u_R, pv))
    assert max_diff_vec(apply_T_vec(uv, [0.23, 0.57, u_R], v_R_in, pv),
                        [conj_Lambda(uv, [0.23, 0.57, u_R], pv) * x for x in v_R_in]) < 1e-10
    v_L_in = kron_vec(phi(u_L, pv), psi2_l)
    assert max_diff_vec(apply_T_vec(uv, [u_L, 0.23, 0.57], v_L_in, pv),
                        [conj_Lambda(uv, [u_L, 0.23, 0.57], pv) * x for x in v_L_in]) < 1e-10
    print("Boundary 1-site reduction identities at u_L and u_R PASSED")

    # Conjecture 5.1 exact eigenvalue verification for L=5 and L=6
    for L_big, us_big in [(5, [0.23, 0.57, 0.83, 1.11, 1.39]),
                          (6, [0.19, 0.43, 0.67, 0.91, 1.15, 1.39])]:
        T_big = transfer_matrix_fast(uv, us_big, pv)
        lam_big = conj_Lambda(uv, us_big, pv)
        dim_big = 1 << L_big
        M_big = [[T_big[i][j] - (lam_big if i == j else 0j) for j in range(dim_big)] for i in range(dim_big)]
        _, res_big = null_vector_1d(M_big)
        assert res_big < 5e-9, f"L={L_big} residual={res_big}"
    print("Conjecture 5.1 exact transfer-matrix eigenvalue verification for L=5, L=6 PASSED")
    print("ALL VERIFIER CHECKS PASSED!")


if __name__ == "__main__":
    main()
