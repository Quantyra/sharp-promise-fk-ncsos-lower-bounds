#!/usr/bin/env python3
"""Exact Zero-Float Pure-Stdlib Verifier for the Standalone Preprint:
"A Three-Architecture Classification of Sharp-Promise Feynman-Kitaev ncSoS
Hierarchies: Constant-Degree Collapse of Reversible and Mirror-GHZ Circuits
Versus Unconditional Linear Work-Degree Lower Bounds" (v1.0.0).

Pure Python 3 standard library only; ZERO floating-point or complex literals or
direct ast.Name calls, ZERO true divisions (ast.Div), ZERO exponentiations
(ast.Pow or pow()), and ZERO bare assert statements; exact rational
(fractions.Fraction), exact cyclotomic Q(zeta_8), exact rational pivoted LDL^T
PSD certification, and both AST and bytecode (`dis`, covering Python 3.11+
BINARY_OP and legacy Python 3.10 division/power opcodes) self-audits (with
negative regression fixtures and a bootstrap fail-closed sentinel) throughout.
Must exit 0 identically under both Python 3.13.7 and Python 3.14.10 with
`-O -u -B -W error` and `-u -B -W error`.

Epistemic Honesty Boundary:
- formal_coverage = 0 (no Lean/Coq/Isabelle kernel certification claimed).
- Ordinary total-language BPP versus BQP remains STRICTLY OPEN; sharp-promise
  (beta = +/-1) verification is a restricted decision problem.
- The 10 self-contained modules (Check 00 through Check 09) verify concrete
  finite witnesses, exact algebraic identities, ordered-word replays,
  combinatorial/spectral expansion bounds, selected principal submatrices,
  and structural controls supporting Theorems 1-8, Corollary 1, and
  Proposition 1 (Check 04 and Check 05 intentionally use modified active-set
  cutoffs and selected/condensed bases outside the asymptotic theorem range as
  finite structural controls, and Check 08 evaluates K_{5,5} Hamiltonian
  energy/frame transfer without building a PSD submatrix); universal
  quantification over infinite circuit and graph families is established by the
  proofs in manuscript.tex.
"""

import ast
import dis
import sys
import types
from fractions import Fraction
from hashlib import sha256
from os.path import abspath
from time import monotonic_ns

PREPRINT_METADATA = {
    "title": (
        "A Three-Architecture Classification of Sharp-Promise Feynman-Kitaev ncSoS "
        "Hierarchies: Constant-Degree Collapse of Reversible and Mirror-GHZ Circuits "
        "Versus Unconditional Linear Work-Degree Lower Bounds"
    ),
    "version": "1.0.0",
    "formal_coverage": 0,
    "ordinary_bpp_vs_bqp": "STRICTLY_OPEN",
    "external_premises_thm6": "NONE_ZERO_PREMISE_ALL_N",
    "external_premises_thm4_thm7": "PARAMETRIC_IN_CHEEGER_h_G_STANDARD_EXPANDER_EXISTENCE_FOR_OMEGA_N",
    "external_premises_thm5_thm8": (
        "PARAMETRIC_IN_CHEEGER_h_G_PLUS_BRAVYI_ET_AL_2018_PROP1_EQ31_FOR_EXTENSIVE_EXTENT"
    ),
    "serial_stage1_H_variant": "OPEN_EXPLICITLY_DISCLOSED",
}

_CHECK_COUNT = 0


def check(cond, label):
    """Fail-closed check helper replacing bare assert statements."""
    global _CHECK_COUNT
    if type(cond) is not bool:
        raise RuntimeError(f"CHECK_NON_BOOL [{label}]: got {type(cond).__name__}")
    if not cond:
        raise RuntimeError(f"CHECK_FAILED [{label}]")
    _CHECK_COUNT += 1


def _bootstrap_check_guard():
    """Deliberately failing sentinel proving check() stays active under `-O`."""
    raised = False
    try:
        check(False, "bootstrap_fail_closed_sentinel")
    except RuntimeError:
        raised = True
    if not raised:
        raise RuntimeError("check() failed to raise RuntimeError on False")


# ============================================================================
# Shared Exact Algebraic Primitives: Q(zeta_8), Exact Rational Division,
# Pivoted LDL^T PSD Certification, Tridiagonal LDL^T, Hermitian Real-Block
# Embedding, Pauli Algebra, Matrix Arithmetic, and Exact Statevector Helpers
# ============================================================================

class Q8:
    """Exact cyclotomic field Q(zeta_8) = Q[z]/(z^4 + 1), where z = e^{i*pi/4}.
    Identities: i = z^2, sqrt(2) = z - z^3, 1/sqrt(2) = (1/2)z - (1/2)z^3.
    Conjugation: conj(z) = -z^3, conj(z^2) = -z^2, conj(z^3) = -z.
    """
    __slots__ = ("a", "b", "c", "d")

    def __init__(self, a=0, b=0, c=0, d=0):
        self.a = a if type(a) is Fraction else Fraction(a)
        self.b = b if type(b) is Fraction else Fraction(b)
        self.c = c if type(c) is Fraction else Fraction(c)
        self.d = d if type(d) is Fraction else Fraction(d)

    def __eq__(self, o):
        if type(o) is Q8:
            return (
                self.a == o.a and self.b == o.b
                and self.c == o.c and self.d == o.d
            )
        if type(o) is int or type(o) is Fraction:
            return (
                self.a == o and self.b == 0
                and self.c == 0 and self.d == 0
            )
        return False

    def __neg__(self):
        return Q8(-self.a, -self.b, -self.c, -self.d)

    def __add__(self, o):
        if type(o) is Q8:
            return Q8(self.a + o.a, self.b + o.b, self.c + o.c, self.d + o.d)
        f = o if type(o) is Fraction else Fraction(o)
        return Q8(self.a + f, self.b, self.c, self.d)

    def __sub__(self, o):
        if type(o) is Q8:
            return Q8(self.a - o.a, self.b - o.b, self.c - o.c, self.d - o.d)
        f = o if type(o) is Fraction else Fraction(o)
        return Q8(self.a - f, self.b, self.c, self.d)

    def __mul__(self, o):
        if type(o) is Q8:
            a0, a1, a2, a3 = self.a, self.b, self.c, self.d
            b0, b1, b2, b3 = o.a, o.b, o.c, o.d
            return Q8(
                a0 * b0 - a1 * b3 - a2 * b2 - a3 * b1,
                a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2,
                a0 * b2 + a1 * b1 + a2 * b0 - a3 * b3,
                a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0,
            )
        f = o if type(o) is Fraction else Fraction(o)
        return Q8(self.a * f, self.b * f, self.c * f, self.d * f)

    def conj(self):
        return Q8(self.a, -self.d, -self.c, -self.b)

    def is_zero(self):
        return self.a == 0 and self.b == 0 and self.c == 0 and self.d == 0

    def is_real_rational(self):
        return self.b == 0 and self.c == 0 and self.d == 0

    def is_real_qsqrt2(self):
        return self.c == 0 and self.b == -self.d

    def as_qsqrt2_pos(self):
        """Exact positivity test for a + b*sqrt(2) in Q(sqrt(2)) subset Q(zeta_8)."""
        check(self.is_real_qsqrt2(), "q8_is_real_qsqrt2")
        a = self.a
        b = self.b
        if a > 0 and b >= 0:
            return True
        if a <= 0 and b <= 0:
            return False
        if a > 0 and b < 0:
            return a * a > 2 * b * b
        return 2 * b * b > a * a

    def as_qsqrt2_nonneg(self):
        if self.is_zero():
            return True
        return self.as_qsqrt2_pos()

    def inv_qsqrt2(self):
        """Exact inverse of nonzero a + b*sqrt(2) in Q(sqrt(2))."""
        check(self.is_real_qsqrt2(), "q8_inv_real_qsqrt2")
        check(not self.is_zero(), "q8_inv_nonzero")
        a = self.a
        b = self.b
        denom = a * a - 2 * b * b
        check(denom != 0, "q8_inv_denom_nonzero")
        inv_d = Fraction(denom.denominator, denom.numerator)
        na = a * inv_d
        nb = (-b) * inv_d
        return Q8(na, nb, 0, -nb)

    def __repr__(self):
        return f"Q8({self.a},{self.b},{self.c},{self.d})"


Q8_ZERO = Q8(0)
Q8_ONE = Q8(1)
Q8_MONE = Q8(-1)
Q8_I = Q8(0, 0, 1, 0)
Q8_MI = Q8(0, 0, -1, 0)
Q8_Z = Q8(0, 1, 0, 0)
Q8_ZINV = Q8(0, 0, 0, -1)
Q8_SQRT2 = Q8(0, 1, 0, -1)
Q8_ISQRT2 = Q8(0, Fraction(1, 2), 0, Fraction(-1, 2))
Q8_HALF = Q8(Fraction(1, 2))
Q8_POW_I = (Q8_ONE, Q8_I, Q8_MONE, Q8_MI)

H_Q8 = ((Q8_ISQRT2, Q8_ISQRT2), (Q8_ISQRT2, -Q8_ISQRT2))
X_Q8 = ((Q8_ZERO, Q8_ONE), (Q8_ONE, Q8_ZERO))
Z_Q8 = ((Q8_ONE, Q8_ZERO), (Q8_ZERO, Q8_MONE))
S_Q8 = ((Q8_ONE, Q8_ZERO), (Q8_ZERO, Q8_I))
T_Q8 = ((Q8_ONE, Q8_ZERO), (Q8_ZERO, Q8_Z))
TDG_Q8 = ((Q8_ONE, Q8_ZERO), (Q8_ZERO, Q8_ZINV))


def frac_div(a, b):
    """Exact rational division without using ast.Div (/)."""
    fa = a if type(a) is Fraction else Fraction(a)
    fb = b if type(b) is Fraction else Fraction(b)
    if fb == 0:
        raise ZeroDivisionError("exact rational division by zero")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def certify_psd_ldlt(mat, strict=False, label="ldlt"):
    """Exact rational pivoted LDL^T PSD certification (zero floats).
    Accepts a symmetric matrix of int/Fraction. Returns (is_psd, rank, diag_list).
    """
    n = len(mat)
    A = [
        [mat[i][j] if type(mat[i][j]) is Fraction else Fraction(mat[i][j]) for j in range(n)]
        for i in range(n)
    ]
    for i in range(n):
        for j in range(i + 1, n):
            check(A[i][j] == A[j][i], f"{label}_symmetric_{i}_{j}")

    diag = []
    rank = 0
    for k in range(n):
        piv = -1
        for i in range(k, n):
            if A[i][i] < 0:
                return (False, rank, diag)
            if A[i][i] > 0 and piv == -1:
                piv = i
        if piv == -1:
            for i in range(k, n):
                for j in range(i + 1, n):
                    if A[i][j] != 0:
                        return (False, rank, diag)
            if strict:
                return (False, rank, diag)
            for _ in range(k, n):
                diag.append(Fraction(0))
            return (True, rank, diag)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            for i in range(n):
                A[i][k], A[i][piv] = A[i][piv], A[i][k]
        dk = A[k][k]
        diag.append(dk)
        rank += 1
        inv_dk = frac_div(1, dk)
        row_k = A[k]
        for i in range(k + 1, n):
            lik = row_k[i]
            if lik != 0:
                factor = lik * inv_dk
                row_i = A[i]
                for j in range(i, n):
                    r_kj = row_k[j]
                    if r_kj != 0:
                        val = row_i[j] - factor * r_kj
                        row_i[j] = val
                        A[j][i] = val
    if strict and rank < n:
        return (False, rank, diag)
    return (True, rank, diag)


def tridiag_ldlt_exact(diag_vals, off_vals):
    """Exact rational LDL^T for symmetric tridiagonal matrix:
    M = sum_{t=0}^{L-1} d_t (e_t + l_t e_{t+1})(e_t + l_t e_{t+1})^T + d_L e_L e_L^T.
    Returns (d_list, l_list) verifying all d_t > 0.
    """
    m = len(diag_vals)
    d = [Fraction(0)] * m
    ell = [Fraction(0)] * (m - 1)
    d[0] = Fraction(diag_vals[0])
    check(d[0] > 0, "tridiag_d0_pos")
    for t in range(m - 1):
        ell[t] = frac_div(off_vals[t], d[t])
        d[t + 1] = Fraction(diag_vals[t + 1]) - d[t] * ell[t] * ell[t]
        check(d[t + 1] > 0, f"tridiag_d_{t + 1}_pos")
    return d, ell


def hermitian_to_real_block(mat_re, mat_im):
    """Convert Hermitian M = A + i B (A^T = A, B^T = -B) to 2N x 2N real symmetric
    block matrix [[A, -B], [B, A]], which is PSD iff M is Hermitian PSD.
    """
    n = len(mat_re)
    out = [[Fraction(0)] * (2 * n) for _ in range(2 * n)]
    for i in range(n):
        for j in range(n):
            a = mat_re[i][j]
            b = mat_im[i][j]
            out[i][j] = a
            out[i + n][j + n] = a
            out[i][j + n] = -b
            out[i + n][j] = b
    return out


# Hermitian Pauli representation: (x_mask, z_mask) -> i^{pop(x&z)} X^x Z^z
def pauli_weight(x_mask, z_mask):
    return (x_mask | z_mask).bit_count()


def pauli_mul(p1, p2):
    """Multiply two Hermitian Paulis (x1, z1) * (x2, z2) = i^phase * (x3, z3)."""
    x1, z1 = p1
    x2, z2 = p2
    x3 = x1 ^ x2
    z3 = z1 ^ z2
    ph = (
        (x1 & z1).bit_count()
        + (x2 & z2).bit_count()
        - (x3 & z3).bit_count()
        + 2 * (z1 & x2).bit_count()
    ) & 3
    return ph, (x3, z3)


def pauli_comm_sign(p1, p2):
    """Return 0 if commuting, 1 if anticommuting."""
    x1, z1 = p1
    x2, z2 = p2
    return ((x1 & z2).bit_count() ^ (z1 & x2).bit_count()) & 1


def apply_pauli_to_basis(p, s):
    """Apply Hermitian Pauli (x, z) to computational basis integer |s>.
    Returns (phase_pow_i in 0..3, new_basis_int).
    """
    x, z = p
    ph = ((x & z).bit_count() + 2 * (z & s).bit_count()) & 3
    return ph, s ^ x


def mul_pair_by_i_pow(pair, ph):
    """Multiply Gaussian rational (re, im) by i^{ph mod 4}."""
    r, im = pair
    p = ph & 3
    if p == 0:
        return (r, im)
    if p == 1:
        return (-im, r)
    if p == 2:
        return (-r, -im)
    return (im, -r)


def mat_mul_dense(A, B, use_q8=False):
    m = len(A)
    k = len(B)
    p = len(B[0])
    zero = Q8_ZERO if use_q8 else Fraction(0)
    C = [[zero] * p for _ in range(m)]
    for i in range(m):
        row_a = A[i]
        row_c = C[i]
        for t in range(k):
            v = row_a[t]
            if (v.is_zero() if use_q8 else v == 0):
                continue
            row_b = B[t]
            for j in range(p):
                b = row_b[j]
                if not (b.is_zero() if use_q8 else b == 0):
                    row_c[j] = row_c[j] + v * b
    return C


def mat_dagger(A, use_q8=False):
    m = len(A)
    n = len(A[0])
    if use_q8:
        return [[A[j][i].conj() for j in range(m)] for i in range(n)]
    return [[A[j][i] for j in range(m)] for i in range(n)]


def add_sos_term(acc, weight, S, use_q8=False):
    """Add weight * (S^dag S) into dense square matrix acc."""
    rows = len(S)
    cols = len(S[0])
    for r in range(rows):
        row = S[r]
        nz = [c for c in range(cols) if not (row[c].is_zero() if use_q8 else row[c] == 0)]
        for ci in nz:
            vc = row[ci].conj() if use_q8 else row[ci]
            wv = vc * weight
            acc_i = acc[ci]
            for cj in nz:
                acc_i[cj] = acc_i[cj] + wv * row[cj]


def operator_max_pauli_weight(mat, n, use_q8=False):
    """Exact maximum Pauli weight of a 2^n x 2^n operator via Walsh-Pauli transform."""
    dim = 1 << n
    max_w = 0
    for xm in range(dim):
        for zm in range(dim):
            if use_q8:
                acc = Q8_ZERO
                for s in range(dim):
                    ph, s2 = apply_pauli_to_basis((xm, zm), s)
                    v = mat[s2][s]
                    if not v.is_zero():
                        acc = acc + v * Q8_POW_I[(-ph) & 3]
                nz = not acc.is_zero()
            else:
                acc_re = Fraction(0)
                acc_im = Fraction(0)
                for s in range(dim):
                    ph, s2 = apply_pauli_to_basis((xm, zm), s)
                    v = mat[s2][s]
                    if v == 0:
                        continue
                    rph = (-ph) & 3
                    if rph == 0:
                        acc_re = acc_re + v
                    elif rph == 1:
                        acc_im = acc_im + v
                    elif rph == 2:
                        acc_re = acc_re - v
                    else:
                        acc_im = acc_im - v
                nz = (acc_re != 0) or (acc_im != 0)
            if nz:
                w = pauli_weight(xm, zm)
                if w > max_w:
                    max_w = w
    return max_w


def pauli_mat_q8_lsb(n, p):
    """Build exact 2^n x 2^n matrix of Hermitian Pauli (x_mask, z_mask) (LSB=q0) in Q8."""
    dim = 1 << n
    M = [[Q8_ZERO] * dim for _ in range(dim)]
    for s in range(dim):
        ph, s2 = apply_pauli_to_basis(p, s)
        M[s2][s] = Q8_POW_I[ph]
    return M


def expand_pauli_dict_q8(M, n):
    """Exact Pauli expansion of 2^n x 2^n Q8 matrix M in Hermitian Pauli basis."""
    dim = 1 << n
    out = {}
    for xm in range(dim):
        for zm in range(dim):
            acc = Q8_ZERO
            for s in range(dim):
                ph, s2 = apply_pauli_to_basis((xm, zm), s)
                v = M[s2][s]
                if not v.is_zero():
                    acc = acc + v * Q8_POW_I[(-ph) & 3]
            if not acc.is_zero():
                out[(xm, zm)] = acc * Fraction(1, dim)
    return out


def build_mat_from_pauli_terms_lsb(n, terms_q8):
    """Build dense 2^n x 2^n Q8 matrix from list of (xm, zm, coeff_Q8) (LSB=q0)."""
    dim = 1 << n
    M = [[Q8_ZERO] * dim for _ in range(dim)]
    for xm, zm, coeff in terms_q8:
        for s in range(dim):
            ph, s2 = apply_pauli_to_basis((xm, zm), s)
            M[s2][s] = M[s2][s] + coeff * Q8_POW_I[ph]
    return M


# Exact Q8 statevector helpers (MSB = qubit 0 = 1 << (n - 1); used in Checks 01-03 & 05-06)
def sv_apply_1q(state, n, q, mat):
    dim = 1 << n
    out = [Q8_ZERO] * dim
    bit = 1 << (n - 1 - q)
    m00, m01 = mat[0]
    m10, m11 = mat[1]
    for x in range(dim):
        if (x & bit) == 0:
            x1 = x | bit
            v0 = state[x]
            v1 = state[x1]
            out[x] = m00 * v0 + m01 * v1
            out[x1] = m10 * v0 + m11 * v1
    return out


def sv_apply_cnot(state, n, c, t):
    dim = 1 << n
    out = list(state)
    bc = 1 << (n - 1 - c)
    bt = 1 << (n - 1 - t)
    for x in range(dim):
        if (x & bc) and ((x & bt) == 0):
            x1 = x | bt
            out[x], out[x1] = state[x1], state[x]
    return out


def sv_apply_cz(state, n, a, b):
    dim = 1 << n
    out = list(state)
    ba = 1 << (n - 1 - a)
    bb = 1 << (n - 1 - b)
    for x in range(dim):
        if (x & ba) and (x & bb):
            out[x] = -state[x]
    return out


def sv_apply_ccz(state, n, a, b, c):
    dim = 1 << n
    out = list(state)
    ba = 1 << (n - 1 - a)
    bb = 1 << (n - 1 - b)
    bc = 1 << (n - 1 - c)
    for x in range(dim):
        if (x & ba) and (x & bb) and (x & bc):
            out[x] = -state[x]
    return out


def sv_apply_toffoli(state, n, a, b, c):
    dim = 1 << n
    out = list(state)
    ba = 1 << (n - 1 - a)
    bb = 1 << (n - 1 - b)
    bc = 1 << (n - 1 - c)
    for x in range(dim):
        if (x & ba) and (x & bb) and ((x & bc) == 0):
            x1 = x | bc
            out[x], out[x1] = state[x1], state[x]
    return out


def sv_expect_z0(state, n):
    """Exact <psi|Z_0|psi> in Q8 (MSB = qubit 0)."""
    dim = 1 << n
    b0 = 1 << (n - 1)
    acc = Q8_ZERO
    for x in range(dim):
        p = state[x].conj() * state[x]
        if x & b0:
            acc = acc - p
        else:
            acc = acc + p
    return acc


def sv_pauli_expect(state, n, x_mask, z_mask):
    """Exact <psi|P|psi> in Q8 for Hermitian Pauli (x_mask, z_mask)."""
    dim = 1 << n
    acc = Q8_ZERO
    for s in range(dim):
        vs = state[s]
        if vs.is_zero():
            continue
        ph, s2 = apply_pauli_to_basis((x_mask, z_mask), s)
        acc = acc + state[s2].conj() * vs * Q8_POW_I[ph]
    return acc


def sv_stabilizer_renyi2_inv(state, n):
    """Exact 2^{-M_2(|psi>)} = (1/2^n) sum_{P in P_n} <psi|P|psi>^4 in Q8.
    Equals 1 iff |psi> is a stabilizer state; strictly < 1 iff non-stabilizer magic state.
    """
    dim = 1 << n
    acc = Q8_ZERO
    for xm in range(dim):
        for zm in range(dim):
            ev = sv_pauli_expect(state, n, xm, zm)
            ev2 = ev * ev
            acc = acc + ev2 * ev2
    return acc * Fraction(1, dim)


# Exact Q8 statevector helpers (LSB = qubit 0 = bit 0; used in Checks 07-09)
def sv_apply_1q_lsb(state, n, q, mat):
    dim = 1 << n
    out = [Q8_ZERO] * dim
    bit = 1 << q
    m00, m01 = mat[0]
    m10, m11 = mat[1]
    for x in range(dim):
        if (x & bit) == 0:
            x1 = x | bit
            v0 = state[x]
            v1 = state[x1]
            out[x] = m00 * v0 + m01 * v1
            out[x1] = m10 * v0 + m11 * v1
    return out


def sv_apply_cnot_lsb(state, n, c, t):
    dim = 1 << n
    out = list(state)
    bc = 1 << c
    bt = 1 << t
    for x in range(dim):
        if (x & bc) and ((x & bt) == 0):
            x1 = x | bt
            out[x], out[x1] = state[x1], state[x]
    return out


def sv_apply_xcnot_lsb(state, n, e, v, flip_x=False):
    """Apply exact pure-rational 2-qubit Clifford XCNOT_{e->v} = (H_e x I_v) CNOT_{e->v} (H_e x I_v),
    optionally composed on the left with X_v (if flip_x=True).
    """
    dim = 1 << n
    out = [Q8_ZERO] * dim
    be = 1 << e
    bv = 1 << v
    half = Q8_HALF
    for x in range(dim):
        if (x & be) == 0 and (x & bv) == 0:
            s00 = x
            s10 = x | be
            s01 = x | bv
            s11 = x | be | bv
            a00, a10, a01, a11 = state[s00], state[s10], state[s01], state[s11]
            r00 = (a00 + a10 + a01 - a11) * half
            r10 = (a00 + a10 - a01 + a11) * half
            r01 = (a00 - a10 + a01 + a11) * half
            r11 = (-a00 + a10 + a01 + a11) * half
            if flip_x:
                out[s00], out[s01] = r01, r00
                out[s10], out[s11] = r11, r10
            else:
                out[s00], out[s01] = r00, r01
                out[s10], out[s11] = r10, r11
    return out


def sv_apply_xtoffoli_lsb(state, n, b_q, c_q, v_q):
    """Apply exact pure-rational 3-qubit NON-CLIFFORD gate
    XToffoli_{b,c->v} = (H_b x H_c x I_v) Toffoli_{b,c->v} (H_b x H_c x I_v).
    """
    dim = 1 << n
    out = [Q8_ZERO] * dim
    bb = 1 << b_q
    bc = 1 << c_q
    bv = 1 << v_q
    qtr = Q8(Fraction(1, 4))
    for x in range(dim):
        if (x & bb) == 0 and (x & bc) == 0 and (x & bv) == 0:
            idx = [
                x | (bb if b else 0) | (bc if c else 0) | (bv if v else 0)
                for b in (0, 1) for c in (0, 1) for v in (0, 1)
            ]
            amps = [state[k] for k in idx]
            for b in (0, 1):
                for c in (0, 1):
                    for v in (0, 1):
                        i_same = (b << 2) | (c << 1) | v
                        i_xb = ((b ^ 1) << 2) | (c << 1) | v
                        i_xc = (b << 2) | ((c ^ 1) << 1) | v
                        i_xbc = ((b ^ 1) << 2) | ((c ^ 1) << 1) | v
                        iv_same = (b << 2) | (c << 1) | (v ^ 1)
                        iv_xb = ((b ^ 1) << 2) | (c << 1) | (v ^ 1)
                        iv_xc = (b << 2) | ((c ^ 1) << 1) | (v ^ 1)
                        iv_xbc = ((b ^ 1) << 2) | ((c ^ 1) << 1) | (v ^ 1)
                        val = (
                            amps[i_same] * 3 + amps[i_xb] + amps[i_xc] - amps[i_xbc]
                            + amps[iv_same] - amps[iv_xb] - amps[iv_xc] + amps[iv_xbc]
                        ) * qtr
                        out[idx[i_same]] = val
    return out


def sv_apply_ccz_lsb(state, n, a, b, c):
    dim = 1 << n
    out = list(state)
    ba = 1 << a
    bb = 1 << b
    bc = 1 << c
    for x in range(dim):
        if (x & ba) and (x & bb) and (x & bc):
            out[x] = -state[x]
    return out


def sv_expect_zq_lsb(state, n, q):
    dim = 1 << n
    bq = 1 << q
    acc = Q8_ZERO
    for x in range(dim):
        p = state[x].conj() * state[x]
        if x & bq:
            acc = acc - p
        else:
            acc = acc + p
    return acc


def build_fk_hamiltonian_dense(n, gates_mats, use_q8=False):
    """Build exact dense Feynman-Kitaev Hamiltonian H_C = H_in + H_prop + H_out
    on (2^n) * (L + 1) Hilbert space, indexed by t * dim + x (MSB = qubit 0).
    """
    dim = 1 << n
    L = len(gates_mats)
    tot = dim * (L + 1)
    zero = Q8_ZERO if use_q8 else Fraction(0)
    half = Q8_HALF if use_q8 else Fraction(1, 2)
    one = Q8_ONE if use_q8 else Fraction(1)
    H = [[zero] * tot for _ in range(tot)]

    for x in range(dim):
        wt = x.bit_count()
        if wt:
            H[x][x] = H[x][x] + (Q8(wt) if use_q8 else Fraction(wt))

    b0 = 1 << (n - 1)
    base_L = L * dim
    for x in range(dim):
        if x & b0:
            H[base_L + x][base_L + x] = H[base_L + x][base_L + x] + one

    for t in range(1, L + 1):
        U = gates_mats[t - 1]
        bt = t * dim
        bp = (t - 1) * dim
        for x in range(dim):
            H[bt + x][bt + x] = H[bt + x][bt + x] + half
            H[bp + x][bp + x] = H[bp + x][bp + x] + half
        for r in range(dim):
            for c in range(dim):
                v = U[r][c]
                if (v.is_zero() if use_q8 else v == 0):
                    continue
                H[bt + r][bp + c] = H[bt + r][bp + c] - v * half
                vc = v.conj() if use_q8 else v
                H[bp + c][bt + r] = H[bp + c][bt + r] - vc * half
    return H


def build_bidiagonal_clock_lift_sos(dim, gates_mats, mu_in, lam_sos, use_q8=False):
    """Exact Universal Bidiagonal Clock-Lift Lemma (Theorem 2(b)):
    Requires L >= 1 (with L = 0 handled separately), unitary gates U_t^dag U_t = I,
    and strictly positive tridiagonal LDL^T pivots d_0, ..., d_L > 0.
    Decomposes H_prop + mu_in * (I x |0><0|) - lam_sos * I into
      sum_{t=0}^{L-1} d_t (S_t^clock)^dag S_t^clock + d_L (I x |L><L|)^dag (I x |L><L|),
    where S_t^clock = U_{t+1} x |t+1><t| + l_t I x |t+1><t+1| has work-degree <= deg(U_{t+1}).
    """
    L = len(gates_mats)
    zero = Q8_ZERO if use_q8 else Fraction(0)
    one = Q8_ONE if use_q8 else Fraction(1)
    if L == 0:
        rem = Fraction(mu_in) - Fraction(lam_sos)
        check(rem > 0, "clock_lift_L0_pos")
        I_only = [[one if r == c else zero for c in range(dim)] for r in range(dim)]
        return [(rem, I_only)]

    check(L >= 1, "clock_lift_L_ge_1")
    I_dim = [[one if r == c else zero for c in range(dim)] for r in range(dim)]
    for gi, U in enumerate(gates_mats):
        check(len(U) == dim and len(U[0]) == dim, f"clock_lift_dim_g{gi}")
        prod_u = mat_mul_dense(mat_dagger(U, use_q8=use_q8), U, use_q8=use_q8)
        check(prod_u == I_dim, f"clock_lift_unitary_g{gi}")

    diag_vals = [Fraction(0)] * (L + 1)
    for t in range(L + 1):
        base = Fraction(1, 2) if (t == 0 or t == L) else Fraction(1)
        if t == 0:
            base = base + mu_in
        diag_vals[t] = base - lam_sos
    off_vals = [Fraction(-1, 2)] * L
    d_list, l_list = tridiag_ldlt_exact(diag_vals, off_vals)
    for t_p, d_p in enumerate(d_list):
        check(d_p > 0, f"clock_lift_strict_pos_pivot_{t_p}")

    tot = dim * (L + 1)
    terms = []
    for t in range(L):
        U = gates_mats[t]
        lt = Q8(l_list[t]) if use_q8 else l_list[t]
        S = [[zero] * tot for _ in range(dim)]
        bt = t * dim
        bn = (t + 1) * dim
        for r in range(dim):
            for c in range(dim):
                S[r][bt + c] = U[r][c]
            S[r][bn + r] = lt
        terms.append((d_list[t], S))
    S_end = [[zero] * tot for _ in range(dim)]
    bL = L * dim
    for r in range(dim):
        S_end[r][bL + r] = one
    terms.append((d_list[L], S_end))
    return terms


def make_gate_mat_rat(n, kind, qubits):
    """Exact rational unitary matrix on 2^n for X, Z, CNOT, CZ, CCZ, TOFF, H2 (MSB=q0)."""
    dim = 1 << n
    M = [[Fraction(0)] * dim for _ in range(dim)]
    if kind == "X":
        b = 1 << (n - 1 - qubits[0])
        for x in range(dim):
            M[x ^ b][x] = Fraction(1)
    elif kind == "Z":
        b = 1 << (n - 1 - qubits[0])
        for x in range(dim):
            M[x][x] = Fraction(-1) if (x & b) else Fraction(1)
    elif kind == "CNOT":
        bc = 1 << (n - 1 - qubits[0])
        bt = 1 << (n - 1 - qubits[1])
        for x in range(dim):
            y = (x ^ bt) if (x & bc) else x
            M[y][x] = Fraction(1)
    elif kind == "CZ":
        ba = 1 << (n - 1 - qubits[0])
        bb = 1 << (n - 1 - qubits[1])
        for x in range(dim):
            M[x][x] = Fraction(-1) if ((x & ba) and (x & bb)) else Fraction(1)
    elif kind == "CCZ":
        ba = 1 << (n - 1 - qubits[0])
        bb = 1 << (n - 1 - qubits[1])
        bc = 1 << (n - 1 - qubits[2])
        for x in range(dim):
            M[x][x] = Fraction(-1) if ((x & ba) and (x & bb) and (x & bc)) else Fraction(1)
    elif kind == "TOFF":
        ba = 1 << (n - 1 - qubits[0])
        bb = 1 << (n - 1 - qubits[1])
        bc = 1 << (n - 1 - qubits[2])
        for x in range(dim):
            y = (x ^ bc) if ((x & ba) and (x & bb)) else x
            M[y][x] = Fraction(1)
    elif kind == "H2":
        b0 = 1 << (n - 1 - qubits[0])
        b1 = 1 << (n - 1 - qubits[1])
        half = Fraction(1, 2)
        for x in range(dim):
            r0 = 1 if (x & b0) else 0
            r1 = 1 if (x & b1) else 0
            base = x & (~(b0 | b1))
            for y0 in (0, 1):
                for y1 in (0, 1):
                    y = base | (b0 if y0 else 0) | (b1 if y1 else 0)
                    sgn = -1 if ((r0 & y0) ^ (r1 & y1)) else 1
                    M[y][x] = half if sgn == 1 else -half
    else:
        raise RuntimeError(f"Unknown gate kind: {kind}")
    return M


# Canonical finite connected simple (loopless, undirected) k-regular graph builders
def k4_graph():
    return 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


def k33_graph():
    return 6, [(u, v) for u in range(3) for v in range(3, 6)]


def petersen_graph():
    edges = (
        [(i, (i + 1) % 5) for i in range(5)]
        + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
        + [(i, 5 + i) for i in range(5)]
    )
    return 10, sorted((min(u, v), max(u, v)) for u, v in edges)


def heawood_graph():
    es = set()
    for i in range(14):
        es.add((min(i, (i + 1) % 14), max(i, (i + 1) % 14)))
        j = (i + (5 if (i & 1) == 0 else -5)) % 14
        es.add((min(i, j), max(i, j)))
    return 14, sorted(es)


def k55_graph():
    return 10, [(u, v) for u in range(5) for v in range(5, 10)]


def paley_graph(p):
    """Paley graph on prime p = 1 (mod 4): (p-1)/2-regular, vertex-transitive."""
    qr = frozenset((x * x) % p for x in range(1, p))
    edges = [(u, v) for u in range(p) for v in range(u + 1, p) if ((v - u) % p) in qr]
    return p, edges


def mcgee_graph():
    """McGee 3-regular girth-7 cage on m = 24 vertices (LCF [12, 7, -7]^8)."""
    lcf = (12, 7, -7) * 8
    es = set()
    for i in range(24):
        n1 = (i + 1) % 24
        n2 = (i + lcf[i]) % 24
        es.add((min(i, n1), max(i, n1)))
        es.add((min(i, n2), max(i, n2)))
    return 24, sorted(es)


# ============================================================================
# Check 00: Zero-Float & Zero-Assert AST + Bytecode (`dis`) Self-Audit,
# Negative Regression Fixtures, Bootstrap Sentinel, & Primitives Controls
# ============================================================================

def _scan_ast_violations(tree, allowed_imports, forbidden_calls):
    ast_nodes = 0
    bad_assert = 0
    bad_div = 0
    bad_pow = 0
    bad_const = 0
    bad_import = 0
    bad_call = 0
    for node in ast.walk(tree):
        ast_nodes += 1
        if isinstance(node, ast.Assert):
            bad_assert += 1
        elif isinstance(node, ast.Div):
            bad_div += 1
        elif isinstance(node, ast.Pow):
            bad_pow += 1
        elif isinstance(node, ast.Constant):
            if type(node.value) is float or type(node.value) is complex:
                bad_const += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name not in allowed_imports:
                    bad_import += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module not in allowed_imports:
                bad_import += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in forbidden_calls:
                bad_call += 1
    return (ast_nodes, bad_assert, bad_div, bad_pow, bad_const, bad_import, bad_call)


def run_check_00_contract():
    _bootstrap_check_guard()

    path = abspath(__file__)
    with open(path, "rb") as fh:
        raw = fh.read()
    digest = sha256(raw).hexdigest()
    source_text = raw.decode("utf-8")
    tree = ast.parse(source_text, filename=path)

    allowed_imports = frozenset((
        "ast", "dis", "fractions", "hashlib", "os.path", "sys", "time", "types",
    ))
    forbidden_calls = frozenset(("float", "complex", "eval", "exec", "pow"))

    # 1. Negative regression fixtures confirming every AST rule fires on forbidden constructs
    for snippet, idx, tag in (
        ("assert True", 1, "bare_assert"),
        ("x = 1 / 2", 2, "true_div"),
        ("x /= 2", 2, "aug_true_div"),
        ("x = 2 ** 3", 3, "pow_op"),
        ("x **= -1", 3, "aug_pow_op"),
        ("x = 1.5", 4, "float_lit"),
        ("x = 1j", 4, "complex_lit"),
        ("import math", 5, "non_allowlisted_import"),
        ("x = float(1)", 6, "float_call"),
        ("x = complex(1)", 6, "complex_call"),
        ("x = pow(2, -1)", 6, "pow_call"),
        ("x = pow(2, exp=-1)", 6, "pow_kw_call"),
    ):
        res = _scan_ast_violations(ast.parse(snippet), allowed_imports, forbidden_calls)
        check(res[idx] == 1, f"c00_ast_neg_fixture_{tag}")

    # 2. Full AST self-audit (fixed check count independent of Python version)
    ast_nodes, bad_assert, bad_div, bad_pow, bad_const, bad_import, bad_call = (
        _scan_ast_violations(tree, allowed_imports, forbidden_calls)
    )
    check(ast_nodes > 5000, "c00_ast_walk_nontrivial")
    check(bad_assert == 0, "c00_ast_zero_bare_assert")
    check(bad_div == 0, "c00_ast_zero_true_div")
    check(bad_pow == 0, "c00_ast_zero_pow")
    check(bad_const == 0, "c00_ast_zero_float_or_complex_literal")
    check(bad_import == 0, "c00_ast_only_allowlisted_stdlib_imports")
    check(bad_call == 0, "c00_ast_zero_forbidden_calls")

    # 3. Full bytecode (`dis`) self-audit at BOTH optimize=0 and optimize=1
    forbidden_binops = frozenset(("/", "/=", "**", "**="))
    legacy_forbidden_opnames = frozenset((
        "BINARY_TRUE_DIVIDE",
        "INPLACE_TRUE_DIVIDE",
        "BINARY_POWER",
        "INPLACE_POWER",
    ))

    def scan_const(c_obj):
        if type(c_obj) is float or type(c_obj) is complex:
            return 1
        if type(c_obj) is tuple or type(c_obj) is frozenset:
            return sum(scan_const(el) for el in c_obj)
        return 0

    def is_assert_instr(instr):
        return (
            instr.opname == "LOAD_ASSERTION_ERROR"
            or (instr.opname == "LOAD_COMMON_CONSTANT" and instr.argrepr == "AssertionError")
        )

    bc_code_objs_by_opt = {}
    bc_instrs = 0
    bc_bad_binop = 0
    bc_bad_const = 0
    bc_bad_assert = 0
    for opt_level in (0, 1):
        top_code = compile(tree, path, "exec", optimize=opt_level)
        stack = [top_code]
        mode_objs = 0
        while stack:
            co = stack.pop()
            mode_objs += 1
            for cst in co.co_consts:
                if isinstance(cst, types.CodeType):
                    stack.append(cst)
                else:
                    bc_bad_const += scan_const(cst)
            for instr in dis.get_instructions(co):
                bc_instrs += 1
                if (
                    (instr.opname == "BINARY_OP" and instr.argrepr in forbidden_binops)
                    or instr.opname in legacy_forbidden_opnames
                ):
                    bc_bad_binop += 1
                elif is_assert_instr(instr):
                    bc_bad_assert += 1
        bc_code_objs_by_opt[opt_level] = mode_objs

    check(
        bc_code_objs_by_opt[0] == bc_code_objs_by_opt[1],
        "c00_bytecode_same_code_object_count_both_modes",
    )
    bc_code_objs_per_mode = bc_code_objs_by_opt[0]
    bc_code_objs = bc_code_objs_by_opt[0] + bc_code_objs_by_opt[1]

    # Positive control: verify bytecode assertion detector catches `assert False` on Python 3.13 & 3.14+
    ctrl_assert_co = compile("assert False", "<c00_assert_ctrl>", "exec", optimize=0)
    ctrl_assert_hits = sum(1 for instr in dis.get_instructions(ctrl_assert_co) if is_assert_instr(instr))
    check(ctrl_assert_hits >= 1, "c00_bytecode_assert_detector_positive_control")

    check(bc_code_objs_per_mode >= 100 and bc_instrs >= 5000, "c00_bytecode_audit_nontrivial")
    check(bc_bad_binop == 0, "c00_bytecode_zero_div_or_pow_ops")
    check(bc_bad_const == 0, "c00_bytecode_zero_float_or_complex_consts")
    check(bc_bad_assert == 0, "c00_bytecode_zero_assert_ops")

    # 4. Q8 field axioms & LDL^T positive/negative controls
    check(Q8_ISQRT2 * Q8_ISQRT2 == Q8_HALF, "c00_q8_isqrt2_sq")
    check(Q8_Z * Q8_ZINV == Q8_ONE, "c00_q8_zeta_inv")
    check(Q8_I * Q8_I == Q8_MONE, "c00_q8_i_sq")
    check((Q8_Z * Q8_Z * Q8_Z * Q8_Z) == Q8_MONE, "c00_q8_z4_neg1")
    check(Q8_SQRT2.as_qsqrt2_pos(), "c00_q8_sqrt2_pos")
    check((Q8(3) - Q8_SQRT2 * 2).as_qsqrt2_pos(), "c00_q8_3_gt_2sqrt2")
    check(not (Q8(2) - Q8_SQRT2 * 2).as_qsqrt2_pos(), "c00_q8_2_lt_2sqrt2")

    psd_ok, r_psd, _ = certify_psd_ldlt([[2, -1], [-1, 2]], strict=True, label="c00_ctrl_pd")
    check(psd_ok and r_psd == 2, "c00_ldlt_pd_accept")
    sem_ok, r_sem, _ = certify_psd_ldlt([[1, 1], [1, 1]], strict=False, label="c00_ctrl_psd")
    check(sem_ok and r_sem == 1, "c00_ldlt_psd_rank1_accept")
    bad_ok, _, _ = certify_psd_ldlt(
        [[Fraction(1), Fraction(1)], [Fraction(1), Fraction(999, 1000)]],
        strict=False,
        label="c00_ctrl_neg_eig",
    )
    check(not bad_ok, "c00_ldlt_neg_eig_reject")
    bad_zero_ok, _, _ = certify_psd_ldlt(
        [[Fraction(0), Fraction(1, 100)], [Fraction(1, 100), Fraction(1)]],
        strict=False,
        label="c00_ctrl_zero_piv_indef",
    )
    check(not bad_zero_ok, "c00_ldlt_zero_pivot_indef_reject")

    return {
        "sha256": digest,
        "ast_nodes": ast_nodes,
        "bytecode_code_objects_per_mode": bc_code_objs_per_mode,
        "bytecode_code_objects_aggregate": bc_code_objs,
    }


# ============================================================================
# Check 01: Theorem 1 — Classical-Reversible Constant-Degree Collapse (d = 3)
# ============================================================================

def run_check_01_thm1_classical_collapse():
    """Theorem 1: Classical reversible circuits ({X, CNOT, Toffoli}, P-complete)
    collapse at constant degree d = 3 in BOTH Multi-Layer Heisenberg-Wire ncSoS
    and Exact-Clock Feynman-Kitaev ncSoS (Model II-A).
    Verifies on C_Toff = Toffoli_{1,2->0} * X_2 * X_1 (L = 3, beta = -1):
      1. Zero-cross-layer-commutation ordered-word degree-3 Heisenberg-wire replay;
      2. Commuting-sector 64-assignment Boolean quotient identity;
      3. 4-qubit untouched-wire degree-safe induction control (naive wt 4 vs. conjugated wt 1/3);
      4. Explicit pure-Q 32-factor Exact-Clock FK ncSoS certificate H_C - (1/16)I = sum d_k v_k v_k^T
         (work-degree <= 3 for every extracted 3-qubit factor follows from 3-qubit support dimension).
    """
    n = 3
    dim = 8
    gates = [
        ("X", (1,)),
        ("X", (2,)),
        ("TOFF", (1, 2, 0)),
    ]
    L = len(gates)
    mats = [make_gate_mat_rat(n, k, q) for k, q in gates]
    st = [Q8_ONE] + [Q8_ZERO] * 7
    st = sv_apply_1q(st, 3, 1, X_Q8)
    st = sv_apply_1q(st, 3, 2, X_Q8)
    st = sv_apply_toffoli(st, 3, 1, 2, 0)
    check(sv_expect_z0(st, 3) == Q8_MONE, "c01_toffoli_beta_neg1")
    check(st[7] == Q8_ONE, "c01_toffoli_state_111")

    def ow_canon(word):
        out = []
        i = 0
        n_w = len(word)
        while i < n_w:
            lay = word[i][1]
            j = i
            while j < n_w and word[j][1] == lay:
                j += 1
            counts = {}
            for sym in word[i:j]:
                counts[sym] = counts.get(sym, 0) + 1
            kept = [sym for sym, cnt in counts.items() if cnt & 1]
            kept.sort(key=lambda s: s[0])
            out.extend(kept)
            i = j
        return tuple(out)

    def ow_add(p1, p2, sc2=Fraction(1)):
        res = dict(p1)
        for w, c in p2.items():
            nv = res.get(w, Fraction(0)) + c * sc2
            if nv == 0:
                res.pop(w, None)
            else:
                res[w] = nv
        return res

    def ow_mul(p1, p2):
        res = {}
        for w1, c1 in p1.items():
            for w2, c2 in p2.items():
                w = ow_canon(w1 + w2)
                nv = res.get(w, Fraction(0)) + c1 * c2
                if nv == 0:
                    res.pop(w, None)
                else:
                    res[w] = nv
        return res

    def ow_subst(poly, sym, repl_poly, tag):
        out = {}
        diff_ideal = {}
        gate_rel = ow_add({(sym,): Fraction(1)}, repl_poly, Fraction(-1))
        gen_deg = max((len(u) for u in gate_rel), default=0)
        for w, c in poly.items():
            if sym not in w:
                out = ow_add(out, {w: c})
            else:
                idx = w.index(sym)
                left_deg = idx
                right_deg = len(w) - idx - 1
                check(left_deg + gen_deg + right_deg <= 3, f"c01_ow_unreduced_deg3_{tag}")
                left_p = {w[:idx]: c}
                right_p = {w[idx + 1:]: Fraction(1)}
                check(sym not in w[idx + 1:], f"c01_ow_single_occ_{tag}")
                term_new = ow_mul(ow_mul(left_p, repl_poly), right_p)
                out = ow_add(out, term_new)
                term_rel = ow_mul(ow_mul(left_p, gate_rel), right_p)
                check(max((len(u) for u in term_rel), default=0) <= 3, f"c01_ow_rel_deg3_{tag}")
                diff_ideal = ow_add(diff_ideal, term_rel)
        check(ow_add(poly, out, Fraction(-1)) == diff_ideal, f"c01_ow_exact_ideal_{tag}")
        check(max((len(u) for u in out), default=0) <= 3, f"c01_ow_deg3_{tag}")
        return out

    def ow_elim_right_z0(poly, q_bit, tag):
        sym = (q_bit, 0)
        red = {}
        mult = {}
        for w, c in poly.items():
            if sym in w:
                idx = w.index(sym)
                for ts in w[idx + 1:]:
                    check(ts[1] == 0 and ts[0] != q_bit, f"c01_ow_z0_right_{tag}")
                wo = w[:idx] + w[idx + 1:]
                mult = ow_add(mult, {wo: c})
                red = ow_add(red, {wo: c})
            else:
                red = ow_add(red, {w: c})
        check(
            ow_add(poly, red, Fraction(-1)) == ow_mul(mult, {(sym,): Fraction(1), (): Fraction(-1)}),
            f"c01_ow_left_ideal_exact_{tag}",
        )
        check(max((len(u) for u in mult), default=0) + 1 <= 3, f"c01_ow_left_ideal_deg3_{tag}")
        return red

    z0_3, z0_2, z1_2, z2_2 = (0, 3), (0, 2), (1, 2), (2, 2)
    z0_1, z1_1, z2_1 = (0, 1), (1, 1), (2, 1)
    z0_0, z1_0, z2_0 = (0, 0), (1, 0), (2, 0)
    p_cur = {(z0_3,): Fraction(1)}
    toff_rhs = {
        (z0_2,): Fraction(1, 2),
        (z0_2, z1_2): Fraction(1, 2),
        (z0_2, z2_2): Fraction(1, 2),
        (z0_2, z1_2, z2_2): Fraction(-1, 2),
    }
    p_cur = ow_subst(p_cur, z0_3, toff_rhs, "L3_toff")
    p_cur = ow_subst(p_cur, z2_2, {(z2_1,): Fraction(-1)}, "L2_x2")
    p_cur = ow_subst(p_cur, z1_2, {(z1_1,): Fraction(1)}, "L2_untouch_q1")
    p_cur = ow_subst(p_cur, z0_2, {(z0_1,): Fraction(1)}, "L2_untouch_q0")
    p_cur = ow_subst(p_cur, z2_1, {(z2_0,): Fraction(1)}, "L1_untouch_q2")
    p_cur = ow_elim_right_z0(p_cur, 2, "L0_z2")
    p_cur = ow_subst(p_cur, z1_1, {(z1_0,): Fraction(-1)}, "L1_x1")
    p_cur = ow_elim_right_z0(p_cur, 1, "L0_z1")
    p_cur = ow_subst(p_cur, z0_1, {(z0_0,): Fraction(1)}, "L1_untouch_q0")
    p_cur = ow_elim_right_z0(p_cur, 0, "L0_z0")
    check(p_cur == {(): Fraction(-1)}, "c01_ordered_word_deg3_refutes_z0_eq_pos1")

    for mask in range(64):
        vals = [1 if ((mask >> i) & 1) else -1 for i in range(6)]
        z0_0v, z1_0v, z2_0v, z1_1v, z2_2v, z0_3v = vals
        g0 = Fraction(z0_0v - 1)
        g1 = Fraction(z1_0v - 1)
        g2 = Fraction(z2_0v - 1)
        r1 = Fraction(z1_1v + z1_0v)
        r2 = Fraction(z2_2v + z2_0v)
        cz_12 = Fraction(1 + z1_1v + z2_2v - z1_1v * z2_2v, 2)
        r3 = Fraction(z0_3v) - Fraction(z0_0v) * cz_12
        g_out = Fraction(z0_3v - 1)
        lhs = (
            g_out
            - r3
            - cz_12 * g0
            - Fraction(1 - z2_2v, 2) * (r1 - g1)
            - Fraction(1) * (r2 - g2)
        )
        check(lhs == Fraction(-2), f"c01_commuting_quotient_deg3_mask_{mask}")

    # 4-qubit degree-safe induction control (untouched wire q3)
    U_toff4 = make_gate_mat_rat(4, "TOFF", (1, 2, 0))
    Z0_4 = make_gate_mat_rat(4, "Z", (0,))
    Z3_4 = make_gate_mat_rat(4, "Z", (3,))
    check(operator_max_pauli_weight(mat_mul_dense(Z3_4, U_toff4, False), 4, False) == 4, "c01_naive_untouched_wt4")
    P_prime_q3 = mat_mul_dense(mat_mul_dense(U_toff4, Z3_4, False), U_toff4, False)
    P_prime_q0 = mat_mul_dense(mat_mul_dense(U_toff4, Z0_4, False), U_toff4, False)
    check(P_prime_q3 == Z3_4 and operator_max_pauli_weight(P_prime_q3, 4, False) == 1, "c01_safe_ind_untouched_wt1")
    check(operator_max_pauli_weight(P_prime_q0, 4, False) == 3, "c01_safe_ind_target_wt3")

    # Explicit pure-Q 32-factor Exact-Clock FK ncSoS certificate on 3q C_Toff
    # Note: work-degree <= 3 for all 32 extracted 3-qubit FK factors follows from
    # the 3-qubit work-register support dimension rather than per-factor Pauli expansion.
    H_C = build_fk_hamiltonian_dense(n, mats, use_q8=False)
    tot = dim * (L + 1)
    lam_sos = Fraction(1, 16)
    H_shift = [list(row) for row in H_C]
    for i in range(tot):
        H_shift[i][i] = H_shift[i][i] - lam_sos
    ok_pd, rk_pd, _ = certify_psd_ldlt(H_shift, strict=True, label="c01_toffoli_fk_ldlt")
    check(ok_pd and rk_pd == tot, "c01_toffoli_fk_strict_pd")

    A = [list(row) for row in H_shift]
    factors = []
    for k in range(tot):
        dk = A[k][k]
        check(dk > 0, f"c01_ldlt_piv_{k}")
        inv_dk = frac_div(1, dk)
        row_vec = [Fraction(0)] * tot
        row_vec[k] = Fraction(1)
        for j in range(k + 1, tot):
            row_vec[j] = A[k][j] * inv_dk
        factors.append((dk, row_vec))
        for i in range(k + 1, tot):
            lik = A[k][i]
            if lik != 0:
                fac = lik * inv_dk
                for j in range(i, tot):
                    if A[k][j] != 0:
                        val = A[i][j] - fac * A[k][j]
                        A[i][j] = val
                        A[j][i] = val
    recon = [[Fraction(0)] * tot for _ in range(tot)]
    for dk, v in factors:
        for i in range(tot):
            if v[i] == 0:
                continue
            wi = dk * v[i]
            for j in range(tot):
                if v[j] != 0:
                    recon[i][j] = recon[i][j] + wi * v[j]
    check(recon == H_shift, "c01_toffoli_fk_exact_sos_recon")
    check(operator_max_pauli_weight(mats[2], 3, use_q8=False) == 3, "c01_toffoli_pauli_deg3")
    return {"beta": -1, "heisenberg_deg": 3, "fk_lam_sos": str(lam_sos), "fk_sos_terms": len(factors)}


# ============================================================================
# Check 02: Theorem 2 — Exact Rejecting-Instance FK Ground Energy, Universal
# Bidiagonal Clock-Lift Lemma, & All-n Degree-2 Mirror-GHZ Collapse
# ============================================================================

def build_mirror_ghz_rat_gates(n_data):
    n_tot = n_data + 1
    anc = n_data
    enc = [("H2", (0, anc))] + [("CNOT", (0, j)) for j in range(1, n_data)]
    mid = [("Z", (0,))]
    dec = list(reversed(enc))
    gates = enc + mid + dec
    mats = [make_gate_mat_rat(n_tot, k, q) for k, q in gates]
    return n_tot, gates, mats


def verify_mirror_ghz_deg2_certificate(n_data):
    n_tot, gates, mats = build_mirror_ghz_rat_gates(n_data)
    dim = 1 << n_tot
    L = len(gates)
    tot = dim * (L + 1)

    def mat_vec_rat(M, v):
        out = [Fraction(0)] * len(M)
        for r in range(len(M)):
            s = Fraction(0)
            row = M[r]
            for c in range(len(v)):
                if row[c] != 0 and v[c] != 0:
                    s = s + row[c] * v[c]
            out[r] = s
        return out

    phi = [[Fraction(1) if i == 0 else Fraction(0) for i in range(dim)]]
    for M in mats:
        phi.append(mat_vec_rat(M, phi[-1]))
    b0 = 1 << (n_tot - 1)
    check(phi[L][b0] == Fraction(1), f"c02_ghz_n{n_data}_final_state_100")
    check(sum(v * v for v in phi[L]) == Fraction(1), f"c02_ghz_n{n_data}_unit_norm")

    chi = [None] * (L + 1)
    chi[L] = [Fraction(1) if i == 0 else Fraction(0) for i in range(dim)]
    for t in range(L - 1, -1, -1):
        chi[t] = mat_vec_rat(mats[t], chi[t + 1])

    phi_mid = phi[n_data]
    chi_mid = chi[n_data]
    checked_low_wt = 0
    for xm in range(dim):
        for zm in range(dim):
            data_wt = ((xm >> 1) | (zm >> 1)).bit_count()
            if data_wt < n_data:
                e_phi = Fraction(0)
                e_chi = Fraction(0)
                for s in range(dim):
                    if phi_mid[s] == 0 and chi_mid[s] == 0:
                        continue
                    ph, s2 = apply_pauli_to_basis((xm, zm), s)
                    if ph == 0:
                        e_phi = e_phi + phi_mid[s2] * phi_mid[s]
                        e_chi = e_chi + chi_mid[s2] * chi_mid[s]
                    elif ph == 2:
                        e_phi = e_phi - phi_mid[s2] * phi_mid[s]
                        e_chi = e_chi - chi_mid[s2] * chi_mid[s]
                check(e_phi == e_chi, f"c02_ghz_n{n_data}_indist_{xm}_{zm}")
                checked_low_wt += 1

    I_mat = [[Fraction(1) if r == c else Fraction(0) for c in range(dim)] for r in range(dim)]
    Z0_mat = make_gate_mat_rat(n_tot, "Z", (0,))
    X0_mat = make_gate_mat_rat(n_tot, "X", (0,))

    def make_block_op(blocks):
        S = [[Fraction(0)] * tot for _ in range(dim)]
        for t_idx, M_t in blocks:
            base = t_idx * dim
            for r in range(dim):
                for c in range(dim):
                    if M_t[r][c] != 0:
                        S[r][base + c] = S[r][base + c] + M_t[r][c]
        return S

    def scale_mat(M, s):
        return [[M[r][c] * s for c in range(len(M[0]))] for r in range(len(M))]

    def add_mat(A, B):
        return [[A[r][c] + B[r][c] for c in range(len(A[0]))] for r in range(len(A))]

    def sub_mat(A, B):
        return [[A[r][c] - B[r][c] for c in range(len(A[0]))] for r in range(len(A))]

    sos_terms = []
    max_deg_seen = 0

    def check_op_blocks_deg(blocks, tag):
        nonlocal max_deg_seen
        for _, M_t in blocks:
            w = operator_max_pauli_weight(M_t, n_tot, use_q8=False)
            check(w <= 2, f"c02_ghz_n{n_data}_deg2_{tag}_w{w}")
            if w > max_deg_seen:
                max_deg_seen = w

    T0_blocks = [(n_data + 1, I_mat), (n_data, scale_mat(Z0_mat, Fraction(-1)))]
    check_op_blocks_deg(T0_blocks, "T0")
    sos_terms.append((Fraction(1, 8), make_block_op(T0_blocks)))

    for k in range(1, n_data + 1):
        t_left = n_data + 1 - k
        t_right = n_data + 1 + k
        U_k = mats[t_left - 1]
        check(U_k == mats[t_right - 1], f"c02_ghz_n{n_data}_mirror_k{k}")
        Q_prev = Z0_mat
        Q_next = X0_mat if k == n_data else Z0_mat
        UQ = mat_mul_dense(U_k, Q_prev, use_q8=False)
        UQU = mat_mul_dense(UQ, U_k, use_q8=False)
        check(UQU == Q_next, f"c02_ghz_n{n_data}_conj_k{k}")

        f_k = Fraction(k)
        f_kp1 = Fraction(k + 1)
        term1_blocks = [
            (n_data + 1 + k, scale_mat(I_mat, -f_k)),
            (n_data + k, scale_mat(U_k, f_kp1)),
            (n_data + 1 - k, scale_mat(UQ, -f_kp1)),
            (n_data - k, scale_mat(Q_next, f_k)),
        ]
        check_op_blocks_deg(term1_blocks, f"tele1_k{k}")
        sos_terms.append((Fraction(1, 8 * k * (k + 1)), make_block_op(term1_blocks)))

        term2_blocks = [
            (n_data + 1 + k, I_mat),
            (n_data + k, scale_mat(U_k, Fraction(-1))),
            (n_data + 1 - k, scale_mat(UQ, Fraction(-1))),
            (n_data - k, Q_next),
        ]
        check_op_blocks_deg(term2_blocks, f"tele2_k{k}")
        sos_terms.append((Fraction(1, 8), make_block_op(term2_blocks)))

    for q in range(1, n_tot):
        Zq = make_gate_mat_rat(n_tot, "Z", (q,))
        Pq = scale_mat(sub_mat(I_mat, Zq), Fraction(1, 2))
        check_op_blocks_deg([(0, Pq)], f"hin_q{q}")
        sos_terms.append((Fraction(1), make_block_op([(0, Pq)])))

    alpha = Fraction(1, 8 * (n_data + 1))
    mu = frac_div(alpha, 2 * (1 + alpha))
    P0_up = scale_mat(add_mat(I_mat, Z0_mat), Fraction(1, 2))
    P0_dn = scale_mat(sub_mat(I_mat, Z0_mat), Fraction(1, 2))
    P0_up_X = mat_mul_dense(P0_up, X0_mat, use_q8=False)
    P0_dn_X = mat_mul_dense(P0_dn, X0_mat, use_q8=False)

    blkA1 = [(L, P0_up), (0, scale_mat(P0_up_X, Fraction(-1)))]
    check_op_blocks_deg(blkA1, "blkA1")
    sos_terms.append((alpha, make_block_op(blkA1)))
    check(1 - mu > 0, "c02_blkA2_pos")
    sos_terms.append((Fraction(1) - mu, make_block_op([(0, P0_dn)])))

    ratio_B = frac_div(alpha, 1 + alpha)
    blkB1 = [(L, P0_dn), (0, scale_mat(P0_dn_X, -ratio_B))]
    check_op_blocks_deg(blkB1, "blkB1")
    sos_terms.append((Fraction(1) + alpha, make_block_op(blkB1)))
    rem_B = frac_div(alpha, 1 + alpha) - mu
    check(rem_B == mu and rem_B > 0, "c02_blkB2_pos")
    sos_terms.append((rem_B, make_block_op([(0, P0_up)])))

    for gi, M_g in enumerate(mats):
        check(operator_max_pauli_weight(M_g, n_tot, use_q8=False) <= 2, f"c02_gate_deg2_{gi}")

    H_C = build_fk_hamiltonian_dense(n_tot, mats, use_q8=False)
    N_clk = L + 1
    lam_conservative = frac_div(mu, 2 * N_clk * N_clk)
    lam_tight = frac_div(mu, 4 * N_clk)
    base_recon = [[Fraction(0)] * tot for _ in range(tot)]
    for w, S in sos_terms:
        check(w > 0, f"c02_ghz_n{n_data}_base_weight_pos")
        add_sos_term(base_recon, w, S, use_q8=False)

    num_squares_by_mode = {}
    for mode_tag, lam_val in (("conservative", lam_conservative), ("tight", lam_tight)):
        lift_terms = build_bidiagonal_clock_lift_sos(dim, mats, 2 * mu, 2 * lam_val, use_q8=False)
        target = [list(row) for row in H_C]
        for i in range(tot):
            target[i][i] = target[i][i] - lam_val
        recon = [list(row) for row in base_recon]
        for w, S_lift in lift_terms:
            check(w > 0, f"c02_ghz_n{n_data}_{mode_tag}_lift_w_pos")
            add_sos_term(recon, w * Fraction(1, 2), S_lift, use_q8=False)
        check(recon == target, f"c02_ghz_n{n_data}_exact_deg2_sos_{mode_tag}")
        num_squares_by_mode[mode_tag] = len(sos_terms) + len(lift_terms)

    return {
        "n_data": n_data,
        "L": L,
        "indist_low_wt_checked": checked_low_wt,
        "max_work_deg": max_deg_seen,
        "mu_endpoint": str(mu),
        "lam_conservative": str(lam_conservative),
        "lam_tight": str(lam_tight),
        "num_sos_squares": num_squares_by_mode["tight"],
    }


def run_check_02_thm2_fk_ground_energy_and_mirror_ghz():
    """Theorem 2:
      (a) Exact rejecting-instance FK ground energy (FK promise gap above zero)
          lambda_min(H_C) = 1 - cos(pi/(2*(L+1))) >= (4 - 2*sqrt(2))/(L+1)^2 > 1/(L+1)^2;
      (b) Universal Bidiagonal Clock-Lift Lemma;
      (c) Explicit constant work-degree d = 2 Exact-Clock FK ncSoS certificate for Mirror-GHZ
          for all n_data >= 2 at both conservative Theta(L^{-3}) and tight Theta(L^{-2}) shifts,
          plus midpoint (2d)-local indistinguishability regime n_data >= 5.
    """
    # Part (a): Exact rejecting-instance FK ground energy M_L - 1/(L+1)^2 I > 0
    for L in (1, 2, 3, 4, 5, 8, 12):
        lam = Fraction(1, (L + 1) * (L + 1))
        M = [[Fraction(0)] * (L + 1) for _ in range(L + 1)]
        for t in range(L + 1):
            base = Fraction(1, 2) if (t == 0 or t == L) else Fraction(1)
            if t == L:
                base = base + Fraction(1)
            M[t][t] = base - lam
        for t in range(L):
            M[t][t + 1] = Fraction(-1, 2)
            M[t + 1][t] = Fraction(-1, 2)
        ok, rk, _ = certify_psd_ldlt(M, strict=True, label=f"c02_fk_ground_L{L}")
        check(ok and rk == L + 1, f"c02_fk_ground_strict_pd_L{L}")

    for L_chk in (6, 16, 40, 96):
        lam_lb = Fraction(1, (L_chk + 1) * (L_chk + 1))
        d_prev = Fraction(1, 2) - lam_lb
        check(d_prev > 0, f"c02_fk_ground_tridiag_piv0_L{L_chk}")
        for t_s in range(1, L_chk + 1):
            base = (Fraction(3, 2) if t_s == L_chk else Fraction(1)) - lam_lb
            ell_p = frac_div(Fraction(-1, 2), d_prev)
            d_cur = base - d_prev * ell_p * ell_p
            check(d_cur > 0, f"c02_fk_ground_tridiag_piv{t_s}_L{L_chk}")
            d_prev = d_cur

    def clock_diag(L_val):
        return [
            (Fraction(1, 2) if (t == 0 or t == L_val) else Fraction(1))
            + (Fraction(1) if t == L_val else Fraction(0))
            for t in range(L_val + 1)
        ]

    def clock_charpoly_eval(L_val, x_val):
        diag_c = clock_diag(L_val)
        off_sq = Fraction(1, 4)
        p_prev = Fraction(1)
        p_curr = diag_c[0] - x_val
        for k in range(1, L_val + 1):
            p_next = (diag_c[k] - x_val) * p_curr - off_sq * p_prev
            p_prev, p_curr = p_curr, p_next
        return p_curr

    for L_b, x_lo, x_hi in (
        (1, Fraction(29, 100), Fraction(30, 100)),
        (2, Fraction(13, 100), Fraction(14, 100)),
        (3, Fraction(76, 1000), Fraction(77, 1000)),
    ):
        d_lo, _ = tridiag_ldlt_exact(
            [dv - x_lo for dv in clock_diag(L_b)],
            [Fraction(-1, 2)] * L_b,
        )
        for piv_i, piv_v in enumerate(d_lo):
            check(piv_v > 0, f"c02_L{L_b}_xlo_strict_pd_piv{piv_i}")
        check(
            clock_charpoly_eval(L_b, x_lo) > 0 and clock_charpoly_eval(L_b, x_hi) < 0,
            f"c02_L{L_b}_continuant_smallest_eig_bracket",
        )

    # Part (b): Universal Bidiagonal Clock-Lift exact identity on 1q C = X
    X_rat = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
    H_x = build_fk_hamiltonian_dense(1, [X_rat], use_q8=False)
    H_prop = [list(row) for row in H_x]
    H_prop[1][1] = H_prop[1][1] - Fraction(1)
    H_prop[3][3] = H_prop[3][3] - Fraction(1)
    mu = Fraction(1, 2)
    lam = Fraction(1, 8)
    terms = build_bidiagonal_clock_lift_sos(2, [X_rat], mu, lam, use_q8=False)
    recon = [[Fraction(0)] * 4 for _ in range(4)]
    for w, S in terms:
        add_sos_term(recon, w, S, use_q8=False)
    target = [list(row) for row in H_prop]
    target[0][0] = target[0][0] + mu
    target[1][1] = target[1][1] + mu
    for i in range(4):
        target[i][i] = target[i][i] - lam
    check(recon == target, "c02_bidiagonal_clock_lift_exact_identity")

    # Part (c): Mirror-GHZ work-degree-2 Exact-Clock FK ncSoS certificates
    res2 = verify_mirror_ghz_deg2_certificate(2)
    res3 = verify_mirror_ghz_deg2_certificate(3)

    for nd in (2, 3, 5, 10, 20, 50):
        L = 2 * nd + 1
        N = L + 1
        alpha = Fraction(1, 8 * (nd + 1))
        mu_n = frac_div(alpha, 2 * (1 + alpha))
        lam_tight = frac_div(mu_n, 4 * N)
        lam_cons = frac_div(mu_n, 2 * N * N)
        check(2 * lam_tight * 2 * N < 2 * mu_n, f"c02_alln_ineq_x0_n{nd}")
        check(2 * lam_tight * N * (N - 1) < Fraction(1, 2), f"c02_alln_ineq_grad_n{nd}")
        for lam_val in (lam_tight, lam_cons):
            diag_vals = [
                (Fraction(1, 2) if (t == 0 or t == L) else Fraction(1))
                + (2 * mu_n if t == 0 else Fraction(0))
                - 2 * lam_val
                for t in range(N)
            ]
            tridiag_ldlt_exact(diag_vals, [Fraction(-1, 2)] * L)

    # Sparse midpoint (2d)-local indistinguishability check at n_data = 5 > 2*d = 4
    n_tot5 = 6
    dim5 = 64
    gates5 = [("H2", (0, 5))] + [("CNOT", (0, j)) for j in range(1, 5)] + [("Z", (0,))]
    gates5 = gates5 + list(reversed(gates5[:-1]))

    def apply_rat_gate_vec(vec, n_q, kind, qs):
        d_q = 1 << n_q
        out = [Fraction(0)] * d_q
        if kind == "H2":
            b0 = 1 << (n_q - 1 - qs[0])
            b1 = 1 << (n_q - 1 - qs[1])
            half = Fraction(1, 2)
            for x in range(d_q):
                vx = vec[x]
                if vx == 0:
                    continue
                r0 = 1 if (x & b0) else 0
                r1 = 1 if (x & b1) else 0
                base = x & ~(b0 | b1)
                for y0 in (0, 1):
                    for y1 in (0, 1):
                        y = base | (b0 if y0 else 0) | (b1 if y1 else 0)
                        out[y] = out[y] + (vx * half if (((r0 & y0) ^ (r1 & y1)) == 0) else -(vx * half))
        elif kind == "CNOT":
            bc = 1 << (n_q - 1 - qs[0])
            bt = 1 << (n_q - 1 - qs[1])
            for x in range(d_q):
                if vec[x] != 0:
                    out[(x ^ bt) if (x & bc) else x] = vec[x]
        elif kind == "Z":
            b0 = 1 << (n_q - 1 - qs[0])
            for x in range(d_q):
                if vec[x] != 0:
                    out[x] = -vec[x] if (x & b0) else vec[x]
        return out

    phi5 = [[Fraction(1) if i == 0 else Fraction(0) for i in range(dim5)]]
    for gk, gq in gates5:
        phi5.append(apply_rat_gate_vec(phi5[-1], n_tot5, gk, gq))
    check(phi5[11][32] == Fraction(1), "c02_n5_mirror_ghz_beta_neg1")
    chi5 = [None] * 12
    chi5[11] = [Fraction(1) if i == 0 else Fraction(0) for i in range(dim5)]
    for t5 in range(10, -1, -1):
        chi5[t5] = apply_rat_gate_vec(chi5[t5 + 1], n_tot5, gates5[t5][0], gates5[t5][1])
    phi5_mid, chi5_mid = phi5[5], chi5[5]
    nz5 = [s for s in range(dim5) if phi5_mid[s] != 0 or chi5_mid[s] != 0]
    check(len(nz5) == 4, "c02_n5_mid_sparse_4")
    indist_n5_le4 = 0
    for xm_d in range(32):
        for zm_d in range(32):
            if (xm_d | zm_d).bit_count() <= 4:
                xm6 = xm_d << 1
                zm6 = zm_d << 1
                ep = Fraction(0)
                ec = Fraction(0)
                for s in nz5:
                    ph, s2 = apply_pauli_to_basis((xm6, zm6), s)
                    if ph == 0:
                        ep = ep + phi5_mid[s2] * phi5_mid[s]
                        ec = ec + chi5_mid[s2] * chi5_mid[s]
                    elif ph == 2:
                        ep = ep - phi5_mid[s2] * phi5_mid[s]
                        ec = ec - chi5_mid[s2] * chi5_mid[s]
                check(ep == ec, f"c02_n5_indist_le4_{xm_d}_{zm_d}")
                indist_n5_le4 += 1
    check(indist_n5_le4 == 781, "c02_n5_all_781_wt_le_4_data_paulis_indist")
    ep_x5 = sum(phi5_mid[s ^ 62] * phi5_mid[s] for s in nz5)
    ec_x5 = sum(chi5_mid[s ^ 62] * chi5_mid[s] for s in nz5)
    check(ep_x5 == Fraction(1) and ec_x5 == Fraction(-1), "c02_n5_x5_distinguishes")

    # Part (d): Architecture I degree-2 ordered-word refutation (unreduced deg <= 3,
    # zero cross-layer commutation, left-ideal boundaries) for unbuffered C_GHZ(n) = E_n^dag Z_0 E_n
    def verify_mirror_ghz_arch1_deg2(n_val):
        L_val = 2 * n_val + 1

        def red_same_lay(word):
            # Same-layer commuting distinct-qubit Paulis and involutions P^2 = I ONLY
            out = []
            i = 0
            nw = len(word)
            while i < nw:
                lay = word[i][2]
                j = i
                while j < nw and word[j][2] == lay:
                    j += 1
                counts = {}
                q_types = {}
                for sym in word[i:j]:
                    pt, q, _ = sym
                    if q in q_types and q_types[q] != pt:
                        raise RuntimeError(f"Unexpected same-qubit collision: {word}")
                    q_types[q] = pt
                    counts[sym] = counts.get(sym, 0) + 1
                kept = [sym for sym, cnt in counts.items() if cnt & 1]
                kept.sort(key=lambda s: (s[1], s[0]))
                out.extend(kept)
                i = j
            changed = True
            while changed:
                changed = False
                nxt = []
                k_i = 0
                while k_i < len(out):
                    if k_i + 1 < len(out) and out[k_i] == out[k_i + 1]:
                        k_i += 2
                        changed = True
                    else:
                        nxt.append(out[k_i])
                        k_i += 1
                out = nxt
            return tuple(out)

        def p_add(a, b):
            res = dict(a)
            for w, c in b.items():
                nv = res.get(w, Fraction(0)) + c
                if nv == 0:
                    res.pop(w, None)
                else:
                    res[w] = nv
            return res

        def p_mul(a, b):
            res = {}
            for w1, c1 in a.items():
                for w2, c2 in b.items():
                    w = red_same_lay(w1 + w2)
                    nv = res.get(w, Fraction(0)) + c1 * c2
                    if nv == 0:
                        res.pop(w, None)
                    else:
                        res[w] = nv
            return res

        def p_deg(a):
            return max((len(w) for w in a), default=0)

        I_w = {(): Fraction(1)}
        mI_w = {(): Fraction(-1)}
        # Terms (L_p, G_p, R_p, is_bdry, tag) summing to 2 I
        arch1_terms = [
            # Outer left-ideal boundaries and Hadamards: -(X_0^(1) X_0^(2n) - I)
            ({(("X", 0, 1),): Fraction(-1)}, {(("Z", 0, L_val),): Fraction(1), (): Fraction(-1)}, I_w, True, "bdry_out"),
            ({(("X", 0, 1),): Fraction(1)}, {(("Z", 0, L_val),): Fraction(1), (("X", 0, L_val - 1),): Fraction(-1)}, I_w, False, "H_out"),
            (mI_w, {(("X", 0, 1),): Fraction(1), (("Z", 0, 0),): Fraction(-1)}, I_w, False, "H_in"),
            (mI_w, {(("Z", 0, 0),): Fraction(1), (): Fraction(-1)}, I_w, True, "bdry_in"),
        ]
        # Inward CNOT peels j = 1..n-1: X_0^(l) X_0^(r) - X_0^(l+1) X_0^(r-1)
        for j in range(1, n_val):
            l_t = j
            r_t = 2 * n_val + 1 - j
            # Right CNOT_{0->j} at layer r_t: X_0^(r_t) - X_j^(r_t-1) X_0^(r_t-1)
            arch1_terms.append((
                {(("X", 0, l_t),): Fraction(1)},
                {(("X", 0, r_t),): Fraction(1), (("X", 0, r_t - 1), ("X", j, r_t - 1)): Fraction(-1)},
                I_w,
                False,
                f"cnot_R_j{j}",
            ))
            # Untouched target X_j across layers l_t .. r_t - 1
            for t_u in range(l_t + 1, r_t):
                arch1_terms.append((
                    {(("X", 0, l_t),): Fraction(1)},
                    {(("X", j, t_u),): Fraction(1), (("X", j, t_u - 1),): Fraction(-1)},
                    {(("X", 0, r_t - 1),): Fraction(1)},
                    False,
                    f"untouch_j{j}_t{t_u}",
                ))
            # Left CNOT_{0->j} at layer l_t+1: X_0^(l_t) X_j^(l_t) - X_0^(l_t+1)
            arch1_terms.append((
                I_w,
                {(("X", 0, l_t), ("X", j, l_t)): Fraction(1), (("X", 0, l_t + 1),): Fraction(-1)},
                {(("X", 0, r_t - 1),): Fraction(1)},
                False,
                f"cnot_L_j{j}",
            ))
        # Center Z_0 gate at layer n+1: X_0^(n) * (X_0^(n+1) + X_0^(n)) = X_0^(n) X_0^(n+1) + I
        arch1_terms.append((
            {(("X", 0, n_val),): Fraction(1)},
            {(("X", 0, n_val + 1),): Fraction(1), (("X", 0, n_val),): Fraction(1)},
            I_w,
            False,
            "center_Z0",
        ))
        tot_poly = {}
        max_unred = 0
        for lp, gp, rp, is_bdry, tag_t in arch1_terms:
            u_deg = p_deg(lp) + p_deg(gp) + p_deg(rp)
            check(u_deg <= 3, f"c02_arch1_n{n_val}_unred_le_3_{tag_t}")
            if is_bdry:
                check(rp == I_w, f"c02_arch1_n{n_val}_left_ideal_{tag_t}")
            if u_deg > max_unred:
                max_unred = u_deg
            tot_poly = p_add(tot_poly, p_mul(p_mul(lp, gp), rp))
        check(tot_poly == {(): Fraction(2)}, f"c02_arch1_n{n_val}_exact_refutation_2I")
        return max_unred

    arch1_mirror_unred = {nv: verify_mirror_ghz_arch1_deg2(nv) for nv in (2, 3, 5, 7)}

    return {
        "fk_ground_L_certified": (1, 2, 3, 4, 5, 6, 8, 12, 16, 40, 96),
        "n2": res2,
        "n3": res3,
        "n5_sparse_indist_wt_le_4": indist_n5_le4,
        "all_n_clock_lift_checked": (2, 3, 5, 10, 20, 50),
        "arch1_mirror_deg2_unred_max": arch1_mirror_unred,
    }


# ============================================================================
# Check 03: Theorem 3 — Positive Refutation Upper-Bound Certificates &
# Tracked Operator Weights (NOT Minimum Refutation Degree Lower Bounds)
# ============================================================================

def run_check_03_thm3_positive_upper_bounds():
    # (P1) 1-qubit Clifford control C = H Z H at work-degree 1 in exact Q(zeta_8)
    st1 = [Q8_ONE, Q8_ZERO]
    st1 = sv_apply_1q(st1, 1, 0, H_Q8)
    st1 = sv_apply_1q(st1, 1, 0, Z_Q8)
    st1 = sv_apply_1q(st1, 1, 0, H_Q8)
    check(sv_expect_z0(st1, 1) == Q8_MONE, "c03_p1_hzh_beta_neg1")

    mats_hzh = [
        [[H_Q8[r][c] for c in range(2)] for r in range(2)],
        [[Z_Q8[r][c] for c in range(2)] for r in range(2)],
        [[H_Q8[r][c] for c in range(2)] for r in range(2)],
    ]
    H_hzh = build_fk_hamiltonian_dense(1, mats_hzh, use_q8=True)
    alpha_1 = Fraction(1, 16)
    mu_1 = frac_div(alpha_1, 2 * (1 + alpha_1))
    lam_1 = frac_div(mu_1, 2 * 16)
    I2_q8 = [[Q8_ONE, Q8_ZERO], [Q8_ZERO, Q8_ONE]]
    Z_q8 = [[Q8_ONE, Q8_ZERO], [Q8_ZERO, Q8_MONE]]
    X_q8 = [[Q8_ZERO, Q8_ONE], [Q8_ONE, Q8_ZERO]]
    H_q8 = [[Q8_ISQRT2, Q8_ISQRT2], [Q8_ISQRT2, -Q8_ISQRT2]]
    HZ_q8 = mat_mul_dense(H_q8, Z_q8, use_q8=True)
    P0u_q8 = [[Q8_ONE, Q8_ZERO], [Q8_ZERO, Q8_ZERO]]
    P0d_q8 = [[Q8_ZERO, Q8_ZERO], [Q8_ZERO, Q8_ONE]]
    P0uX_q8 = mat_mul_dense(P0u_q8, X_q8, use_q8=True)
    P0dX_q8 = mat_mul_dense(P0d_q8, X_q8, use_q8=True)

    def make_q8_blk(dim_w, L_c, blocks):
        tot_c = dim_w * (L_c + 1)
        S = [[Q8_ZERO] * tot_c for _ in range(dim_w)]
        for t_idx, M_t in blocks:
            b = t_idx * dim_w
            for r in range(dim_w):
                for c in range(dim_w):
                    S[r][b + c] = S[r][b + c] + M_t[r][c]
        return S

    def sc_q8(M, f):
        qf = f if type(f) is Q8 else Q8(f)
        return [[M[r][c] * qf for c in range(len(M[0]))] for r in range(len(M))]

    hzh_sos = [
        (Fraction(1, 8), make_q8_blk(2, 3, [(2, I2_q8), (1, sc_q8(Z_q8, -1))])),
        (Fraction(1, 16), make_q8_blk(2, 3, [
            (3, sc_q8(I2_q8, -1)), (2, sc_q8(H_q8, 2)),
            (1, sc_q8(HZ_q8, -2)), (0, X_q8),
        ])),
        (Fraction(1, 8), make_q8_blk(2, 3, [
            (3, I2_q8), (2, sc_q8(H_q8, -1)),
            (1, sc_q8(HZ_q8, -1)), (0, X_q8),
        ])),
        (alpha_1, make_q8_blk(2, 3, [(3, P0u_q8), (0, sc_q8(P0uX_q8, -1))])),
        (Fraction(1) - mu_1, make_q8_blk(2, 3, [(0, P0d_q8)])),
        (Fraction(1) + alpha_1, make_q8_blk(2, 3, [
            (3, P0d_q8), (0, sc_q8(P0dX_q8, -frac_div(alpha_1, 1 + alpha_1))),
        ])),
        (mu_1, make_q8_blk(2, 3, [(0, P0u_q8)])),
    ]
    for w, S_l in build_bidiagonal_clock_lift_sos(2, mats_hzh, 2 * mu_1, 2 * lam_1, use_q8=True):
        hzh_sos.append((w * Fraction(1, 2), S_l))
    recon_hzh = [[Q8_ZERO] * 8 for _ in range(8)]
    for w, S in hzh_sos:
        check(w > 0, "c03_p1_hzh_w_pos")
        add_sos_term(recon_hzh, Q8(w), S, use_q8=True)
    target_hzh = [list(row) for row in H_hzh]
    for i in range(8):
        target_hzh[i][i] = target_hzh[i][i] - Q8(lam_1)
    check(recon_hzh == target_hzh, "c03_p1_hzh_exact_deg1_sos_identity")

    # Explicit degree-1 Heisenberg-wire algebraic ideal refutation replay for C = H Z H,
    # with every gate generator independently validated against exact 2x2 Q(zeta_8) conjugation:
    def conj_op_local(U, A):
        return mat_mul_dense(mat_mul_dense(mat_dagger(U, True), A, True), U, True)

    check(conj_op_local(H_q8, X_q8) == Z_q8, "c03_p1_hzh_mat_G1_H_X_H_eq_Z")
    check(conj_op_local(Z_q8, X_q8) == sc_q8(X_q8, -1), "c03_p1_hzh_mat_G2_Z_X_Z_eq_negX")
    check(conj_op_local(H_q8, Z_q8) == X_q8, "c03_p1_hzh_mat_G3_H_Z_H_eq_X")
    hzh_gens = [
        ("G_out", Fraction(-1), {(("Z", 0, 3),): Fraction(1), (): Fraction(-1)}),
        ("G_3", Fraction(1), {(("Z", 0, 3),): Fraction(1), (("X", 0, 2),): Fraction(-1)}),
        ("G_2", Fraction(1), {(("X", 0, 2),): Fraction(1), (("X", 0, 1),): Fraction(1)}),
        ("G_1", Fraction(-1), {(("X", 0, 1),): Fraction(1), (("Z", 0, 0),): Fraction(-1)}),
        ("G_in", Fraction(-1), {(("Z", 0, 0),): Fraction(1), (): Fraction(-1)}),
    ]
    hzh_sum = {}
    hzh_max_unred_deg = 0
    for gname, coeff, gpoly in hzh_gens:
        gdeg = max(len(w) for w in gpoly)
        check(gdeg == 1, f"c03_p1_hzh_wire_gen_deg1_{gname}")
        if gdeg > hzh_max_unred_deg:
            hzh_max_unred_deg = gdeg
        for w, c in gpoly.items():
            nv = hzh_sum.get(w, Fraction(0)) + coeff * c
            if nv == 0:
                hzh_sum.pop(w, None)
            else:
                hzh_sum[w] = nv
    check(hzh_sum == {(): Fraction(2)} and hzh_max_unred_deg == 1, "c03_p1_hzh_heisenberg_deg1_refutation")
    # Negative controls: deleting any single generator breaks 2I
    for drop_idx, (drop_name, _, _) in enumerate(hzh_gens):
        part_sum = {}
        for j_idx, (_, coeff, gpoly) in enumerate(hzh_gens):
            if j_idx == drop_idx:
                continue
            for w, c in gpoly.items():
                nv = part_sum.get(w, Fraction(0)) + coeff * c
                if nv == 0:
                    part_sum.pop(w, None)
                else:
                    part_sum[w] = nv
        check(part_sum != {(): Fraction(2)}, f"c03_p1_hzh_heisenberg_drop_{drop_name}_fails")

    # (P2) 3-qubit CCZ gadgets: tracked weight 3 UB, Q(sqrt(2)) FK cert, & level-2 unred deg-4 refutation
    st_ccz = [Q8_ONE] + [Q8_ZERO] * 7
    for q in range(3):
        st_ccz = sv_apply_1q(st_ccz, 3, q, H_Q8)
    st_ccz = sv_apply_ccz(st_ccz, 3, 0, 1, 2)
    inv_m2_ccz = sv_stabilizer_renyi2_inv(st_ccz, 3)
    check(inv_m2_ccz == Q8(Fraction(11, 32)), "c03_p2_ccz_state_magic_11_32")
    st_ccz = sv_apply_1q(st_ccz, 3, 0, X_Q8)
    st_ccz = sv_apply_ccz(st_ccz, 3, 0, 1, 2)
    st_ccz = sv_apply_cz(st_ccz, 3, 1, 2)
    st_ccz = sv_apply_1q(st_ccz, 3, 0, Z_Q8)
    for q in range(3):
        st_ccz = sv_apply_1q(st_ccz, 3, q, H_Q8)
    check(sv_expect_z0(st_ccz, 3) == Q8_MONE, "c03_p2a_ccz_q0_beta_neg1")

    H3_mat = [[Q8_ZERO] * 8 for _ in range(8)]
    inv2_is2 = Q8_ISQRT2 * Q8_ISQRT2 * Q8_ISQRT2
    for r in range(8):
        for c in range(8):
            sgn = -1 if ((r & c).bit_count() & 1) else 1
            H3_mat[r][c] = inv2_is2 if sgn == 1 else -inv2_is2

    def rat_to_q8_mat(M):
        return [[Q8(v) for v in row] for row in M]

    CCZ_q8 = rat_to_q8_mat(make_gate_mat_rat(3, "CCZ", (0, 1, 2)))
    CZ12_q8 = rat_to_q8_mat(make_gate_mat_rat(3, "CZ", (1, 2)))
    X0_3q = rat_to_q8_mat(make_gate_mat_rat(3, "X", (0,)))
    Z0_3q = rat_to_q8_mat(make_gate_mat_rat(3, "Z", (0,)))
    Z1_3q = rat_to_q8_mat(make_gate_mat_rat(3, "Z", (1,)))
    Z2_3q = rat_to_q8_mat(make_gate_mat_rat(3, "Z", (2,)))
    I3_q8 = [[Q8_ONE if r == c else Q8_ZERO for c in range(8)] for r in range(8)]

    def conj_op(U, A):
        return mat_mul_dense(mat_mul_dense(mat_dagger(U, True), A, True), U, True)

    Z1Z2_3q = mat_mul_dense(Z1_3q, Z2_3q, True)
    cz_poly = [
        [(I3_q8[r][c] + Z1_3q[r][c] + Z2_3q[r][c] - Z1Z2_3q[r][c]) * Q8_HALF for c in range(8)]
        for r in range(8)
    ]
    check(cz_poly == CZ12_q8, "c03_p2_cz12_pauli_expansion")
    ccz_x0 = conj_op(CCZ_q8, X0_3q)
    check(ccz_x0 == mat_mul_dense(X0_3q, CZ12_q8, True), "c03_p2_ccz_heisenberg_wt3")
    check(operator_max_pauli_weight(ccz_x0, 3, use_q8=True) == 3, "c03_p2_ccz_x0_exact_wt3")

    # (P2-b) 7-step backward Heisenberg tracking on C_CCZ_q1
    A = Z1_3q
    A = conj_op(H3_mat, A)
    A = conj_op(Z1_3q, A)
    A = conj_op(CZ12_q8, A)
    check(operator_max_pauli_weight(A, 3, use_q8=True) == 2, "c03_p2b_step_cz_wt2")
    A = conj_op(CCZ_q8, A)
    check(operator_max_pauli_weight(A, 3, use_q8=True) == 3, "c03_p2b_step_ccz1_wt3")
    A = conj_op(X0_3q, A)
    check(operator_max_pauli_weight(A, 3, use_q8=True) == 3, "c03_p2b_step_x0_wt3")
    A = conj_op(CCZ_q8, A)
    check(operator_max_pauli_weight(A, 3, use_q8=True) == 1, "c03_p2b_step_ccz2_collapse_wt1")
    A = conj_op(H3_mat, A)
    check(A == sc_q8(Z1_3q, -1), "c03_p2b_ccz_q1_heisenberg_ub_refuted")

    # (P2-c) Grouped 6-gate FK certificate over Q(sqrt(2)) on C_CCZ_fk
    X1_3q = rat_to_q8_mat(make_gate_mat_rat(3, "X", (1,)))
    CZ02_q8 = rat_to_q8_mat(make_gate_mat_rat(3, "CZ", (0, 2)))
    Z0H3 = mat_mul_dense(H3_mat, Z0_3q, use_q8=True)
    gates_ccz_fk = [H3_mat, CCZ_q8, X1_3q, CCZ_q8, CZ02_q8, Z0H3]
    v_ccz = [Q8_ONE] + [Q8_ZERO] * 7
    for G_m in gates_ccz_fk:
        nv = [Q8_ZERO] * 8
        for r in range(8):
            s = Q8_ZERO
            for c in range(8):
                if not G_m[r][c].is_zero() and not v_ccz[c].is_zero():
                    s = s + G_m[r][c] * v_ccz[c]
            nv[r] = s
        v_ccz = nv
    check(sv_expect_z0(v_ccz, 3) == Q8_MONE, "c03_p2c_ccz_fk_beta_neg1")
    H_ccz_fk = build_fk_hamiltonian_dense(3, gates_ccz_fk, use_q8=True)
    tot_ccz = 8 * (len(gates_ccz_fk) + 1)
    lam_ccz = Fraction(1, 64)
    A_q2 = [list(row) for row in H_ccz_fk]
    for i in range(tot_ccz):
        A_q2[i][i] = A_q2[i][i] - Q8(lam_ccz)
    for k in range(tot_ccz):
        dk = A_q2[k][k]
        check(dk.as_qsqrt2_pos(), f"c03_p2c_ccz_fk_qsqrt2_piv_{k}")
        inv_dk = dk.inv_qsqrt2()
        row_k = A_q2[k]
        for i in range(k + 1, tot_ccz):
            lik = row_k[i]
            if not lik.is_zero():
                fac = lik * inv_dk
                row_i = A_q2[i]
                for j in range(i, tot_ccz):
                    if not row_k[j].is_zero():
                        val = row_i[j] - fac * row_k[j]
                        row_i[j] = val
                        A_q2[j][i] = val

    # (P3) 2-qubit non-mirror 6-T Clifford+T CS-interference circuit C_CS_6T
    st2 = [Q8_ONE, Q8_ZERO, Q8_ZERO, Q8_ZERO]
    st2 = sv_apply_1q(st2, 2, 0, H_Q8)
    st2 = sv_apply_1q(st2, 2, 1, H_Q8)
    st2 = sv_apply_1q(st2, 2, 0, T_Q8)
    st2 = sv_apply_1q(st2, 2, 1, T_Q8)
    st2 = sv_apply_cnot(st2, 2, 0, 1)
    st2 = sv_apply_1q(st2, 2, 1, TDG_Q8)
    st2 = sv_apply_cnot(st2, 2, 0, 1)
    inv_m2_cs = sv_stabilizer_renyi2_inv(st2, 2)
    check(inv_m2_cs == Q8(Fraction(7, 16)), "c03_p3_cs_magic_7_16")
    st2 = sv_apply_1q(st2, 2, 0, X_Q8)
    st2 = sv_apply_1q(st2, 2, 0, T_Q8)
    st2 = sv_apply_1q(st2, 2, 1, T_Q8)
    st2 = sv_apply_cnot(st2, 2, 0, 1)
    st2 = sv_apply_1q(st2, 2, 1, TDG_Q8)
    st2 = sv_apply_cnot(st2, 2, 0, 1)
    st2 = sv_apply_1q(st2, 2, 1, S_Q8)
    st2 = sv_apply_1q(st2, 2, 0, Z_Q8)
    st2 = sv_apply_1q(st2, 2, 0, H_Q8)
    st2 = sv_apply_1q(st2, 2, 1, H_Q8)
    check(sv_expect_z0(st2, 2) == Q8_MONE, "c03_p3_cs_6t_beta_neg1")
    check(st2[3] == Q8_ONE, "c03_p3_cs_6t_final_11")

    def q8_1q_on_2q(mat1, q):
        out = [[Q8_ZERO] * 4 for _ in range(4)]
        for x in range(4):
            b = (x >> (1 - q)) & 1
            for b2 in (0, 1):
                y = (x & ~(1 << (1 - q))) | (b2 << (1 - q))
                out[y][x] = mat1[b2][b]
        return out

    CNOT01_q8 = rat_to_q8_mat(make_gate_mat_rat(2, "CNOT", (0, 1)))
    cs_6t_gates = [
        q8_1q_on_2q(H_Q8, 0), q8_1q_on_2q(H_Q8, 1),
        q8_1q_on_2q(T_Q8, 0), q8_1q_on_2q(T_Q8, 1), CNOT01_q8, q8_1q_on_2q(TDG_Q8, 1), CNOT01_q8,
        q8_1q_on_2q(X_Q8, 0),
        q8_1q_on_2q(T_Q8, 0), q8_1q_on_2q(T_Q8, 1), CNOT01_q8, q8_1q_on_2q(TDG_Q8, 1), CNOT01_q8,
        q8_1q_on_2q(S_Q8, 1), q8_1q_on_2q(Z_Q8, 0),
        q8_1q_on_2q(H_Q8, 0), q8_1q_on_2q(H_Q8, 1),
    ]
    Z0_2q = q8_1q_on_2q(Z_Q8, 0)
    obs = Z0_2q
    max_w_cs6t = 0
    for G_m in reversed(cs_6t_gates):
        obs = conj_op(G_m, obs)
        w = operator_max_pauli_weight(obs, 2, use_q8=True)
        if w > max_w_cs6t:
            max_w_cs6t = w
    check(max_w_cs6t == 2, "c03_p3_cs_6t_tracked_pauli_wt2")
    check(obs[0][0] == Q8_MONE and obs == sc_q8(Z0_2q, -1), "c03_p3_cs_6t_heisenberg_refuted_neg_z0")

    # Sparse ordered-word algebra (zero cross-layer commutation)
    def ow_reduce_same_layer(word):
        out = []
        i = 0
        n_w = len(word)
        while i < n_w:
            lay = word[i][2]
            j = i
            while j < n_w and word[j][2] == lay:
                j += 1
            run = list(word[i:j])
            q_seen = {}
            for pt, q, _ in run:
                if q in q_seen and q_seen[q] != pt:
                    raise RuntimeError(f"Unexpected same-qubit X/Z collision in run: {run}")
                q_seen[q] = pt
            counts = {}
            for sym in run:
                counts[sym] = counts.get(sym, 0) + 1
            kept = [sym for sym, cnt in counts.items() if cnt & 1]
            kept.sort(key=lambda s: (0 if s == ("Z", 3, 3) else (2 if s[0] == "X" else 1), s[1], s[0]))
            out.extend(kept)
            i = j
        changed = True
        while changed:
            changed = False
            nxt = []
            k_i = 0
            while k_i < len(out):
                if k_i + 1 < len(out) and out[k_i] == out[k_i + 1]:
                    k_i += 2
                    changed = True
                else:
                    nxt.append(out[k_i])
                    k_i += 1
            out = nxt
        return tuple(out)

    def ow_add(p1, p2, scale2=Fraction(1)):
        res = dict(p1)
        for w, c in p2.items():
            nv = res.get(w, Fraction(0)) + c * scale2
            if nv == 0:
                res.pop(w, None)
            else:
                res[w] = nv
        return res

    def ow_mul(p1, p2):
        res = {}
        for w1, c1 in p1.items():
            for w2, c2 in p2.items():
                w = ow_reduce_same_layer(w1 + w2)
                nv = res.get(w, Fraction(0)) + c1 * c2
                if nv == 0:
                    res.pop(w, None)
                else:
                    res[w] = nv
        return res

    def ow_max_deg(poly):
        return max((len(w) for w in poly.keys()), default=0)

    def ow_subst_symbol(poly, target_sym, repl_poly, max_unred_budget=None, tag="subst"):
        gen_deg = max(1, ow_max_deg(repl_poly))
        res = {}
        for w, c in poly.items():
            if max_unred_budget is not None and target_sym in w:
                idx_t = w.index(target_sym)
                check(target_sym not in w[idx_t + 1:], f"c03_ow_single_occ_{tag}")
                unred_d = idx_t + gen_deg + (len(w) - idx_t - 1)
                check(unred_d <= max_unred_budget, f"c03_ow_unred_deg_le_{max_unred_budget}_{tag}")
            cur = {(): c}
            for sym in w:
                if sym == target_sym:
                    cur = ow_mul(cur, repl_poly)
                else:
                    cur = ow_mul(cur, {(sym,): Fraction(1)})
            res = ow_add(res, cur)
        return res

    def ow_elim_right_stabilizer(poly, stab_sym, max_unred_budget=None, tag="stab"):
        poly_red = {}
        mult_M = {}
        for w, c in poly.items():
            if stab_sym in w:
                idx = w.index(stab_sym)
                lay_s = stab_sym[2]
                for tail_sym in w[idx + 1:]:
                    check(tail_sym[2] == lay_s and tail_sym[1] != stab_sym[1], "c03_ow_stab_moves_right")
                w_wo = w[:idx] + w[idx + 1:]
                if max_unred_budget is not None:
                    check(len(w_wo) + 1 <= max_unred_budget, f"c03_ow_stab_unred_le_{max_unred_budget}_{tag}")
                mult_M = ow_add(mult_M, {w_wo: c})
                poly_red = ow_add(poly_red, {w_wo: c})
            else:
                poly_red = ow_add(poly_red, {w: c})
        diff_chk = ow_add(poly, poly_red, Fraction(-1))
        rhs_chk = ow_mul(mult_M, {(stab_sym,): Fraction(1), (): Fraction(-1)})
        check(diff_chk == rhs_chk, f"c03_ow_right_stab_ideal_exact_{stab_sym}")
        return poly_red, mult_M

    # Independent 8x8 matrix-conjugation validation of every gate relation used in C_CCZ_q0
    # Circuit layers 1..7: H3, CCZ, X0, CCZ, CZ12, Z0, H3
    check(conj_op(H3_mat, X0_3q) == Z0_3q, "c03_p2_l2_mat_L1_H3_X0")
    check(conj_op(CCZ_q8, X0_3q) == mat_mul_dense(X0_3q, cz_poly, True), "c03_p2_l2_mat_L2_CCZ_X0")
    check(conj_op(CCZ_q8, Z1_3q) == Z1_3q and conj_op(CCZ_q8, Z2_3q) == Z2_3q, "c03_p2_l2_mat_L2_CCZ_Z1Z2")
    check(conj_op(X0_3q, Z1_3q) == Z1_3q and conj_op(X0_3q, Z2_3q) == Z2_3q, "c03_p2_l2_mat_L3_X0_Z1Z2")
    check(conj_op(X0_3q, X0_3q) == X0_3q, "c03_p2_l2_mat_L3_X0_X0")
    check(conj_op(CCZ_q8, X0_3q) == mat_mul_dense(X0_3q, cz_poly, True), "c03_p2_l2_mat_L4_CCZ_X0")
    check(conj_op(CZ12_q8, X0_3q) == X0_3q, "c03_p2_l2_mat_L5_CZ12_X0")
    check(conj_op(Z0_3q, X0_3q) == sc_q8(X0_3q, -1), "c03_p2_l2_mat_L6_Z0_X0")
    check(conj_op(H3_mat, Z0_3q) == X0_3q, "c03_p2_l2_mat_L7_H3_Z0")

    # Explicit NPA level-2 (unreduced degree <= 4) 17-term ordered-word refutation on C_CCZ_q0
    z0_0_c, z0_7_c = ("Z", 0, 0), ("Z", 0, 7)
    x0_1, x0_2, x0_3, x0_4, x0_5, x0_6 = (
        ("X", 0, 1), ("X", 0, 2), ("X", 0, 3), ("X", 0, 4), ("X", 0, 5), ("X", 0, 6),
    )

    def make_C_layer(lay):
        z1, z2 = ("Z", 1, lay), ("Z", 2, lay)
        return {
            (): Fraction(1, 2),
            (z1,): Fraction(1, 2),
            (z2,): Fraction(1, 2),
            (z1, z2): Fraction(-1, 2),
        }

    C1_p = make_C_layer(1)
    C3_p = make_C_layer(3)
    I_p = {(): Fraction(1)}
    mI_p = {(): Fraction(-1)}

    g1_ccz = ow_add({(x0_2,): Fraction(1)}, ow_mul({(x0_1,): Fraction(1)}, C1_p), Fraction(-1))
    g2_ccz = ow_add({(x0_4,): Fraction(1)}, ow_mul({(x0_3,): Fraction(1)}, C3_p), Fraction(-1))
    check(ow_max_deg(g1_ccz) == 3 and ow_max_deg(g2_ccz) == 3, "c03_p2_l2_orig_ccz_gens_deg3")

    x2_C1 = ow_mul({(x0_2,): Fraction(1)}, C1_p)
    ccz_l2_terms = [
        ({(x0_2,): Fraction(1)}, g1_ccz, I_p, False, "T1_ccz1"),
        (x2_C1, {(x0_1,): Fraction(1), (z0_0_c,): Fraction(-1)}, I_p, False, "T2a_H_in"),
        (x2_C1, {(z0_0_c,): Fraction(1), (): Fraction(-1)}, I_p, True, "T2b_Z0_in"),
    ]
    for t_lay in (1, 2):
        z1_t, z1_n = ("Z", 1, t_lay), ("Z", 1, t_lay + 1)
        z2_t, z2_n = ("Z", 2, t_lay), ("Z", 2, t_lay + 1)
        u1_rel = {(z1_t,): Fraction(1), (z1_n,): Fraction(-1)}
        u2_rel = {(z2_t,): Fraction(1), (z2_n,): Fraction(-1)}
        ccz_l2_terms.extend([
            ({(x0_2,): Fraction(1, 2)}, u1_rel, I_p, False, f"T3_lin1_t{t_lay}"),
            ({(x0_2,): Fraction(1, 2)}, u2_rel, I_p, False, f"T3_lin2_t{t_lay}"),
            ({(x0_2,): Fraction(-1, 2)}, u1_rel, {(z2_t,): Fraction(1)}, False, f"T3_quad1_t{t_lay}"),
            ({(x0_2, z1_n): Fraction(-1, 2)}, u2_rel, I_p, False, f"T3_quad2_t{t_lay}"),
        ])
    ccz_l2_terms.extend([
        (I_p, {(x0_2,): Fraction(1), (x0_3,): Fraction(-1)}, C3_p, False, "T4_x0_untouch"),
        (mI_p, g2_ccz, I_p, False, "T5_ccz2"),
        (I_p, {(x0_4,): Fraction(1), (x0_5,): Fraction(-1)}, I_p, False, "T6a_cz12_untouch"),
        (I_p, {(x0_5,): Fraction(1), (x0_6,): Fraction(1)}, I_p, False, "T6b_z0_flip"),
        (I_p, {(z0_7_c,): Fraction(1), (x0_6,): Fraction(-1)}, I_p, False, "T6c_H_out"),
        (mI_p, {(z0_7_c,): Fraction(1), (): Fraction(-1)}, I_p, True, "T6d_Z0_false_out"),
    ])

    check(len(ccz_l2_terms) == 17, "c03_p2_l2_exact_17_terms")
    ccz_l2_sum = {}
    ccz_l2_max_unred_deg = 0
    for L_p, G_p, R_p, is_bdry, tag_t in ccz_l2_terms:
        unred = ow_max_deg(L_p) + ow_max_deg(G_p) + ow_max_deg(R_p)
        check(unred <= 4, f"c03_p2_l2_unreduced_deg_le_4_{tag_t}")
        if is_bdry:
            check(R_p == I_p, f"c03_p2_l2_boundary_left_ideal_only_{tag_t}")
        if unred > ccz_l2_max_unred_deg:
            ccz_l2_max_unred_deg = unred
        ccz_l2_sum = ow_add(ccz_l2_sum, ow_mul(ow_mul(L_p, G_p), R_p))
    check(ccz_l2_max_unred_deg == 4, "c03_p2_l2_max_unreduced_deg_exact_4")
    check(ccz_l2_sum == {(): Fraction(2)}, "c03_p2_l2_exact_level2_unred_deg4_refutation_2_eq_0")

    # (P4) 6-qubit 5-layer cubic bent-function Rotteler hidden-shift circuit
    rott_6q_layers = [
        [("H", (q,)) for q in range(6)],
        [("Z", (3,)), ("CZ", (0, 3)), ("CZ", (1, 4)), ("CZ", (2, 5)), ("CCZ", (3, 4, 5))],
        [("H", (q,)) for q in range(6)],
        [("CZ", (0, 3)), ("CZ", (1, 4)), ("CZ", (2, 5)), ("CCZ", (0, 1, 2))],
        [("H", (q,)) for q in range(6)],
    ]

    def run_6q_sv(layers):
        st_l = [Q8_ONE] + [Q8_ZERO] * 63
        for lay in layers:
            for gk, gq in lay:
                if gk == "H":
                    st_l = sv_apply_1q(st_l, 6, gq[0], H_Q8)
                elif gk == "Z":
                    st_l = sv_apply_1q(st_l, 6, gq[0], Z_Q8)
                elif gk == "CZ":
                    st_l = sv_apply_cz(st_l, 6, gq[0], gq[1])
                elif gk == "CCZ":
                    st_l = sv_apply_ccz(st_l, 6, gq[0], gq[1], gq[2])
                else:
                    raise RuntimeError(f"Unknown Rotteler gate: {gk}")
        return st_l

    st6 = run_6q_sv(rott_6q_layers)
    check(sv_expect_z0(st6, 6) == Q8_MONE, "c03_p4_rotteler_6q_beta_neg1")
    check(st6[32] == Q8_ONE, "c03_p4_rotteler_6q_state_100000")

    def conj_sym_through_layer(lay_gates, p_char, q_tgt, src_layer):
        if all(gk == "H" for gk, _ in lay_gates):
            h_qs = {gq[0] for _, gq in lay_gates}
            if q_tgt in h_qs:
                np = "X" if p_char == "Z" else "Z"
                return {((np, q_tgt, src_layer),): Fraction(1)}
            return {((p_char, q_tgt, src_layer),): Fraction(1)}
        if p_char == "Z":
            return {((p_char, q_tgt, src_layer),): Fraction(1)}
        cur = {(("X", q_tgt, src_layer),): Fraction(1)}
        for gk, gq in lay_gates:
            if q_tgt not in gq:
                continue
            if gk == "Z":
                cur = ow_mul(cur, {(): Fraction(-1)})
            elif gk == "CZ":
                other = gq[1] if gq[0] == q_tgt else gq[0]
                cur = ow_mul(cur, {(("Z", other, src_layer),): Fraction(1)})
            elif gk == "CCZ":
                others = [x for x in gq if x != q_tgt]
                o1, o2 = others[0], others[1]
                cz_o12 = {
                    (): Fraction(1, 2),
                    (("Z", o1, src_layer),): Fraction(1, 2),
                    (("Z", o2, src_layer),): Fraction(1, 2),
                    (("Z", o1, src_layer), ("Z", o2, src_layer)): Fraction(-1, 2),
                }
                cur = ow_mul(cur, cz_o12)
            else:
                raise RuntimeError(f"Unsupported gate in layer conjugation: {gk}")
        return cur

    def replay_rotteler_6q_ordered_word(layers, audit_unred=False):
        budget = 6 if audit_unred else None
        p_z0_5 = conj_sym_through_layer(layers[4], "Z", 0, 4)
        if p_z0_5 != {(("X", 0, 4),): Fraction(1)}:
            return (False, [ow_max_deg(p_z0_5)])
        p_l3 = conj_sym_through_layer(layers[3], "X", 0, 3)

        R_sym, A_sym, B_sym, D_sym = ("X", 0, 3), ("Z", 1, 3), ("Z", 2, 3), ("Z", 3, 3)
        # Step-by-step elementary layer 3 -> 2 (Hadamard) then layer 2 -> 1 (first oracle),
        # auditing unreduced multiplier degree <= 6 before canonicalization at every step
        R_2 = conj_sym_through_layer(layers[2], "X", 0, 2)
        A_2 = conj_sym_through_layer(layers[2], "Z", 1, 2)
        B_2 = conj_sym_through_layer(layers[2], "Z", 2, 2)
        D_2 = conj_sym_through_layer(layers[2], "Z", 3, 2)
        R_1 = conj_sym_through_layer(layers[1], "Z", 0, 1)
        A_1 = conj_sym_through_layer(layers[1], "X", 1, 1)
        B_1 = conj_sym_through_layer(layers[1], "X", 2, 1)
        D_1 = conj_sym_through_layer(layers[1], "X", 3, 1)

        degs = [ow_max_deg(p_l3)]
        # Layer 3 -> 2 elementary substitutions
        p_s1_l2 = ow_subst_symbol(p_l3, R_sym, R_2, budget, "rott_R_3to2")
        p_s1 = ow_subst_symbol(p_s1_l2, ("Z", 0, 2), R_1, budget, "rott_R_2to1")
        degs.append(ow_max_deg(p_s1))
        p_s2_l2 = ow_subst_symbol(p_s1, A_sym, A_2, budget, "rott_A_3to2")
        p_s2 = ow_subst_symbol(p_s2_l2, ("X", 1, 2), A_1, budget, "rott_A_2to1")
        degs.append(ow_max_deg(p_s2))
        p_s3_l2 = ow_subst_symbol(p_s2, B_sym, B_2, budget, "rott_B_3to2")
        p_s3 = ow_subst_symbol(p_s3_l2, ("X", 2, 2), B_1, budget, "rott_B_2to1")
        degs.append(ow_max_deg(p_s3))

        # Layer 1 -> 0 substitutions and right-boundary eliminations on qubits 2, 1
        l0_2 = conj_sym_through_layer(layers[0], "X", 2, 0)
        p_l0_2 = ow_subst_symbol(p_s3, ("X", 2, 1), l0_2, budget, "rott_q2_1to0")
        degs.append(ow_max_deg(p_l0_2))
        if l0_2 == {(("Z", 2, 0),): Fraction(1)}:
            p_r1, mult_2 = ow_elim_right_stabilizer(p_l0_2, ("Z", 2, 0), budget, "rott_elim_z2")
            degs.append(ow_max_deg(mult_2) + 1 if mult_2 else 0)
        else:
            p_r1 = p_l0_2
            degs.append(0)

        l0_1 = conj_sym_through_layer(layers[0], "X", 1, 0)
        p_l0_1 = ow_subst_symbol(p_r1, ("X", 1, 1), l0_1, budget, "rott_q1_1to0")
        degs.append(ow_max_deg(p_l0_1))
        if l0_1 == {(("Z", 1, 0),): Fraction(1)}:
            p_right, mult_1 = ow_elim_right_stabilizer(p_l0_1, ("Z", 1, 0), budget, "rott_elim_z1")
            degs.append(ow_max_deg(mult_1) + 1 if mult_1 else 0)
        else:
            p_right = p_l0_1
            degs.append(0)
        degs.append(ow_max_deg(p_right))

        # Degree-saving algebraic step: D*(D - D_2) + D*(D_2 - D_1) = D*(D - D_1)
        rel_D_3to2 = ow_add({(D_sym,): Fraction(1)}, D_2, Fraction(-1))
        rel_D_2to1 = ow_add(D_2, D_1, Fraction(-1))
        if audit_unred:
            check(1 + ow_max_deg(rel_D_3to2) <= 6, "c03_rott_D_3to2_unred_le_6")
            check(1 + ow_max_deg(rel_D_2to1) <= 6, "c03_rott_D_2to1_unred_le_6")
        D_rel_D = ow_add(
            ow_mul({(D_sym,): Fraction(1)}, rel_D_3to2),
            ow_mul({(D_sym,): Fraction(1)}, rel_D_2to1),
        )
        degs.append(ow_max_deg(D_rel_D))
        l0_3 = conj_sym_through_layer(layers[0], "X", 3, 0)
        D_rel_D_l0 = ow_subst_symbol(D_rel_D, ("X", 3, 1), l0_3, budget, "rott_q3_1to0")
        degs.append(ow_max_deg(D_rel_D_l0))
        if l0_3 == {(("Z", 3, 0),): Fraction(1)}:
            D_rel_D_red, mult_3 = ow_elim_right_stabilizer(D_rel_D_l0, ("Z", 3, 0), budget, "rott_elim_z3")
            degs.append(ow_max_deg(mult_3) + 1 if mult_3 else 0)
        else:
            D_rel_D_red = D_rel_D_l0
            degs.append(0)

        combined = ow_add(D_rel_D_red, p_right, Fraction(-1))
        return (combined == {(): Fraction(1)}, degs)

    rott_ok, rott_step_degs = replay_rotteler_6q_ordered_word(rott_6q_layers, audit_unred=True)
    check(rott_ok, "c03_p4_rotteler_6q_gate_derived_ordered_word_refuted")
    check(
        rott_step_degs == [4, 4, 5, 6, 6, 6, 5, 5, 4, 5, 5, 5],
        "c03_p4_rotteler_6q_exact_word_lengths_incl_layer0",
    )
    check(max(rott_step_degs) == 6, "c03_p4_rotteler_6q_max_ordered_word_deg6")

    neg_controls_passed = {}
    for ctrl_name, lay_idx, drop_gate, exp_beta in (
        ("no_ccz", 3, ("CCZ", (0, 1, 2)), Q8(Fraction(-1, 2))),
        ("no_H1", 0, ("H", (1,)), Q8(Fraction(-1, 2))),
        ("no_H2", 0, ("H", (2,)), Q8(Fraction(-1, 2))),
        ("no_H3", 0, ("H", (3,)), Q8_ZERO),
    ):
        mut_layers = [list(lay) for lay in rott_6q_layers]
        mut_layers[lay_idx] = [g for g in mut_layers[lay_idx] if g != drop_gate]
        check(len(mut_layers[lay_idx]) == len(rott_6q_layers[lay_idx]) - 1, f"c03_p4_ctrl_removed_{ctrl_name}")
        mut_st = run_6q_sv(mut_layers)
        check(sv_expect_z0(mut_st, 6) == exp_beta, f"c03_p4_ctrl_sv_beta_{ctrl_name}")
        mut_ok, _ = replay_rotteler_6q_ordered_word(mut_layers)
        check(not mut_ok, f"c03_p4_ctrl_replay_fails_{ctrl_name}")
        neg_controls_passed[ctrl_name] = (not mut_ok)

    def fwht_int(arr):
        n_len = len(arr)
        h = 1
        while h < n_len:
            step = h << 1
            for start in range(0, n_len, step):
                for j in range(start, start + h):
                    u_v = arr[j]
                    v_v = arr[j + h]
                    arr[j] = u_v + v_v
                    arr[j + h] = u_v - v_v
            h = step

    ckz_deriv_fourier_deg = {}
    ckz_conj_pauli_wt = {}
    ckz_deriv_top_coeff = {}
    for k in range(2, 9):
        dim_k = 1 << k
        all_y = dim_k - 1
        dim_2k = 1 << (2 * k)
        i_range = range(k) if k <= 5 else (0,)
        measured_fdeg_k = None
        measured_wt_k = None
        measured_top_k = None
        for i_wire in i_range:
            bit_i = 1 << i_wire
            vals = [0] * dim_2k
            for x in range(dim_k):
                x_shift = x << k
                for y in range(dim_k):
                    f0 = ((x & y).bit_count() + (1 if y == all_y else 0)) & 1
                    y_flip = y ^ bit_i
                    f1 = ((x & y_flip).bit_count() + (1 if y_flip == all_y else 0)) & 1
                    vals[x_shift | y] = -1 if (f0 ^ f1) else 1
            fwht_int(vals)
            max_fdeg_meas = 0
            max_w_meas = 0
            for m_mask, w_int in enumerate(vals):
                if w_int != 0:
                    w_fourier = m_mask.bit_count()
                    if w_fourier > max_fdeg_meas:
                        max_fdeg_meas = w_fourier
                    w_pauli = (m_mask | bit_i).bit_count()
                    if w_pauli > max_w_meas:
                        max_w_meas = w_pauli
            top_mask = (bit_i << k) | (all_y ^ bit_i)
            top_coeff = Fraction(vals[top_mask], dim_2k)
            expected_top = Fraction(1 if (k & 1) == 0 else -1, 1 << (k - 2))
            check(top_coeff == expected_top, f"c03_p4_fwht_deriv_top_k{k}_i{i_wire}")
            check(max_fdeg_meas == k, f"c03_p4_fwht_deriv_fourier_deg_k{k}_i{i_wire}")
            check(max_w_meas == k + 1, f"c03_p4_fwht_conj_op_wt_k{k}_i{i_wire}")
            measured_fdeg_k = max_fdeg_meas
            measured_wt_k = max_w_meas
            measured_top_k = str(top_coeff)
        ckz_deriv_fourier_deg[k] = measured_fdeg_k
        ckz_conj_pauli_wt[k] = measured_wt_k
        ckz_deriv_top_coeff[k] = measured_top_k

    return {
        "p1_clifford_deg_ub": 1,
        "p1_hzh_heisenberg_replay_terms": len(hzh_gens),
        "p1_hzh_heisenberg_max_unred_deg": hzh_max_unred_deg,
        "p2_ccz_tracked_wt_ub": 3,
        "p2_ccz_level2_terms": len(ccz_l2_terms),
        "p2_ccz_level2_max_unred_deg": ccz_l2_max_unred_deg,
        "p2_ccz_inv_m2": str(inv_m2_ccz.a),
        "p3_cs_6t_tracked_wt_ub": max_w_cs6t,
        "p3_cs_inv_m2": str(inv_m2_cs.a),
        "p4_rotteler_6q_max_deg_ub": max(rott_step_degs),
        "p4_rotteler_4_neg_controls": neg_controls_passed,
        "p4_fwht_deriv_fourier_deg_k2_to_8": ckz_deriv_fourier_deg,
        "p4_fwht_conj_op_wt_k2_to_8": ckz_conj_pauli_wt,
        "p4_fwht_wire_coverage": "all_i_for_k2..5_and_i0_for_k6..8",
    }


# ============================================================================
# Check 04: Theorem 4 — Multi-Layer Heisenberg-Wire ncSoS Lower Bound on
# Pure-Clifford Tseitin Circuits C_Tseitin(G, b)
# ============================================================================

def compute_exact_graph_expansion(m, edges):
    """Exhaustively compute min_bdry[k] for k=0..m and exact Cheeger constant h(G)."""
    min_bdry = [m * m] * (m + 1)
    min_bdry[0] = 0
    min_bdry[m] = 0
    for mask in range(1, (1 << m) - 1):
        sz = mask.bit_count()
        b = 0
        for u, v in edges:
            if ((mask >> u) & 1) != ((mask >> v) & 1):
                b += 1
        if b < min_bdry[sz]:
            min_bdry[sz] = b
    cheeger = min(Fraction(min_bdry[k], k) for k in range(1, m // 2 + 1))
    return min_bdry, cheeger


class TseitinHeisenbergModel:
    """Exact Multi-Layer Wire Pauli Group G_wire and Abelian Constraint Group C = C_X x C_Z
    for the sharp-promise (beta = -1) Clifford Tseitin circuit C_Tseitin(G, b).
    Supports both 'elementary' (2-qubit CNOT gates) and 'condensed' (3-input vertex parity).
    """
    def __init__(self, m, edges, mode="condensed"):
        self.m = m
        self.edges = edges
        self.E = len(edges)
        self.mode = mode
        self.b = [1 if v == 0 else 0 for v in range(m)]
        self.inc = [[] for _ in range(m)]
        for ei, (u, v) in enumerate(edges):
            self.inc[u].append(ei)
            self.inc[v].append(ei)
        for v in range(m):
            check(len(self.inc[v]) == 3, f"c04_tseitin_3reg_v{v}")

        self.n_phys = self.E + m + 1
        self.z_wire_names = []
        self.z_wire_phi = []
        self.z_wire_idx = {}

        def add_zw(name, x_p, z_p, neg):
            idx = len(self.z_wire_names)
            self.z_wire_names.append(name)
            self.z_wire_phi.append((x_p, z_p, neg))
            self.z_wire_idx[name] = idx
            return idx

        for ei in range(self.E):
            add_zw(f"z_e{ei}", 1 << ei, 0, 0)

        self.z_constraints = []
        for v in range(m):
            e0, e1, e2 = self.inc[v]
            qv = self.E + v
            if mode == "condensed":
                xp = (1 << e0) ^ (1 << e1) ^ (1 << e2)
                zp = 1 << qv
                yv = add_zw(f"y_v{v}", xp, zp, self.b[v])
                cmask = (1 << yv) | (1 << e0) | (1 << e1) | (1 << e2)
                self.z_constraints.append((cmask, self.b[v], 1 << v, f"V_{v}"))
            else:
                u0 = add_zw(f"u{v}_0", 0, 1 << qv, 0)
                u1 = add_zw(f"u{v}_1", 1 << e0, 1 << qv, 0)
                u2 = add_zw(f"u{v}_2", (1 << e0) ^ (1 << e1), 1 << qv, 0)
                yv = add_zw(f"y_v{v}", (1 << e0) ^ (1 << e1) ^ (1 << e2), 1 << qv, self.b[v])
                vm = 1 << v
                self.z_constraints.append((1 << u0, 0, vm, f"I_{v}"))
                self.z_constraints.append(((1 << u0) | (1 << u1) | (1 << e0), 0, vm, f"A_{v}_1"))
                self.z_constraints.append(((1 << u1) | (1 << u2) | (1 << e1), 0, vm, f"A_{v}_2"))
                self.z_constraints.append(((1 << u2) | (1 << yv) | (1 << e2), self.b[v], vm, f"A_{v}_3"))

        q_out = self.E + m
        w0 = add_zw("w_0", 0, 1 << q_out, 0)
        self.z_constraints.append((1 << w0, 0, 0, "C_in_out"))
        acc_xp = 0
        acc_zp = 1 << q_out
        acc_neg = 0
        prev_w = w0
        for k in range(m):
            yv = self.z_wire_idx[f"y_v{k}"]
            yxp, yzp, yneg = self.z_wire_phi[yv]
            acc_xp ^= yxp
            acc_zp ^= yzp
            acc_neg ^= yneg
            wk = add_zw(f"w_{k + 1}", acc_xp, acc_zp, acc_neg)
            self.z_constraints.append(((1 << wk) | (1 << prev_w) | (1 << yv), 0, 1 << k, f"C_chain_{k}"))
            prev_w = wk
        check(acc_xp == 0, "c04_tseitin_all_edge_x_cancel")
        check(acc_zp == ((1 << self.n_phys) - (1 << self.E)), "c04_tseitin_out_pure_z_vert_out")
        check(acc_neg == 1, "c04_tseitin_exact_beta_neg1")
        self.z_constraints.append((1 << prev_w, 0, 0, "C_FALSE_OUT"))

        for cmask, rhs, _, lbl in self.z_constraints:
            px, pz, pn = 0, 0, rhs
            for wi in range(len(self.z_wire_names)):
                if (cmask >> wi) & 1:
                    wx, wz, wn = self.z_wire_phi[wi]
                    px ^= wx
                    pz ^= wz
                    pn ^= wn
            if lbl.startswith("A_") or lbl.startswith("C_chain_"):
                check(px == 0 and pz == 0 and pn == 0, f"c04_gate_rel_central_{lbl}")
            elif lbl.startswith("V_"):
                check(px == 0 and pn == 0, f"c04_cond_rel_pure_z_{lbl}")
            elif lbl == "C_FALSE_OUT":
                check(px == 0 and pn == 1, "c04_false_out_pullback_neg1")
            else:
                check(px == 0 and pn == 0, f"c04_in_rel_pure_z_{lbl}")

    def build_local_character_table(self, s_min, max_wt):
        vert_c = [[] for _ in range(self.m)]
        glob_c = []
        for cm, rhs, vm, _ in self.z_constraints:
            if vm == 0:
                glob_c.append((cm, rhs))
            else:
                v = vm.bit_length() - 1
                vert_c[v].append((cm, rhs))

        vert_opts = []
        for v in range(self.m):
            cs = vert_c[v]
            opts = []
            for sm in range(1, 1 << len(cs)):
                cm_x = 0
                r_x = 0
                for bi in range(len(cs)):
                    if (sm >> bi) & 1:
                        cm_x ^= cs[bi][0]
                        r_x ^= cs[bi][1]
                opts.append((cm_x, r_x))
            vert_opts.append(opts)

        glob_opts = []
        for sm in range(1 << len(glob_c)):
            cm_x = 0
            r_x = 0
            for bi in range(len(glob_c)):
                if (sm >> bi) & 1:
                    cm_x ^= glob_c[bi][0]
                    r_x ^= glob_c[bi][1]
            glob_opts.append((cm_x, r_x))

        private_mask = [0] * self.m
        for v in range(self.m):
            pm = 1 << self.z_wire_idx[f"y_v{v}"]
            if self.mode == "elementary":
                for k_int in (0, 1, 2):
                    pm |= 1 << self.z_wire_idx[f"u{v}_{k_int}"]
            private_mask[v] = pm

        pruned_opts = []
        for v in range(self.m):
            seen = {}
            pm = private_mask[v]
            for cm_x, r_x in vert_opts[v]:
                if (cm_x & pm).bit_count() <= max_wt:
                    if cm_x in seen:
                        check(seen[cm_x] == r_x, f"c04_local_vert_consistent_v{v}")
                    else:
                        seen[cm_x] = r_x
            pruned_opts.append(list(seen.items()))

        table = {}

        def record(cm, rhs):
            if cm.bit_count() <= max_wt:
                if cm in table:
                    check(table[cm] == rhs, "c04_local_table_sign_consistent")
                else:
                    table[cm] = rhs

        def dfs(start_v, used_verts, priv_used, cur_cm, cur_rhs):
            for gcm, gr in glob_opts:
                record(cur_cm ^ gcm, cur_rhs ^ gr)
            if used_verts == s_min:
                return
            for v in range(start_v, self.m):
                pm = private_mask[v]
                for ocm, orhs in pruned_opts[v]:
                    pw = (ocm & pm).bit_count()
                    if priv_used + pw <= max_wt:
                        dfs(v + 1, used_verts + 1, priv_used + pw, cur_cm ^ ocm, cur_rhs ^ orhs)

        dfs(0, 0, 0, 0, 0)
        check(0 in table and table[0] == 0, "c04_table_identity_pos1")
        return table


def verify_tseitin_psd_moment_matrix(model, s_min, degree, run_full_ldlt_limit=120):
    """Build and verify the exact non-commutative wire-Pauli moment matrix M~ for
    C_Tseitin(G, b) at degree `degree`, decomposing into Hermitian rank-1 blocks
      M~ = bigoplus_alpha conj(u^(alpha)) (u^(alpha))^T = bigoplus_alpha v^(alpha) (v^(alpha))^dag
    (with v^(alpha) = conj(u^(alpha))).
    """
    n_zw = len(model.z_wire_names)
    z_table = model.build_local_character_table(s_min, 2 * degree)

    for cm, rhs, _, lbl in model.z_constraints:
        if cm.bit_count() <= 2 * degree:
            check(cm in z_table and z_table[cm] == rhs, f"c04_gen_sat_{lbl}")
    wm_idx = model.z_wire_idx[f"w_{model.m}"]
    check((1 << wm_idx) in z_table and z_table[1 << wm_idx] == 0, "c04_false_out_eq_pos1")

    basis = [(0, 0)]
    for i in range(n_zw):
        basis.append((1 << i, 0))
    for e in range(model.E):
        basis.append((0, 1 << e))
    basis.append((0, 1 << model.E))
    if degree >= 2:
        for i in range(n_zw):
            for j in range(i + 1, n_zw):
                basis.append(((1 << i) | (1 << j), 0))
        for e in range(model.E):
            basis.append((1 << e, 1 << e))
        basis.append((1 << wm_idx, 1 << model.E))

    q_out = model.E + model.m
    z_anti_x = [0] * n_zw
    for i in range(n_zw):
        xp, zp, _ = model.z_wire_phi[i]
        mask = xp
        if (zp >> q_out) & 1:
            mask |= (1 << model.E)
        z_anti_x[i] = mask

    def anti_parity(zm, xm):
        p = 0
        tmp = zm
        while tmp:
            lsb = tmp & -tmp
            idx = lsb.bit_length() - 1
            p ^= (z_anti_x[idx] & xm).bit_count() & 1
            tmp ^= lsb
        return p

    def mono_mul(m1, m2):
        z1, x1 = m1
        z2, x2 = m2
        z3 = z1 ^ z2
        x3 = x1 ^ x2
        p1 = anti_parity(z1, x1)
        p2 = anti_parity(z2, x2)
        p3 = anti_parity(z3, x3)
        ph = (p1 + p2 - p3 + 2 * anti_parity(z2, x1)) & 3
        return ph, (z3, x3)

    def eval_pseudo_exp(mono):
        zm, xm = mono
        if (xm >> model.E) & 1:
            return (0, 0)
        if zm not in z_table:
            return (0, 0)
        check(anti_parity(zm, xm) == 0, "c04_cz_commutes_with_cx")
        sgn = -1 if z_table[zm] else 1
        return (sgn, 0)

    def eval_entry(m1, m2):
        ph, prod = mono_mul(m1, m2)
        re, im = eval_pseudo_exp(prod)
        if ph == 0:
            return (re, im)
        if ph == 1:
            return (-im, re)
        if ph == 2:
            return (-re, -im)
        return (im, -re)

    # Exact rank-1 block decomposition M~ = bigoplus conj(u^(alpha)) (u^(alpha))^T >= 0
    B = len(basis)
    visited = [False] * B
    block_sizes = []
    for i in range(B):
        if visited[i]:
            continue
        cls = []
        u_vals = []
        for j in range(B):
            val = eval_entry(basis[i], basis[j])
            if val != (0, 0):
                cls.append(j)
                u_vals.append(val)
        for j in cls:
            check(not visited[j], "c04_equiv_classes_disjoint")
            visited[j] = True
        block_sizes.append(len(cls))
        for idx_a, ja in enumerate(cls):
            ua_re, ua_im = u_vals[idx_a]
            for idx_b, jb in enumerate(cls):
                ub_re, ub_im = u_vals[idx_b]
                exp_re = ua_re * ub_re + ua_im * ub_im
                exp_im = ua_re * ub_im - ua_im * ub_re
                got = eval_entry(basis[ja], basis[jb])
                check(got == (exp_re, exp_im), "c04_rank1_block_exact")
        cls_set = set(cls)
        if len(cls) > 1:
            for ja in cls[1:]:
                for jb in range(B):
                    if jb not in cls_set:
                        check(eval_entry(basis[ja], basis[jb]) == (0, 0), "c04_block_zero_outside")

    basis_idx = {m_key: idx for idx, m_key in enumerate(basis)}
    gate_rel_kernel_checks = 0
    quad_scalar_eq_checks = 0
    gate_rel_untested_gt_2d = 0
    for cm, rhs, _, lbl in model.z_constraints:
        bits = [wi for wi in range(n_zw) if (cm >> wi) & 1]
        sgn = -1 if rhs else 1
        if len(bits) <= 2 * degree:
            half = len(bits) // 2
            left_m = 0
            for bi in bits[:half]:
                left_m |= (1 << bi)
            right_m = cm ^ left_m
            check(
                (left_m, 0) in basis_idx and (right_m, 0) in basis_idx,
                f"c04_split_present_in_basis_{lbl}",
            )
            for k in range(B):
                vL = eval_entry(basis[k], (left_m, 0))
                vR = eval_entry(basis[k], (right_m, 0))
                check(vL == (sgn * vR[0], sgn * vR[1]), f"c04_kernel_{lbl}_k{k}")
            gate_rel_kernel_checks += 1
        else:
            gate_rel_untested_gt_2d += 1
            if degree == 1 and len(bits) == 3:
                for idx_a in range(3):
                    ba = 1 << bits[idx_a]
                    bb = 1 << bits[(idx_a + 1) % 3]
                    bc = 1 << bits[(idx_a + 2) % 3]
                    check(
                        (ba, 0) in basis_idx and (bb, 0) in basis_idx and (bc, 0) in basis_idx,
                        f"c04_d1_quad_present_{lbl}_{idx_a}",
                    )
                    v_lin = eval_entry((0, 0), (ba, 0))
                    v_quad = eval_entry((bb, 0), (bc, 0))
                    check(
                        v_lin == (sgn * v_quad[0], sgn * v_quad[1]),
                        f"c04_d1_quad_scalar_eq_{lbl}_ori{idx_a}",
                    )
                quad_scalar_eq_checks += 1
    check(
        gate_rel_kernel_checks + gate_rel_untested_gt_2d == len(model.z_constraints),
        "c04_all_constraints_accounted_for",
    )

    if B <= run_full_ldlt_limit:
        sub_indices = list(range(B))
    else:
        sub_set = []
        seen_s = set()
        for idx in range(min(B, 1 + n_zw + model.E + 1)):
            if idx not in seen_s:
                seen_s.add(idx)
                sub_set.append(idx)
        for e in range(model.E):
            k = basis_idx.get((1 << e, 1 << e))
            if k is not None and k not in seen_s:
                seen_s.add(k)
                sub_set.append(k)
        k_out_y = basis_idx.get((1 << wm_idx, 1 << model.E))
        if k_out_y is not None and k_out_y not in seen_s:
            seen_s.add(k_out_y)
            sub_set.append(k_out_y)
        for cm, _, _, _ in model.z_constraints:
            bits = [wi for wi in range(n_zw) if (cm >> wi) & 1]
            if len(bits) == 4:
                p1 = (1 << bits[0]) | (1 << bits[1])
                p2 = (1 << bits[2]) | (1 << bits[3])
                for pm in (p1, p2):
                    k = basis_idx.get((pm, 0))
                    if k is not None and k not in seen_s and len(sub_set) < run_full_ldlt_limit:
                        seen_s.add(k)
                        sub_set.append(k)
        sub_indices = sub_set[:run_full_ldlt_limit]

    S_sz = len(sub_indices)
    M_re = [[Fraction(0)] * S_sz for _ in range(S_sz)]
    M_im = [[Fraction(0)] * S_sz for _ in range(S_sz)]
    for ia, bi in enumerate(sub_indices):
        for ib, bj in enumerate(sub_indices):
            re, im = eval_entry(basis[bi], basis[bj])
            M_re[ia][ib] = Fraction(re)
            M_im[ia][ib] = Fraction(im)
    R_blk = hermitian_to_real_block(M_re, M_im)
    ok_ldlt, rk_ldlt, _ = certify_psd_ldlt(R_blk, strict=False, label=f"c04_ldlt_d{degree}_{model.mode}")
    check(ok_ldlt, f"c04_ldlt_psd_d{degree}_{model.mode}")

    return {
        "m": model.m,
        "mode": model.mode,
        "degree": degree,
        "selected_basis_size": B,
        "num_blocks": len(block_sizes),
        "max_block_size": max(block_sizes),
        "mult_parity_mask_ker_checks": gate_rel_kernel_checks,
        "mult_parity_mask_gt_2d": gate_rel_untested_gt_2d,
        "admissible_quad_scalar_eq_checks": quad_scalar_eq_checks,
        "ldlt_submatrix_dim": 2 * S_sz,
        "ldlt_rank": rk_ldlt,
        "z_table_size": len(z_table),
    }


def run_check_04_thm4_heisenberg_clifford_tseitin():
    """Theorem 4: Multi-Layer Heisenberg-Wire ncSoS lower bound on pure-Clifford
    C_Tseitin(G, b) over connected simple cubic (3-regular) graphs (m >= 4).
    Step-0 pre-normal-form contractions include untouched wires, initial Hadamard
    sector swap (Z_e^(0) <-> X_e^(1), X_e^(0) <-> Z_e^(1)), and signed degree-1
    vertex charge-flip contraction Z_{v,post} = (-1)^{b_v} r_v, X_{v,post} = X_{v,pre}.
    Explicit sufficient integer feasibility range: 8d < a := min(h(G), 1)*(floor(m/4) + 1)
    <=> d <= ceil(a/8) - 1.
    Rank-1 PSD blocks have exact conjugation conj(u) u^T = v v^dag (v = conj(u)).
    Note: The finite structural controls on Petersen (m=10, theorem floor(m/4)=2) and
    Heawood (m=14, theorem floor(m/4)=3) use modified active-set cutoffs s_min=4/3/5
    and selected/condensed operator bases outside the asymptotic theorem cutoff.
    """
    m_k, e_k = k33_graph()
    _, h_k = compute_exact_graph_expansion(m_k, e_k)
    check(h_k == Fraction(5, 3), "c04_k33_cheeger_5_3")

    m_p, e_p = petersen_graph()
    mb_p, h_p = compute_exact_graph_expansion(m_p, e_p)
    check(h_p == Fraction(1), "c04_petersen_cheeger_1")
    check(mb_p[1:m_p] == [3, 4, 5, 6, 5, 6, 5, 4, 3], "c04_petersen_min_bdry")

    m_h, e_h = heawood_graph()
    mb_h, h_h = compute_exact_graph_expansion(m_h, e_h)
    check(h_h == Fraction(1), "c04_heawood_cheeger_1")

    # Exhaustive 31-mask 5-bit partial-vertex lemma check
    cnt_F = 0
    cnt_P = 0
    for mask in range(1, 32):
        b0 = (mask >> 0) & 1
        b1 = (mask >> 1) & 1
        b2 = (mask >> 2) & 1
        b3 = (mask >> 3) & 1
        b4 = (mask >> 4) & 1
        p_v = (b0 ^ b1) + (b1 ^ b2) + (b2 ^ b3) + (b3 ^ b4)
        e_v = b1 + b2 + b3
        if b1 == 1 and b2 == 1 and b3 == 1:
            check(e_v == 3, f"c04_5bit_full_vertex_mask_{mask}")
            cnt_F += 1
        else:
            check(p_v >= 1 and e_v <= 2 * p_v, f"c04_5bit_partial_vertex_mask_{mask}")
            cnt_P += 1
    check(cnt_F == 4 and cnt_P == 27 and cnt_F + cnt_P == 31, "c04_all_31_5bit_masks_checked")

    # Witness 1: Petersen elementary 2q-CNOT d = 1
    mod_p_elem = TseitinHeisenbergModel(m_p, e_p, mode="elementary")
    w1 = verify_tseitin_psd_moment_matrix(mod_p_elem, s_min=4, degree=1, run_full_ldlt_limit=85)
    check(
        w1["mult_parity_mask_ker_checks"] == 12
        and w1["mult_parity_mask_gt_2d"] == 40
        and w1["admissible_quad_scalar_eq_checks"] == 40,
        "c04_w1_separate_mult_and_quad_counts",
    )

    # Explicit signed-residual regression (Theorem 4 Step 6): distinguish unsigned
    # support r_Z from sign rho = (-1)^{b_v} on charged constraint A_0_3 (b_0 = 1)
    # versus uncharged constraint A_1_3 (b_1 = 0) in elementary Petersen model.
    z_tab_elem = mod_p_elem.build_local_character_table(s_min=4, max_wt=3)
    c_map_elem = {lbl: (cm, rhs) for cm, rhs, _, lbl in mod_p_elem.z_constraints}
    cm_a03, rhs_a03 = c_map_elem["A_0_3"]
    cm_a13, rhs_a13 = c_map_elem["A_1_3"]
    check(rhs_a03 == 1 and rhs_a13 == 0, "c04_charged_a03_rhs1_a13_rhs0")
    for lbl_chk, cm_chk, exp_neg in (("A_0_3", cm_a03, 1), ("A_1_3", cm_a13, 0)):
        px, pz, pn = 0, 0, 0
        for wi in range(len(mod_p_elem.z_wire_names)):
            if (cm_chk >> wi) & 1:
                wx, wz, wn = mod_p_elem.z_wire_phi[wi]
                px ^= wx
                pz ^= wz
                pn ^= wn
        check((px, pz, pn) == (0, 0, exp_neg), f"c04_unsigned_pullback_{lbl_chk}")
        check(cm_chk in z_tab_elem and z_tab_elem[cm_chk] == exp_neg, f"c04_chi_loc_matches_rho_{lbl_chk}")
    # Non-vacuous multiplier test: M(u) = w_1 y_{v0} (E = +1), R = rho M(r_Z) with rho = -1,
    # M(u ^ r_Z) = w_1 u_{0,2} z_{e2} (E = -1), so E[M(u) R] = rho * E[M(u ^ r_Z)] = (-1)*(-1) = +1 = E[M(u)].
    u_w1_y0 = (1 << mod_p_elem.z_wire_idx["w_1"]) | (1 << mod_p_elem.z_wire_idx["y_v0"])
    u_shifted = u_w1_y0 ^ cm_a03
    check(u_w1_y0.bit_count() == 2 and u_shifted.bit_count() == 3, "c04_charged_mult_weights")
    check(u_w1_y0 in z_tab_elem and u_shifted in z_tab_elem, "c04_charged_mult_both_in_table")
    val_u = -1 if z_tab_elem[u_w1_y0] else 1
    val_ur = -1 if z_tab_elem[u_shifted] else 1
    rho_a03 = -1 if rhs_a03 else 1
    chi_a03 = -1 if z_tab_elem[cm_a03] else 1
    check(val_u == 1 and val_ur == -1 and rho_a03 == -1 and chi_a03 == -1, "c04_charged_mult_nonvacuous_signs")
    check(rho_a03 * val_ur == val_u and val_u - rho_a03 * val_ur == 0, "c04_charged_residual_invariance")

    # Witness 2: Petersen condensed d = 2
    mod_p_cond = TseitinHeisenbergModel(m_p, e_p, mode="condensed")
    w2 = verify_tseitin_psd_moment_matrix(mod_p_cond, s_min=3, degree=2, run_full_ldlt_limit=70)
    check(
        w2["mult_parity_mask_ker_checks"] == 22 and w2["mult_parity_mask_gt_2d"] == 0,
        "c04_w2_all_22_in_ker",
    )

    # Witness 3: Heawood condensed d = 3 Z-only block
    s_min_h = 5
    best_h = 1000
    for sz_S in range(0, 2 * s_min_h + 1):
        bS = mb_h[sz_S]
        for sz_ex in range(max(0, s_min_h + 1 - sz_S), 2 * s_min_h - sz_S + 1):
            if sz_ex == 0 and sz_S > s_min_h:
                best_h = min(best_h, bS + sz_S)
            if sz_S + sz_ex > s_min_h:
                best_h = min(best_h, bS + sz_ex + 1)
    check(best_h >= 7, "c04_heawood_s5_min_supp_ge_7")
    mod_h_cond = TseitinHeisenbergModel(m_h, e_h, mode="condensed")
    z_tab_h3 = mod_h_cond.build_local_character_table(s_min=5, max_wt=6)
    wm_h = mod_h_cond.z_wire_idx[f"w_{m_h}"]
    check((1 << wm_h) in z_tab_h3 and z_tab_h3[1 << wm_h] == 0, "c04_heawood_d3_false_out_pos1")
    h3_all_c_sat = 0
    for cm_h, rhs_h, _, lbl_h in mod_h_cond.z_constraints:
        check(cm_h in z_tab_h3 and z_tab_h3[cm_h] == rhs_h, f"c04_heawood_d3_sat_{lbl_h}")
        h3_all_c_sat += 1
    check(h3_all_c_sat == 30, "c04_heawood_d3_all_30_constraints_sat")

    h3_basis = [0]
    for i in range(len(mod_h_cond.z_wire_names)):
        h3_basis.append(1 << i)
    for v in range(m_h):
        e0, e1, e2 = mod_h_cond.inc[v]
        yv = mod_h_cond.z_wire_idx[f"y_v{v}"]
        h3_basis.append((1 << yv) | (1 << e0) | (1 << e1))
        h3_basis.append(1 << e2)
    for k in range(m_h):
        wk0 = mod_h_cond.z_wire_idx[f"w_{k}"]
        wk1 = mod_h_cond.z_wire_idx[f"w_{k + 1}"]
        h3_basis.append((1 << wk0) | (1 << wk1))
    h3_uniq = []
    seen_h = set()
    for b_m in h3_basis:
        if b_m not in seen_h:
            seen_h.add(b_m)
            h3_uniq.append(b_m)
    nh = len(h3_uniq)
    M_h3 = [[Fraction(0)] * nh for _ in range(nh)]
    for ia in range(nh):
        for ib in range(nh):
            prod = h3_uniq[ia] ^ h3_uniq[ib]
            if prod in z_tab_h3:
                M_h3[ia][ib] = Fraction(-1 if z_tab_h3[prod] else 1)
    ok_h3, rk_h3, _ = certify_psd_ldlt(M_h3, strict=False, label="c04_heawood_d3_ldlt")
    check(ok_h3, "c04_heawood_d3_psd")
    idx_h = {m_k: i for i, m_k in enumerate(h3_uniq)}
    h3_ker_checked = 0
    for v in range(m_h):
        e0, e1, e2 = mod_h_cond.inc[v]
        yv = mod_h_cond.z_wire_idx[f"y_v{v}"]
        i1 = idx_h[(1 << yv) | (1 << e0) | (1 << e1)]
        i2 = idx_h[1 << e2]
        sgn = Fraction(-1 if mod_h_cond.b[v] else 1)
        for k_row in range(nh):
            check(M_h3[k_row][i1] == sgn * M_h3[k_row][i2], f"c04_heawood_d3_ker_V{v}_{k_row}")
        h3_ker_checked += 1
    for k_c in range(m_h):
        wk0 = mod_h_cond.z_wire_idx[f"w_{k_c}"]
        wk1 = mod_h_cond.z_wire_idx[f"w_{k_c + 1}"]
        yvk = mod_h_cond.z_wire_idx[f"y_v{k_c}"]
        i1 = idx_h[(1 << wk0) | (1 << wk1)]
        i2 = idx_h[1 << yvk]
        for k_row in range(nh):
            check(M_h3[k_row][i1] == M_h3[k_row][i2], f"c04_heawood_d3_ker_C{k_c}_{k_row}")
        h3_ker_checked += 1
    for w_lbl in ("w_0", f"w_{m_h}"):
        iw = idx_h[1 << mod_h_cond.z_wire_idx[w_lbl]]
        i0 = idx_h[0]
        for k_row in range(nh):
            check(M_h3[k_row][iw] == M_h3[k_row][i0], f"c04_heawood_d3_ker_{w_lbl}_{k_row}")
        h3_ker_checked += 1
    check(h3_ker_checked == 30, "c04_heawood_d3_all_30_in_kernel")

    return {
        "cheeger": {"K33": str(h_k), "Petersen": str(h_p), "Heawood": str(h_h)},
        "charged_a03_regression_passed": True,
        "w1_petersen_elem_d1_smin4_ctrl": w1,
        "w2_petersen_cond_d2_smin3_ctrl": w2,
        "w3_heawood_cond_d3_smin5_zblock_ctrl": {
            "s_min_used": s_min_h,
            "theorem_s_min": m_h // 4,
            "min_supp_lb": best_h,
            "z_table_wt6_size": len(z_tab_h3),
            "z_only_ldlt_dim": nh,
            "z_only_ldlt_rank": rk_h3,
            "all_constraints_in_ker": h3_ker_checked,
        },
    }


# ============================================================================
# Check 05: Theorem 5 — Multi-Layer Heisenberg-Wire ncSoS Lower Bound on
# Genuinely Non-Clifford Toffoli-Tseitin & Extensive Stabilizer Extent
# ============================================================================

def run_check_05_thm5_heisenberg_nonclifford_tseitin():
    """Theorem 5: Non-Clifford Toffoli-Tseitin C_NL_Tseitin(G, b) over connected
    simple cubic (3-regular) graphs (m >= 4) under standard Multi-Layer
    Heisenberg-Wire ncSoS (ordinary layer-wise Pauli algebra + elementary gate
    relations + input/false-output left-ideal constraints; no free cross-layer
    commutation strengthening claimed) via time-indexed linear *-homomorphism T
    (deg T(P) <= 4*deg P, D = 4d + 4). Explicit sufficient integer feasibility
    range: d <= ceil(a/32) - 2 (distinct from the uniform contrapositive
    64*r >= a for any refutation degree r >= 1, with growing feasible degree
    when h(G)*n -> infinity on cubic expanders).
    Intermediate stabilizer extent satisfies (16/9)^{|M|} <= xi <= 2^m via single-qubit
    computational-basis projectors Pi_r = |r><r|_{E - M} x I and Bravyi et al. (2018)
    Prop. 1 & Eq. 31.
    """
    st_ppp = [Q8_ONE] + [Q8_ZERO] * 7
    for q in range(3):
        st_ppp = sv_apply_1q(st_ppp, 3, q, H_Q8)
    st_w_ppp = sv_apply_toffoli(st_ppp, 3, 1, 2, 0)
    check(st_w_ppp == st_ppp, "c05_wedge_fixes_ppp")

    st_000 = [Q8_ONE] + [Q8_ZERO] * 7
    st_t = list(st_000)
    for q in range(3):
        st_t = sv_apply_1q(st_t, 3, q, H_Q8)
    st_t = sv_apply_toffoli(st_t, 3, 1, 2, 0)
    for q in range(3):
        st_t = sv_apply_1q(st_t, 3, q, H_Q8)
    check(st_t == st_000, "c05_wtilde_fixes_000")

    H3_b5 = [[Q8_ZERO] * 8 for _ in range(8)]
    inv2s2_b5 = Q8_ISQRT2 * Q8_ISQRT2 * Q8_ISQRT2
    for r in range(8):
        for c in range(8):
            H3_b5[r][c] = -inv2s2_b5 if ((r & c).bit_count() & 1) else inv2s2_b5
    W3_b5_q8 = [[Q8(v) for v in row] for row in make_gate_mat_rat(3, "TOFF", (1, 2, 0))]
    Wtilde_q8 = mat_mul_dense(mat_mul_dense(H3_b5, W3_b5_q8, True), H3_b5, True)
    check(mat_mul_dense(mat_mul_dense(W3_b5_q8, H3_b5, True), Wtilde_q8, True) == H3_b5, "c05_layer1_intertwining_exact")

    I3_b5 = [[Q8_ONE if r == c else Q8_ZERO for c in range(8)] for r in range(8)]
    ZA3 = [[Q8(v) for v in row] for row in make_gate_mat_rat(3, "Z", (0,))]
    ZB3 = [[Q8(v) for v in row] for row in make_gate_mat_rat(3, "Z", (1,))]
    ZC3 = [[Q8(v) for v in row] for row in make_gate_mat_rat(3, "Z", (2,))]
    XB3 = [[Q8(v) for v in row] for row in make_gate_mat_rat(3, "X", (1,))]
    XC3 = [[Q8(v) for v in row] for row in make_gate_mat_rat(3, "X", (2,))]

    def sub_q8_m(A_m, B_m):
        return [[A_m[r][c] - B_m[r][c] for c in range(len(A_m[0]))] for r in range(len(A_m))]

    def add_q8_m(A_m, B_m):
        return [[A_m[r][c] + B_m[r][c] for c in range(len(A_m[0]))] for r in range(len(A_m))]

    def scale_q8_m(A_m, sc):
        return [[A_m[r][c] * sc for c in range(len(A_m[0]))] for r in range(len(A_m))]

    t_za_m_i = sub_q8_m(mat_mul_dense(mat_mul_dense(Wtilde_q8, ZA3, True), Wtilde_q8, True), I3_b5)
    check(t_za_m_i == sub_q8_m(ZA3, I3_b5), "c05_wtilde_input_left_ideal_ZA")
    t_zb_m_i = sub_q8_m(mat_mul_dense(mat_mul_dense(Wtilde_q8, ZB3, True), Wtilde_q8, True), I3_b5)
    rhs_zb = add_q8_m(
        sub_q8_m(ZB3, I3_b5),
        scale_q8_m(
            mat_mul_dense(mat_mul_dense(ZB3, sub_q8_m(I3_b5, XC3), True), sub_q8_m(ZA3, I3_b5), True),
            Q8_HALF,
        ),
    )
    check(t_zb_m_i == rhs_zb, "c05_wtilde_input_left_ideal_ZB")
    t_zc_m_i = sub_q8_m(mat_mul_dense(mat_mul_dense(Wtilde_q8, ZC3, True), Wtilde_q8, True), I3_b5)
    rhs_zc = add_q8_m(
        sub_q8_m(ZC3, I3_b5),
        scale_q8_m(
            mat_mul_dense(mat_mul_dense(ZC3, sub_q8_m(I3_b5, XB3), True), sub_q8_m(ZA3, I3_b5), True),
            Q8_HALF,
        ),
    )
    check(t_zc_m_i == rhs_zc, "c05_wtilde_input_left_ideal_ZC")

    for q_loc in range(3):
        bit_loc = 1 << (2 - q_loc)
        for p_loc in ((bit_loc, 0), (0, bit_loc), (bit_loc, bit_loc)):
            Pm3 = pauli_mat_q8_lsb(3, p_loc)
            conj3 = mat_mul_dense(mat_mul_dense(Wtilde_q8, Pm3, True), Wtilde_q8, True)
            check(operator_max_pauli_weight(conj3, 3, use_q8=True) <= 3, f"c05_wtilde_1q_deg_le_3_q{q_loc}_{p_loc}")

    # 16x16 intermediate-layer frame W_mid = C W C == F W
    W4 = make_gate_mat_rat(4, "TOFF", (1, 2, 0))
    CN4 = make_gate_mat_rat(4, "CNOT", (0, 3))
    TF4 = make_gate_mat_rat(4, "TOFF", (1, 2, 3))
    lhs_4 = mat_mul_dense(mat_mul_dense(W4, CN4, False), W4, False)
    rhs_4 = mat_mul_dense(TF4, CN4, False)
    check(lhs_4 == rhs_4, "c05_intertwining_16x16_exact")

    W_mid_4 = mat_mul_dense(mat_mul_dense(CN4, W4, False), CN4, False)
    FW_4 = mat_mul_dense(TF4, W4, False)
    check(W_mid_4 == FW_4, "c05_wmid_eq_FW_16x16")
    check(mat_mul_dense(W_mid_4, CN4, False) == mat_mul_dense(CN4, W4, False), "c05_wmid_C_eq_CW_16x16")
    check(mat_mul_dense(W4, TF4, False) == W_mid_4, "c05_WF_eq_wmid_16x16")
    I4_rat = [[Fraction(1) if r == c else Fraction(0) for c in range(16)] for r in range(16)]
    check(mat_mul_dense(W_mid_4, W_mid_4, False) == I4_rat, "c05_wmid_invol_16x16")

    W_mid_q8 = [[Q8(v) for v in row] for row in W_mid_4]
    max_wmid_1q_deg = 0
    for q_loc in range(4):
        bit_loc = 1 << (3 - q_loc)
        for p_loc in ((bit_loc, 0), (0, bit_loc), (bit_loc, bit_loc)):
            Pm4 = pauli_mat_q8_lsb(4, p_loc)
            conj4 = mat_mul_dense(mat_mul_dense(W_mid_q8, Pm4, True), W_mid_q8, True)
            w_c4 = operator_max_pauli_weight(conj4, 4, use_q8=True)
            check(w_c4 <= 4, f"c05_wmid_1q_deg_le_4_q{q_loc}_{p_loc}")
            if w_c4 > max_wmid_1q_deg:
                max_wmid_1q_deg = w_c4

    # Greedy matching lower bound on K_{3,3}, Petersen, Heawood
    def greedy_matching_size(edges_list):
        used_v = set()
        cnt = 0
        for u, v in edges_list:
            if u not in used_v and v not in used_v:
                used_v.add(u)
                used_v.add(v)
                cnt += 1
        return cnt

    for mg, eg, gname in (
        (*k33_graph(), "K33"),
        (*petersen_graph(), "P10"),
        (*heawood_graph(), "H14"),
    ):
        msz = greedy_matching_size(eg)
        check(5 * msz >= len(eg), f"c05_greedy_matching_bound_{gname}")

    # Single-edge magic 2^{-M_2} = 11/32
    st4 = [Q8_ONE] + [Q8_ZERO] * 15
    for q in range(3):
        st4 = sv_apply_1q(st4, 4, q, H_Q8)
    st4 = sv_apply_cnot(st4, 4, 0, 3)
    st4 = sv_apply_toffoli(st4, 4, 1, 2, 3)
    inv_m2_nl = sv_stabilizer_renyi2_inv(st4, 4)
    check(inv_m2_nl == Q8(Fraction(11, 32)), "c05_toffoli_edge_magic_11_32")

    # 8-qubit Toffoli-Tseitin exact beta = -1 and 8/8 computational-basis branches to |CCZ>
    st8_mid = [Q8_ONE] + [Q8_ZERO] * 255
    for q in (2, 3, 4, 5, 6, 7):
        st8_mid = sv_apply_1q(st8_mid, 8, q, H_Q8)
    st8_mid = sv_apply_cnot(st8_mid, 8, 2, 0)
    st8_mid = sv_apply_toffoli(st8_mid, 8, 3, 4, 0)
    st8_mid = sv_apply_cnot(st8_mid, 8, 5, 0)
    st8_mid = sv_apply_toffoli(st8_mid, 8, 6, 7, 0)
    st8_mid = sv_apply_1q(st8_mid, 8, 0, X_Q8)
    st8_mid = sv_apply_cnot(st8_mid, 8, 2, 1)
    st8_mid = sv_apply_toffoli(st8_mid, 8, 3, 4, 1)
    st8_mid = sv_apply_cnot(st8_mid, 8, 5, 1)
    st8_mid = sv_apply_toffoli(st8_mid, 8, 6, 7, 1)

    st8 = sv_apply_cnot(st8_mid, 8, 1, 0)
    check(sv_expect_z0(st8, 8) == Q8_MONE, "c05_nl_tseitin_8q_exact_beta_neg1")

    ref_5q = [Q8_ONE] + [Q8_ZERO] * 31
    for q in (0, 2, 3, 4):
        ref_5q = sv_apply_1q(ref_5q, 5, q, H_Q8)
    ref_5q = sv_apply_ccz(ref_5q, 5, 0, 3, 4)
    p_sum_meas = Q8_ZERO
    for r_bits in range(8):
        xA1 = (r_bits >> 2) & 1
        xB1 = (r_bits >> 1) & 1
        xC1 = r_bits & 1
        q_e1 = xA1 ^ (xB1 & xC1)
        br5 = [st8_mid[(idx5 << 3) | r_bits] for idx5 in range(32)]
        pr = Q8_ZERO
        for amp in br5:
            pr = pr + amp.conj() * amp
        check(pr == Q8(Fraction(1, 8)), f"c05_meas_prob_1_8_r{r_bits}")
        p_sum_meas = p_sum_meas + pr
        st5 = [amp * (Q8_SQRT2 * 2) for amp in br5]
        if 1 ^ q_e1:
            st5 = sv_apply_1q(st5, 5, 0, X_Q8)
        if 0 ^ q_e1:
            st5 = sv_apply_1q(st5, 5, 1, X_Q8)
        st5 = sv_apply_cnot(st5, 5, 0, 1)
        st5 = sv_apply_cnot(st5, 5, 2, 0)
        st5 = sv_apply_1q(st5, 5, 0, H_Q8)
        check(st5 == ref_5q, f"c05_step4_local_clifford_to_ccz_r{r_bits}")
    check(p_sum_meas == Q8_ONE, "c05_meas_probs_sum_1")

    # Full 64-entry Pauli conjugation table of W_edge (MSB: bit 2 = e_A, bit 1 = e_B, bit 0 = e_C)
    W3 = make_gate_mat_rat(3, "TOFF", (1, 2, 0))
    W3_q8 = [[Q8(v) for v in row] for row in W3]
    w3_conj_table = {}
    for xm in range(8):
        for zm in range(8):
            Pm = pauli_mat_q8_lsb(3, (xm, zm))
            C = mat_mul_dense(mat_mul_dense(W3_q8, Pm, True), W3_q8, True)
            d_exp = expand_pauli_dict_q8(C, 3)
            for pk, cv in d_exp.items():
                check(pauli_weight(pk[0], pk[1]) <= 3, "c05_w3_deg_le_3")
                check(cv.b == 0 and cv.d == 0, "c05_w3_no_sqrt2")
                check((2 * cv.a).denominator == 1 and (2 * cv.c).denominator == 1, "c05_w3_dyadic_half")
            w3_conj_table[(xm, zm)] = d_exp

    check(w3_conj_table[(0, 4)] == {
        (0, 4): Q8_HALF, (0, 6): Q8_HALF, (0, 5): Q8_HALF, (0, 7): -Q8_HALF,
    }, "c05_w3_conj_zA_exact")
    check(w3_conj_table[(2, 0)] == {
        (2, 0): Q8_HALF, (2, 1): Q8_HALF, (6, 0): Q8_HALF, (6, 1): -Q8_HALF,
    }, "c05_w3_conj_xB_exact")

    # Selected 43-operator condensed Petersen structural control (mode="condensed",
    # s_min=3, max_wt=4; modified cutoff outside Theorem 5's elementary-layer cutoff
    # floor(10/4) = 2, where the theorem's sufficient degree range is empty on P_10)
    m_p, e_p = petersen_graph()
    mod_p = TseitinHeisenbergModel(m_p, e_p, mode="condensed")
    z_tab = mod_p.build_local_character_table(s_min=3, max_wt=4)

    e0, e1, e2 = mod_p.inc[0]
    yv0 = mod_p.z_wire_idx["y_v0"]
    wm = mod_p.z_wire_idx[f"w_{m_p}"]
    w0 = mod_p.z_wire_idx["w_0"]
    w1 = mod_p.z_wire_idx["w_1"]

    cz_p3s = ((0, 4), (0, 6), (0, 5), (0, 7))
    nl_basis = []
    nl_labels = []

    def add_nl(ozm, eops, lbl):
        key = (ozm, tuple(sorted(eops.items())))
        if key not in nl_basis:
            nl_basis.append(key)
            nl_labels.append(lbl)

    add_nl(0, {}, "I")
    add_nl(1 << w0, {}, "w_0")
    add_nl(1 << w1, {}, "w_1")
    add_nl(1 << wm, {}, "w_m_FALSE_OUT")
    add_nl(1 << yv0, {}, "y_v0")
    for p3, plbl in [
        ((0, 4), "e0_ZA"), ((0, 6), "e0_ZAZB"), ((0, 5), "e0_ZAZC"), ((0, 7), "e0_ZAZBZC"),
        ((0, 2), "e0_ZB"), ((0, 1), "e0_ZC"), ((0, 3), "e0_ZBZC"),
        ((4, 0), "e0_XA"), ((2, 0), "e0_XB"), ((1, 0), "e0_XC"),
        ((2, 1), "e0_XBZC"), ((6, 0), "e0_XAXB"), ((6, 1), "e0_XAXBZC"),
    ]:
        add_nl(0, {e0: p3}, plbl)
    for idx_p, p3 in enumerate(cz_p3s):
        add_nl(1 << yv0, {e0: p3}, f"yv0_e0_{idx_p}")
    for i1, p1 in enumerate(cz_p3s):
        for i2, p2 in enumerate(cz_p3s):
            add_nl(0, {e1: p1, e2: p2}, f"e1_{i1}_e2_{i2}")
    for v in range(1, 5):
        add_nl(1 << mod_p.z_wire_idx[f"y_v{v}"], {}, f"y_v{v}")
    add_nl(1 << mod_p.z_wire_idx["w_9"], {}, "w_9")

    def expand_basis_via_W(ozm, eops_tup):
        if ozm != 0:
            for _, (x3, z3) in eops_tup:
                check(x3 == 0, "c05_basis_ozm_commutes_with_eops")
        terms = [(ozm, 0, (), Q8_ONE)]
        for ei, p3 in eops_tup:
            d_exp = w3_conj_table[p3]
            new_terms = []
            for cz, cx, bc_t, cc in terms:
                for (x3, z3), cv in d_exp.items():
                    xA = (x3 >> 2) & 1
                    zA = (z3 >> 2) & 1
                    pBC = (x3 & 3, z3 & 3)
                    ncz = cz ^ ((1 << ei) if zA else 0)
                    ncx = cx ^ ((1 << ei) if xA else 0)
                    sgn_y = Q8_MONE if (xA == 1 and zA == 1) else Q8_ONE
                    nbc = bc_t + ((ei, pBC),) if pBC != (0, 0) else bc_t
                    new_terms.append((ncz, ncx, nbc, cc * cv * sgn_y))
            terms = new_terms
        return terms

    z_anti_x_p = [mod_p.z_wire_phi[i][0] for i in range(len(mod_p.z_wire_names))]

    def anti_p(zm, xm):
        p = 0
        tmp = zm
        while tmp:
            lsb = tmp & -tmp
            idx = lsb.bit_length() - 1
            p ^= (z_anti_x_p[idx] & xm).bit_count() & 1
            tmp ^= lsb
        return p

    def clif_mul_exp(z1, x1, z2, x2):
        z3 = z1 ^ z2
        x3 = x1 ^ x2
        if z3 not in z_tab:
            return Q8_ZERO
        check(anti_p(z3, x3) == 0, "c05_clif_z3_commutes_x3")
        p1 = anti_p(z1, x1)
        p2 = anti_p(z2, x2)
        ph = (p1 + p2 + 2 * anti_p(z2, x1)) & 3
        sgn = -1 if z_tab[z3] else 1
        return Q8_POW_I[ph] * sgn

    def bc_inner(bc1, bc2):
        d1 = dict(bc1)
        d2 = dict(bc2)
        all_e = set(d1.keys()) | set(d2.keys())
        ph_tot = 0
        for ei in all_e:
            p1 = d1.get(ei, (0, 0))
            p2 = d2.get(ei, (0, 0))
            ph, (_, z3) = pauli_mul(p1, p2)
            if z3 != 0:
                return Q8_ZERO
            ph_tot = (ph_tot + ph) & 3
        return Q8_POW_I[ph_tot]

    expanded = [expand_basis_via_W(ozm, eops) for ozm, eops in nl_basis]
    B_nl = len(nl_basis)
    M_nl_re = [[Fraction(0)] * B_nl for _ in range(B_nl)]
    M_nl_im = [[Fraction(0)] * B_nl for _ in range(B_nl)]
    has_fractional_entry = False

    for i in range(B_nl):
        ei_terms = expanded[i]
        for j in range(B_nl):
            ej_terms = expanded[j]
            acc = Q8_ZERO
            for z1, x1, bc1, c1 in ei_terms:
                c1c = c1.conj()
                for z2, x2, bc2, c2 in ej_terms:
                    bc_v = bc_inner(bc1, bc2)
                    if bc_v.is_zero():
                        continue
                    cl_v = clif_mul_exp(z1, x1, z2, x2)
                    if cl_v.is_zero():
                        continue
                    acc = acc + c1c * c2 * bc_v * cl_v
            check(acc.b == 0 and acc.d == 0, f"c05_nl_entry_gaussian_rat_{i}_{j}")
            M_nl_re[i][j] = acc.a
            M_nl_im[i][j] = acc.c
            if acc.a.denominator > 1 or acc.c.denominator > 1:
                has_fractional_entry = True

    check(has_fractional_entry, "c05_nl_has_genuine_dyadic_fractional_entries")
    R_nl = hermitian_to_real_block(M_nl_re, M_nl_im)
    ok_nl, rk_nl, _ = certify_psd_ldlt(R_nl, strict=False, label="c05_nl_tseitin_ldlt")
    check(ok_nl, "c05_nl_tseitin_exact_psd")

    lbl_idx = {lbl: idx for idx, lbl in enumerate(nl_labels)}
    check(M_nl_re[lbl_idx["I"]][lbl_idx["I"]] == Fraction(1), "c05_nl_norm_1")
    check(M_nl_re[lbl_idx["I"]][lbl_idx["w_m_FALSE_OUT"]] == Fraction(1), "c05_nl_false_out_pos1")
    check(M_nl_re[lbl_idx["I"]][lbl_idx["w_0"]] == Fraction(1), "c05_nl_w0_pos1")

    v_xrel = [Fraction(0)] * B_nl
    v_xrel[lbl_idx["I"]] = Fraction(-1)
    v_xrel[lbl_idx["e0_XB"]] = Fraction(1, 2)
    v_xrel[lbl_idx["e0_XBZC"]] = Fraction(1, 2)
    v_xrel[lbl_idx["e0_XAXB"]] = Fraction(1, 2)
    v_xrel[lbl_idx["e0_XAXBZC"]] = Fraction(-1, 2)
    for row in range(B_nl):
        s_re = sum(M_nl_re[row][col] * v_xrel[col] for col in range(B_nl))
        s_im = sum(M_nl_im[row][col] * v_xrel[col] for col in range(B_nl))
        check(s_re == 0 and s_im == 0, f"c05_nl_toffoli_x_rel_ker_{row}")

    cz_signs = (Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(-1, 2))
    v_zrel = [Fraction(0)] * B_nl
    for i0 in range(4):
        v_zrel[lbl_idx[f"yv0_e0_{i0}"]] = cz_signs[i0]
    for i1 in range(4):
        for i2 in range(4):
            v_zrel[lbl_idx[f"e1_{i1}_e2_{i2}"]] = cz_signs[i1] * cz_signs[i2]
    for row in range(B_nl):
        s_re = sum(M_nl_re[row][col] * v_zrel[col] for col in range(B_nl))
        s_im = sum(M_nl_im[row][col] * v_zrel[col] for col in range(B_nl))
        check(s_re == 0 and s_im == 0, f"c05_nl_toffoli_z_vertex0_ker_{row}")

    max_phys = max(sum(pauli_weight(x, z) for _, (x, z) in ops) for _, ops in nl_basis)
    max_logical = max(sum(1 for _, (x, z) in ops if x or z) for _, ops in nl_basis)
    check(max_phys == 6 and max_logical == 2, "c05_max_phys_logical_computed")

    return {
        "single_edge_inv_m2": str(inv_m2_nl.a),
        "wmid_max_1q_deg_expansion": max_wmid_1q_deg,
        "meas_8_of_8_to_ccz": True,
        "nl_control_scope": "condensed_p10_smin3_selected_control",
        "nl_selected_basis_size": B_nl,
        "nl_max_phys_edge_support": max_phys,
        "nl_max_logical_edge_blocks": max_logical,
        "nl_ldlt_dim": 2 * B_nl,
        "nl_ldlt_rank": rk_nl,
    }


# ============================================================================
# Check 06: Theorem 6 — Zero-Premise All-n Omega(n) Lower Bound Against
# Standard 5-Local Domain-Wall Feynman-Kitaev ncSoS (Two-Branch Gram-Sum)
# ============================================================================

def domain_wall_int(t, L):
    if t == 0:
        return 0
    return ((1 << t) - 1) << (L - t)


def apply_sparse_rat_gate(state_dict, n_tot, kind, qubits):
    out = {}
    if kind == "H2":
        b0 = 1 << (n_tot - 1 - qubits[0])
        b1 = 1 << (n_tot - 1 - qubits[1])
        half = Fraction(1, 2)
        for x, v in state_dict.items():
            if v == 0:
                continue
            r0 = 1 if (x & b0) else 0
            r1 = 1 if (x & b1) else 0
            base = x & ~(b0 | b1)
            for y0 in (0, 1):
                for y1 in (0, 1):
                    y = base | (b0 if y0 else 0) | (b1 if y1 else 0)
                    val = v * half if (((r0 & y0) ^ (r1 & y1)) == 0) else -(v * half)
                    nv = out.get(y, Fraction(0)) + val
                    if nv == 0:
                        out.pop(y, None)
                    else:
                        out[y] = nv
        return out
    if kind == "H_Q8":
        b0 = 1 << (n_tot - 1 - qubits[0])
        for x, v in state_dict.items():
            if v.is_zero():
                continue
            r0 = 1 if (x & b0) else 0
            base = x & ~b0
            for y0 in (0, 1):
                y = base | (b0 if y0 else 0)
                val = v * Q8_ISQRT2 if ((r0 & y0) == 0) else -(v * Q8_ISQRT2)
                nv = out.get(y, Q8_ZERO) + val
                if nv.is_zero():
                    out.pop(y, None)
                else:
                    out[y] = nv
        return out
    if kind == "CNOT":
        bc = 1 << (n_tot - 1 - qubits[0])
        bt = 1 << (n_tot - 1 - qubits[1])
        for x, v in state_dict.items():
            y = (x ^ bt) if (x & bc) else x
            out[y] = v
        return out
    if kind == "Z":
        b0 = 1 << (n_tot - 1 - qubits[0])
        for x, v in state_dict.items():
            out[x] = -v if (x & b0) else v
        return out
    if kind == "T_Q8":
        b0 = 1 << (n_tot - 1 - qubits[0])
        for x, v in state_dict.items():
            out[x] = (v * Q8_Z) if (x & b0) else v
        return out
    if kind == "TDG_Q8":
        b0 = 1 << (n_tot - 1 - qubits[0])
        for x, v in state_dict.items():
            out[x] = (v * Q8_ZINV) if (x & b0) else v
        return out
    raise RuntimeError(f"Unknown sparse gate: {kind}")


class DomainWallFKGramSum:
    """Exact Two-Branch Gram-Sum pseudo-expectation for standard 5-local Domain-Wall FK:
      E~[A^dag B] = <Psi_F|A^dag (I x Pi_{<= L_mid}) B|Psi_F>
                  + <Psi_B|A^dag (I x Pi_{>  L_mid}) B|Psi_B>.
    """
    def __init__(self, n_work, gates, L_mid, use_q8=False):
        self.n_work = n_work
        self.gates = gates
        self.L = len(gates)
        self.L_mid = L_mid
        self.use_q8 = use_q8
        self.inv_Lp1 = Fraction(1, self.L + 1)

        one = Q8_ONE if use_q8 else Fraction(1)
        self.phi = [{0: one}]
        for kind, qs in gates:
            self.phi.append(apply_sparse_rat_gate(self.phi[-1], n_work, kind, qs))

        b0 = 1 << (n_work - 1)
        for x in self.phi[self.L]:
            check((x & b0) != 0, "c06_dw_fk_true_beta_neg1_all_support_q0_1")

        self.chi = [None] * (self.L + 1)
        self.chi[self.L] = {0: one}
        for t in range(self.L - 1, -1, -1):
            kind, qs = gates[t]
            inv_kind = "TDG_Q8" if kind == "T_Q8" else ("T_Q8" if kind == "TDG_Q8" else kind)
            self.chi[t] = apply_sparse_rat_gate(self.chi[t + 1], n_work, inv_kind, qs)

        for x in self.chi[0]:
            check((x & b0) != 0, "c06_dw_fk_backward_fails_hin")

    def apply_op_to_branch(self, branch_states, op, keep_le):
        xw, zw, xc, zc = op
        L = self.L
        L_mid = self.L_mid
        use_q8 = self.use_q8
        zero = Q8_ZERO if use_q8 else Fraction(0)
        vec = {}
        for t in range(L + 1):
            c_in = domain_wall_int(t, L)
            ph_c, c_out = apply_pauli_to_basis((xc, zc), c_in)
            hw = c_out.bit_count()
            if keep_le:
                if hw > L_mid:
                    continue
            else:
                if hw <= L_mid:
                    continue
            for w_in, amp in branch_states[t].items():
                ph_w, w_out = apply_pauli_to_basis((xw, zw), w_in)
                ph = (ph_c + ph_w) & 3
                if use_q8:
                    val = amp * Q8_POW_I[ph]
                    key = (w_out, c_out)
                    nv = vec.get(key, zero) + val
                    if nv.is_zero():
                        vec.pop(key, None)
                    else:
                        vec[key] = nv
                else:
                    if ph == 0:
                        vr, vi = amp, zero
                    elif ph == 1:
                        vr, vi = zero, amp
                    elif ph == 2:
                        vr, vi = -amp, zero
                    else:
                        vr, vi = zero, -amp
                    key = (w_out, c_out)
                    if key in vec:
                        pr, pi = vec[key]
                        nr, ni = pr + vr, pi + vi
                        if nr == 0 and ni == 0:
                            vec.pop(key)
                        else:
                            vec[key] = (nr, ni)
                    else:
                        vec[key] = (vr, vi)
        return vec

    def inner_vecs(self, v1, v2):
        if len(v1) > len(v2):
            if self.use_q8:
                acc = Q8_ZERO
                for k, a2 in v2.items():
                    if k in v1:
                        acc = acc + v1[k].conj() * a2
                return acc * self.inv_Lp1
            acc_r = Fraction(0)
            acc_i = Fraction(0)
            for k, (r2, i2) in v2.items():
                if k in v1:
                    r1, i1 = v1[k]
                    acc_r = acc_r + r1 * r2 + i1 * i2
                    acc_i = acc_i + r1 * i2 - i1 * r2
            return (acc_r * self.inv_Lp1, acc_i * self.inv_Lp1)
        if self.use_q8:
            acc = Q8_ZERO
            for k, a1 in v1.items():
                if k in v2:
                    acc = acc + a1.conj() * v2[k]
            return acc * self.inv_Lp1
        acc_r = Fraction(0)
        acc_i = Fraction(0)
        for k, (r1, i1) in v1.items():
            if k in v2:
                r2, i2 = v2[k]
                acc_r = acc_r + r1 * r2 + i1 * i2
                acc_i = acc_i + r1 * i2 - i1 * r2
        return (acc_r * self.inv_Lp1, acc_i * self.inv_Lp1)

    def eval_pair(self, opA, opB):
        vFA = self.apply_op_to_branch(self.phi, opA, True)
        vFB = self.apply_op_to_branch(self.phi, opB, True)
        vBA = self.apply_op_to_branch(self.chi, opA, False)
        vBB = self.apply_op_to_branch(self.chi, opB, False)
        ipF = self.inner_vecs(vFA, vFB)
        ipB = self.inner_vecs(vBA, vBB)
        if self.use_q8:
            return ipF + ipB
        return (ipF[0] + ipB[0], ipF[1] + ipB[1])

    def eval_pauli_via_split(self, opP, degree):
        xw, zw, xc, zc = opP
        w_bits = [q for q in range(self.n_work) if ((xw | zw) >> q) & 1]
        c_bits = [q for q in range(self.L) if ((xc | zc) >> q) & 1]
        tot_w = len(w_bits) + len(c_bits)
        check(tot_w <= 2 * degree, "c06_dw_fk_pauli_wt_le_2d")

        def make_disjoint_split(all_items, take_first_cnt):
            axw = azw = axc = azc = 0
            bxw = bzw = bxc = bzc = 0
            for idx, (kind, bit) in enumerate(all_items):
                m = 1 << bit
                if idx < take_first_cnt:
                    if kind == 0:
                        axw |= (xw & m)
                        azw |= (zw & m)
                    else:
                        axc |= (xc & m)
                        azc |= (zc & m)
                else:
                    if kind == 0:
                        bxw |= (xw & m)
                        bzw |= (zw & m)
                    else:
                        bxc |= (xc & m)
                        bzc |= (zc & m)
            return (axw, azw, axc, azc), (bxw, bzw, bxc, bzc)

        def mul_op_by_phase(val, ph_delta):
            ph = ph_delta & 3
            if self.use_q8:
                return val * Q8_POW_I[ph]
            return mul_pair_by_i_pow(val, ph)

        items = [(0, b) for b in w_bits] + [(1, b) for b in c_bits]
        split_k = min(degree, tot_w)
        A1, B1 = make_disjoint_split(items, split_k)
        v1 = self.eval_pair(A1, B1)

        if tot_w <= 2 * degree - 2:
            mid_bit = max(0, min(self.L - 1, self.L - 1 - self.L_mid))
            c_extra = -1
            for delta in range(self.L):
                for cand in (mid_bit + delta, mid_bit - delta):
                    if 0 <= cand < self.L and cand not in c_bits:
                        c_extra = cand
                        break
                if c_extra != -1:
                    break
            check(c_extra != -1, "c06_dw_fk_overlap_clock_bit_found")
            half_k = min(degree - 1, tot_w)
            A0, B0 = make_disjoint_split(items, half_k)
            cm = 1 << c_extra
            A2 = (A0[0], A0[1], A0[2] | cm, A0[3])
            B2 = (B0[0], B0[1], B0[2] | cm, B0[3])
            check(
                pauli_weight(A2[0], A2[1]) + pauli_weight(A2[2], A2[3]) <= degree
                and pauli_weight(B2[0], B2[1]) + pauli_weight(B2[2], B2[3]) <= degree,
                "c06_dw_fk_overlap_wt_le_d",
            )
            check((A2, B2) != (A1, B1) and (A2, B2) != (B1, A1), "c06_dw_fk_overlap_distinct_pair")
            v2 = self.eval_pair(A2, B2)
            check(v1 == v2, f"c06_dw_fk_overlap_clock_flip_independence_{opP}")
        elif tot_w == 2 * degree - 1:
            a_c_bits = [b for b in range(self.L) if ((A1[2] | A1[3]) >> b) & 1]
            if a_c_bits:
                qb = a_c_bits[0]
                qm = 1 << qb
                cur_x = 1 if (A1[2] & qm) else 0
                qx_m, qz_m = (0, qm) if cur_x == 1 else (qm, 0)
                ph_a, (a2xc, a2zc) = pauli_mul((qx_m, qz_m), (A1[2], A1[3]))
                ph_b, (b2xc, b2zc) = pauli_mul((qx_m, qz_m), (B1[2], B1[3]))
                A2 = (A1[0], A1[1], a2xc, a2zc)
                B2 = (B1[0], B1[1], b2xc, b2zc)
            else:
                a_w_bits = [b for b in range(self.n_work) if ((A1[0] | A1[1]) >> b) & 1]
                qb = a_w_bits[0]
                qm = 1 << qb
                cur_x = 1 if (A1[0] & qm) else 0
                qx_m, qz_m = (0, qm) if cur_x == 1 else (qm, 0)
                ph_a, (a2xw, a2zw) = pauli_mul((qx_m, qz_m), (A1[0], A1[1]))
                ph_b, (b2xw, b2zw) = pauli_mul((qx_m, qz_m), (B1[0], B1[1]))
                A2 = (a2xw, a2zw, A1[2], A1[3])
                B2 = (b2xw, b2zw, B1[2], B1[3])
            check(
                pauli_weight(A2[0], A2[1]) + pauli_weight(A2[2], A2[3]) <= degree
                and pauli_weight(B2[0], B2[1]) + pauli_weight(B2[2], B2[3]) <= degree,
                "c06_dw_fk_overlap_noncomm_wt_le_d",
            )
            check((A2, B2) != (A1, B1) and (A2, B2) != (B1, A1), "c06_dw_fk_noncomm_distinct_pair")
            v2 = mul_op_by_phase(self.eval_pair(A2, B2), ph_b - ph_a)
            check(v1 == v2, f"c06_dw_fk_overlap_noncomm_independence_{opP}")
        else:
            if degree >= 2:
                items_alt = items[::2] + items[1::2]
                A2, B2 = make_disjoint_split(items_alt, degree)
                check((A2, B2) != (A1, B1) and (A2, B2) != (B1, A1), "c06_dw_fk_interleaved_distinct_pair")
                v2 = self.eval_pair(A2, B2)
                check(v1 == v2, f"c06_dw_fk_interleaved_split_independence_{opP}")
            else:
                A2, B2 = B1, A1
                check((A2, B2) != (A1, B1), "c06_dw_fk_d1_wt2_reversed_distinct")
                v2 = self.eval_pair(A2, B2)
                check(v1 == v2, f"c06_dw_fk_d1_wt2_reversed_commutation_{opP}")
        return v1


def verify_dw_fk_seam_invariant(model, degree, n_data, has_ancilla=False):
    t_lo = model.L_mid + 1 - degree
    t_hi = model.L_mid + degree
    n_w = model.n_work
    anc_mask = 1 if has_ancilla else 0
    data_all_mask = ((1 << n_data) - 1) << (1 if has_ancilla else 0)

    expected_supp = (
        frozenset((0, anc_mask, data_all_mask, data_all_mask | anc_mask))
        if has_ancilla
        else frozenset((0, data_all_mask))
    )
    for t_win in range(t_lo, t_hi + 1):
        p_t = model.phi[t_win]
        c_t = model.chi[t_win]
        check(frozenset(p_t.keys()) == expected_supp, f"c06_seam_phi_exact_supp_t{t_win}")
        check(frozenset(c_t.keys()) == expected_supp, f"c06_seam_chi_exact_supp_t{t_win}")
        a0 = p_t[0]
        a1 = p_t[data_all_mask]
        if has_ancilla:
            check(p_t[anc_mask] == a0, f"c06_seam_phi_anc_0_t{t_win}")
            check(p_t[data_all_mask | anc_mask] == a1, f"c06_seam_phi_anc_1_t{t_win}")
            check(c_t[0] == a0 and c_t[anc_mask] == a0, f"c06_seam_chi_eq_0_t{t_win}")
            check(c_t[data_all_mask] == -a1 and c_t[data_all_mask | anc_mask] == -a1, f"c06_seam_chi_neg_1_t{t_win}")
            if model.use_q8:
                check(a0.conj() * a0 == Q8(Fraction(1, 4)), f"c06_seam_norm0_q8_t{t_win}")
                check(a1.conj() * a1 == Q8(Fraction(1, 4)), f"c06_seam_norm1_q8_t{t_win}")
            else:
                check(a0 * a0 == Fraction(1, 4) and a1 * a1 == Fraction(1, 4), f"c06_seam_norm_rat_t{t_win}")
        else:
            check(c_t[0] == a0, f"c06_seam_chi_eq_0_noanc_t{t_win}")
            check(c_t[data_all_mask] == -a1, f"c06_seam_chi_neg_1_noanc_t{t_win}")
            if model.use_q8:
                check(a0.conj() * a0 == Q8_HALF and a1.conj() * a1 == Q8_HALF, f"c06_seam_norm_q8_t{t_win}")
            else:
                check(a0 * a0 == Fraction(1, 2) and a1 * a1 == Fraction(1, 2), f"c06_seam_norm_rat_t{t_win}")

    def sparse_mat_elem(st_left, st_right, xw, zw):
        if model.use_q8:
            acc = Q8_ZERO
            for s, amp in st_right.items():
                ph, s2 = apply_pauli_to_basis((xw, zw), s)
                if s2 in st_left:
                    acc = acc + st_left[s2].conj() * amp * Q8_POW_I[ph]
            return acc
        acc_r = Fraction(0)
        acc_i = Fraction(0)
        for s, amp in st_right.items():
            ph, s2 = apply_pauli_to_basis((xw, zw), s)
            if s2 in st_left:
                p = st_left[s2] * amp
                if ph == 0:
                    acc_r = acc_r + p
                elif ph == 1:
                    acc_i = acc_i + p
                elif ph == 2:
                    acc_r = acc_r - p
                else:
                    acc_i = acc_i - p
        return (acc_r, acc_i)

    seam_coeffs_tested = 0
    seam_coeffs_nonzero = 0
    x_candidates = (0, anc_mask) if has_ancilla else (0,)
    for t1 in range(t_lo, t_hi + 1):
        for t2 in range(t_lo, t_hi + 1):
            dt = t2 - t1 if t2 >= t1 else t1 - t2
            budget = 2 * degree - dt
            for xw in x_candidates:
                for zw in range(1 << n_w):
                    if pauli_weight(xw, zw) > budget:
                        continue
                    vF = sparse_mat_elem(model.phi[t1], model.phi[t2], xw, zw)
                    vB = sparse_mat_elem(model.chi[t1], model.chi[t2], xw, zw)
                    check(vF == vB, f"c06_seam_eq_t{t1}_t{t2}_p{xw}_{zw}")
                    seam_coeffs_tested += 1
                    is_nz = (not vF.is_zero()) if model.use_q8 else (vF[0] != 0 or vF[1] != 0)
                    if is_nz:
                        seam_coeffs_nonzero += 1

    vF_x = sparse_mat_elem(model.phi[model.L_mid], model.phi[model.L_mid], data_all_mask, 0)
    vB_x = sparse_mat_elem(model.chi[model.L_mid], model.chi[model.L_mid], data_all_mask, 0)
    msb_bit = 1 << (n_w - 1)
    vF_y = sparse_mat_elem(model.phi[model.L_mid], model.phi[model.L_mid], data_all_mask, msb_bit)
    vB_y = sparse_mat_elem(model.chi[model.L_mid], model.chi[model.L_mid], data_all_mask, msb_bit)
    if model.use_q8:
        check(vF_x == -vB_x and vF_y == -vB_y, "c06_seam_tight_neg_q8")
        check((not vF_x.is_zero()) or (not vF_y.is_zero()), "c06_seam_tight_nonzero_q8")
    else:
        check(vF_x == (-vB_x[0], -vB_x[1]) and (vF_x[0] != 0 or vF_x[1] != 0), "c06_seam_tight_nonzero_rat")
    return seam_coeffs_tested, seam_coeffs_nonzero


def expand_2q_unitary_paulis(kind, n_work, qubits):
    if kind == "Z":
        b = 1 << (n_work - 1 - qubits[0])
        return [(0, b, Fraction(1))]
    if kind == "T_Q8":
        b = 1 << (n_work - 1 - qubits[0])
        return [
            (0, 0, (Q8_ONE + Q8_Z) * Q8_HALF),
            (0, b, (Q8_ONE - Q8_Z) * Q8_HALF),
        ]
    if kind == "H_Q8":
        b = 1 << (n_work - 1 - qubits[0])
        return [(b, 0, Q8_ISQRT2), (0, b, Q8_ISQRT2)]
    if kind == "CNOT":
        bc = 1 << (n_work - 1 - qubits[0])
        bt = 1 << (n_work - 1 - qubits[1])
        return [
            (0, 0, Fraction(1, 2)),
            (0, bc, Fraction(1, 2)),
            (bt, 0, Fraction(1, 2)),
            (bt, bc, Fraction(-1, 2)),
        ]
    if kind == "H2":
        ba = 1 << (n_work - 1 - qubits[0])
        bb = 1 << (n_work - 1 - qubits[1])
        return [
            (ba | bb, 0, Fraction(1, 2)),
            (ba, bb, Fraction(1, 2)),
            (bb, ba, Fraction(1, 2)),
            (0, ba | bb, Fraction(1, 2)),
        ]
    raise RuntimeError(f"Unsupported gate expansion: {kind}")


def expand_clock_proj_or_shift(L, bit_specs):
    terms = [(0, 0, Q8_ONE)]
    for c_idx, op_str in bit_specs:
        bit = 1 << (L - c_idx)
        if op_str == "P0":
            loc = [(0, 0, Q8_HALF), (0, bit, Q8_HALF)]
        elif op_str == "P1":
            loc = [(0, 0, Q8_HALF), (0, bit, -Q8_HALF)]
        elif op_str == "S10":
            loc = [(bit, 0, Q8_HALF), (bit, bit, Q8(0, 0, Fraction(-1, 2), 0))]
        elif op_str == "S01":
            loc = [(bit, 0, Q8_HALF), (bit, bit, Q8(0, 0, Fraction(1, 2), 0))]
        else:
            raise RuntimeError(f"Unknown clock op: {op_str}")
        new_terms = []
        for cx, cz, cc in terms:
            for lx, lz, lc in loc:
                new_terms.append((cx | lx, cz | lz, cc * lc))
        terms = new_terms
    return terms


def verify_dw_fk_hamiltonian_zero(model, degree):
    L = model.L
    n_w = model.n_work
    use_q8 = model.use_q8

    def eval_op_terms(op_list):
        acc = Q8_ZERO
        for xw, zw, xc, zc, coeff in op_list:
            v = model.eval_pauli_via_split((xw, zw, xc, zc), degree)
            if use_q8:
                acc = acc + coeff * v
            else:
                vq = Q8(v[0], 0, v[1], 0)
                acc = acc + coeff * vq
        return acc

    v_I = model.eval_pauli_via_split((0, 0, 0, 0), degree)
    if use_q8:
        check(v_I == Q8_ONE, f"c06_d{degree}_norm_1")
    else:
        check(v_I == (Fraction(1), Fraction(0)), f"c06_d{degree}_norm_1")

    e_in = Q8_ZERO
    c1_p0 = expand_clock_proj_or_shift(L, [(1, "P0")])
    for i in range(n_w):
        bi = 1 << (n_w - 1 - i)
        terms = []
        for xc, zc, cc in c1_p0:
            terms.append((0, 0, xc, zc, cc * Q8_HALF))
            terms.append((0, bi, xc, zc, -cc * Q8_HALF))
        e_in = e_in + eval_op_terms(terms)
    check(e_in.is_zero(), f"c06_d{degree}_H_in_zero")

    b0 = 1 << (n_w - 1)
    cL_p1 = expand_clock_proj_or_shift(L, [(L, "P1")])
    out_terms = []
    for xc, zc, cc in cL_p1:
        out_terms.append((0, 0, xc, zc, cc * Q8_HALF))
        out_terms.append((0, b0, xc, zc, -cc * Q8_HALF))
    e_out = eval_op_terms(out_terms)
    check(e_out.is_zero(), f"c06_d{degree}_H_out_zero")

    e_clk = Q8_ZERO
    for j in range(1, L):
        clk_t = expand_clock_proj_or_shift(L, [(j, "P0"), (j + 1, "P1")])
        e_clk = e_clk + eval_op_terms([(0, 0, xc, zc, cc) for xc, zc, cc in clk_t])
    check(e_clk.is_zero(), f"c06_d{degree}_H_clock_zero")

    prop_checked = 0
    prop_omitted = 0
    for t in range(1, L + 1):
        kind, qs = model.gates[t - 1]
        u_paulis = expand_2q_unitary_paulis(kind, n_w, qs)
        max_u_wt = max(pauli_weight(xw, zw) for xw, zw, _ in u_paulis)
        clk_wt = 2 if (t == 1 or t == L) else 3
        if max_u_wt + clk_wt > 2 * degree:
            prop_omitted += 1
            continue
        if t == 1:
            sp_tt = [(1, "P1"), (2, "P0")]
            sp_pp = [(1, "P0"), (2, "P0")]
            sp_tp = [(1, "S10"), (2, "P0")]
            sp_pt = [(1, "S01"), (2, "P0")]
        elif t == L:
            sp_tt = [(L - 1, "P1"), (L, "P1")]
            sp_pp = [(L - 1, "P1"), (L, "P0")]
            sp_tp = [(L - 1, "P1"), (L, "S10")]
            sp_pt = [(L - 1, "P1"), (L, "S01")]
        else:
            sp_tt = [(t - 1, "P1"), (t, "P1"), (t + 1, "P0")]
            sp_pp = [(t - 1, "P1"), (t, "P0"), (t + 1, "P0")]
            sp_tp = [(t - 1, "P1"), (t, "S10"), (t + 1, "P0")]
            sp_pt = [(t - 1, "P1"), (t, "S01"), (t + 1, "P0")]

        op_list = []
        for xc, zc, cc in expand_clock_proj_or_shift(L, sp_tt):
            op_list.append((0, 0, xc, zc, cc * Q8_HALF))
        for xc, zc, cc in expand_clock_proj_or_shift(L, sp_pp):
            op_list.append((0, 0, xc, zc, cc * Q8_HALF))
        tp_terms = expand_clock_proj_or_shift(L, sp_tp)
        pt_terms = expand_clock_proj_or_shift(L, sp_pt)
        for xw, zw, uc in u_paulis:
            uq = uc if type(uc) is Q8 else Q8(uc)
            uqc = uq.conj()
            for xc, zc, cc in tp_terms:
                op_list.append((xw, zw, xc, zc, -(uq * cc * Q8_HALF)))
            for xc, zc, cc in pt_terms:
                op_list.append((xw, zw, xc, zc, -(uqc * cc * Q8_HALF)))
        e_pt = eval_op_terms(op_list)
        check(e_pt.is_zero(), f"c06_d{degree}_H_prop_t{t}_zero")
        prop_checked += 1
    check(prop_checked + prop_omitted == L, f"c06_d{degree}_all_L_accounted")
    return prop_checked, prop_omitted


def verify_dw_fk_unbuffered_seam_invariant(model, degree, n_data):
    """Verify Theorem 6(a) unbuffered single-Z_0 Mirror-GHZ trajectory structure
    and Hamming-weight seam factorization-independence inequality:
      s(t) = min(t, L - t), L = 2*n_data + 1, L_mid = n_data,
      wt(P_w) <= 2*degree - (n_data + 1 - min(s(t1), s(t2))) <= min(s(t1), s(t2)) - 2
    for all disagreement-eligible interior time pairs (t1, t2) in [n+1-d, n+d]^2.
    """
    L = model.L
    n_w = model.n_work
    check(n_w == n_data + 1 and L == 2 * n_data + 1 and model.L_mid == n_data, "c06_unbuf_params")
    anc_mask = 1
    bit_q0 = 1 << n_data

    # Check boundary states t=0 and t=L
    check(model.phi[0] == {0: Fraction(1)} and model.chi[0] == {bit_q0: Fraction(1)}, "c06_unbuf_t0")
    check(model.phi[L] == {bit_q0: Fraction(1)} and model.chi[L] == {0: Fraction(1)}, "c06_unbuf_tL")

    # Check EVERY interior state t in 1..L-1 has exact data string w^(s(t)) = 1^{s(t)} 0^{n-s(t)}
    w_masks = {}
    for t in range(1, L):
        s_t = t if t <= n_data else (L - t)
        # qubits 0..s_t-1 are set to 1; qubit q is at bit (n_w - 1 - q) = (n_data - q)
        w_t = 0
        for q in range(s_t):
            w_t |= (1 << (n_data - q))
        w_masks[t] = w_t
        exp_supp = frozenset((0, anc_mask, w_t, w_t | anc_mask))
        p_t = model.phi[t]
        c_t = model.chi[t]
        check(frozenset(p_t.keys()) == exp_supp, f"c06_unbuf_phi_supp_n{n_data}_t{t}")
        check(frozenset(c_t.keys()) == exp_supp, f"c06_unbuf_chi_supp_n{n_data}_t{t}")
        a0 = p_t[0]
        a1 = p_t[w_t]
        exp_sign = Fraction(1, 2) if t <= n_data else Fraction(-1, 2)
        check(a0 == Fraction(1, 2) and a1 == exp_sign, f"c06_unbuf_phi_amp_n{n_data}_t{t}")
        check(p_t[anc_mask] == a0 and p_t[w_t | anc_mask] == a1, f"c06_unbuf_phi_anc_n{n_data}_t{t}")
        check(c_t[0] == a0 and c_t[anc_mask] == a0, f"c06_unbuf_chi_0_n{n_data}_t{t}")
        check(c_t[w_t] == -a1 and c_t[w_t | anc_mask] == -a1, f"c06_unbuf_chi_neg_n{n_data}_t{t}")

    def sparse_mat_elem_rat(st_left, st_right, xw, zw):
        acc_r = Fraction(0)
        acc_i = Fraction(0)
        for s, amp in st_right.items():
            ph, s2 = apply_pauli_to_basis((xw, zw), s)
            if s2 in st_left:
                p = st_left[s2] * amp
                if ph == 0:
                    acc_r = acc_r + p
                elif ph == 1:
                    acc_i = acc_i + p
                elif ph == 2:
                    acc_r = acc_r - p
                else:
                    acc_i = acc_i - p
        return (acc_r, acc_i)

    # Check seam invariance across all disagreement-eligible pairs (t1, t2) in [n+1-d, n+d]^2,
    # including BOTH diagonal x_w in {0, anc_mask} AND off-diagonal nonzero-to-nonzero
    # x_w in {w_{t1} ^ w_{t2}, (w_{t1} ^ w_{t2}) | anc_mask}!
    t_lo = n_data + 1 - degree
    t_hi = n_data + degree
    tested = 0
    nonzero = 0
    offdiag_nz = 0
    for t1 in range(t_lo, t_hi + 1):
        s1 = t1 if t1 <= n_data else (L - t1)
        for t2 in range(t_lo, t_hi + 1):
            s2 = t2 if t2 <= n_data else (L - t2)
            s_min_pair = s1 if s1 <= s2 else s2
            budget = 2 * degree - (n_data + 1 - s_min_pair)
            check(budget <= s_min_pair - 2, f"c06_unbuf_budget_lt_smin_n{n_data}_{t1}_{t2}")
            dx = w_masks[t1] ^ w_masks[t2]
            x_cands = [0, anc_mask]
            if dx != 0:
                x_cands.append(dx)
                x_cands.append(dx | anc_mask)
            for xw in x_cands:
                if xw.bit_count() > budget:
                    continue
                for zw in range(1 << n_w):
                    if pauli_weight(xw, zw) > budget:
                        continue
                    vF = sparse_mat_elem_rat(model.phi[t1], model.phi[t2], xw, zw)
                    vB = sparse_mat_elem_rat(model.chi[t1], model.chi[t2], xw, zw)
                    check(vF == vB, f"c06_unbuf_seam_eq_n{n_data}_t{t1}_{t2}_{xw}_{zw}")
                    tested += 1
                    if vF[0] != 0 or vF[1] != 0:
                        nonzero += 1
                        if dx != 0 and (xw & ~anc_mask) == dx:
                            offdiag_nz += 1
    check(offdiag_nz > 0, f"c06_unbuf_has_nonzero_offdiag_wt_transition_n{n_data}")
    return tested, nonzero, offdiag_nz


def run_check_06_thm6_domain_wall_fk():
    # ========================================================================
    # Part (a): UNBUFFERED single-Z_0 Mirror-GHZ C_GHZ(n) = E_n^dag Z_0 E_n
    # (L = 2n + 1, literally identical to Theorem 2(3)!) for n = 7, 8, 9
    # ========================================================================
    # Witness 6U-7: Unbuffered n = 7 (23 qubits, L = 15, L_mid = 7, d = 3)
    enc_u7 = [("H2", (0, 7))] + [("CNOT", (0, j)) for j in range(1, 7)]
    gates_u7 = enc_u7 + [("Z", (0,))] + list(reversed(enc_u7))
    check(len(gates_u7) == 15, "c06_u7_L15")
    fk_u7 = DomainWallFKGramSum(8, gates_u7, L_mid=7, use_q8=False)
    u7_ok, u7_om = verify_dw_fk_hamiltonian_zero(fk_u7, degree=3)
    check(u7_ok == 15 and u7_om == 0, "c06_u7_all_15_5local_Hprop_zero_0_omitted")
    u7_seam, u7_nz, u7_off_nz = verify_dw_fk_unbuffered_seam_invariant(fk_u7, degree=3, n_data=7)

    # Seam-straddling 36-op (72x72 realified) PSD submatrix + algebraic collision audit on unbuffered n=7
    def cbit_u7(c_1based):
        return 1 << (fk_u7.L - c_1based)

    def wbit_u7(q_0based):
        return 1 << (7 - q_0based)

    sub_u7_ops = [
        (0, 0, 0, 0),
        (0, wbit_u7(0), 0, 0), (wbit_u7(0), 0, 0, 0), (0, wbit_u7(1), 0, 0), (0, wbit_u7(2), 0, 0),
        (0, wbit_u7(3), 0, 0), (0, wbit_u7(4), 0, 0),
        (0, 0, cbit_u7(6), 0), (0, 0, cbit_u7(7), 0), (0, 0, cbit_u7(8), 0), (0, 0, cbit_u7(9), 0), (0, 0, cbit_u7(10), 0),
        (0, 0, 0, cbit_u7(7)), (0, 0, 0, cbit_u7(8)), (0, 0, 0, cbit_u7(9)),
        (0, 0, cbit_u7(8), cbit_u7(8)),
        (0, wbit_u7(0), cbit_u7(8), 0),
        (0, wbit_u7(0), cbit_u7(8), cbit_u7(8)),
        (0, wbit_u7(0), cbit_u7(8), cbit_u7(7)),
        (0, wbit_u7(0), cbit_u7(8), cbit_u7(9)),
        (0, 0, cbit_u7(7) | cbit_u7(8), 0),
        (0, 0, cbit_u7(8) | cbit_u7(9), 0),
        (0, wbit_u7(1), cbit_u7(7) | cbit_u7(8), 0),
        (0, wbit_u7(2), cbit_u7(7) | cbit_u7(8), 0),
        (0, 0, cbit_u7(7) | cbit_u7(8) | cbit_u7(9), 0),
        (0, wbit_u7(1) | wbit_u7(2), 0, cbit_u7(8)),
        (wbit_u7(6), 0, cbit_u7(7) | cbit_u7(8), 0),
        (0, wbit_u7(0) | wbit_u7(1) | wbit_u7(2), 0, 0),
        (wbit_u7(0) | wbit_u7(1) | wbit_u7(2), 0, 0, 0),
        (0, wbit_u7(0), 0, cbit_u7(1)),
        (0, wbit_u7(0), 0, cbit_u7(15)),
        (0, 0, 0, cbit_u7(1)), (0, 0, 0, cbit_u7(15)),
        (0, 0, cbit_u7(1), 0), (0, 0, cbit_u7(15), 0),
        (wbit_u7(1), wbit_u7(0), cbit_u7(2), 0),
    ]
    for op in sub_u7_ops:
        check(pauli_weight(op[0], op[1]) + pauli_weight(op[2], op[3]) <= 3, f"c06_u7_sub_wt_le_3_{op}")
    Bu7 = len(sub_u7_ops)
    check(Bu7 == 36, "c06_u7_sub_basis_36")
    vFu7 = [fk_u7.apply_op_to_branch(fk_u7.phi, op, True) for op in sub_u7_ops]
    vBu7 = [fk_u7.apply_op_to_branch(fk_u7.chi, op, False) for op in sub_u7_ops]
    Mu7_re = [[Fraction(0)] * Bu7 for _ in range(Bu7)]
    Mu7_im = [[Fraction(0)] * Bu7 for _ in range(Bu7)]
    pu7_map = {}
    pu7_coll = 0
    for i in range(Bu7):
        for j in range(Bu7):
            ipF = fk_u7.inner_vecs(vFu7[i], vFu7[j])
            ipB = fk_u7.inner_vecs(vBu7[i], vBu7[j])
            vr, vi = ipF[0] + ipB[0], ipF[1] + ipB[1]
            Mu7_re[i][j] = vr
            Mu7_im[i][j] = vi
            ph_w, (pxw, pzw) = pauli_mul((sub_u7_ops[i][0], sub_u7_ops[i][1]), (sub_u7_ops[j][0], sub_u7_ops[j][1]))
            ph_c, (pxc, pzc) = pauli_mul((sub_u7_ops[i][2], sub_u7_ops[i][3]), (sub_u7_ops[j][2], sub_u7_ops[j][3]))
            cr, ci = mul_pair_by_i_pow((vr, vi), -(ph_w + ph_c))
            pkey = (pxw, pzw, pxc, pzc)
            if pkey in pu7_map:
                check(pu7_map[pkey] == (cr, ci), f"c06_u7_alg_consistent_{i}_{j}")
                pu7_coll += 1
            else:
                pu7_map[pkey] = (cr, ci)
    check(pu7_coll > 20, "c06_u7_nontrivial_alg_collisions")
    Ru7 = hermitian_to_real_block(Mu7_re, Mu7_im)
    ok_ru7, rk_ru7, _ = certify_psd_ldlt(Ru7, strict=False, label="c06_u7_d3_ldlt")
    check(ok_ru7, "c06_u7_d3_psd")

    # Regression test (combined work+clock phase migration & complex phase gamma):
    # A = X_{w6} x Y_{c1}, B = Y_{w6} x X_{c1} vs A' = B, B' = A on unbuffered n = 7.
    # Individual work/clock factors have opposite phases (+i/-i vs -i/+i), yet the combined
    # product Z_{w6} x Z_{c1} has gamma = +1 and identical Gram & canonical value -3/4.
    op_ph_A = (wbit_u7(6), 0, cbit_u7(1), cbit_u7(1))
    op_ph_B = (wbit_u7(6), wbit_u7(6), cbit_u7(1), 0)
    ph_w1, (pw_x1, pw_z1) = pauli_mul((op_ph_A[0], op_ph_A[1]), (op_ph_B[0], op_ph_B[1]))
    ph_c1, (pc_x1, pc_z1) = pauli_mul((op_ph_A[2], op_ph_A[3]), (op_ph_B[2], op_ph_B[3]))
    ph_w2, (pw_x2, pw_z2) = pauli_mul((op_ph_B[0], op_ph_B[1]), (op_ph_A[0], op_ph_A[1]))
    ph_c2, (pc_x2, pc_z2) = pauli_mul((op_ph_B[2], op_ph_B[3]), (op_ph_A[2], op_ph_A[3]))
    check(ph_w1 == 1 and ph_c1 == 3 and ph_w2 == 3 and ph_c2 == 1, "c06_u7_phase_migration_opposite_factors")
    check(((ph_w1 + ph_c1) & 3) == 0 and ((ph_w2 + ph_c2) & 3) == 0, "c06_u7_phase_migration_combined_pos1")
    check((pw_x1, pw_z1, pc_x1, pc_z1) == (pw_x2, pw_z2, pc_x2, pc_z2) == (0, wbit_u7(6), 0, cbit_u7(1)), "c06_u7_phase_migration_same_prod")
    val_ph_1 = fk_u7.eval_pair(op_ph_A, op_ph_B)
    val_ph_2 = fk_u7.eval_pair(op_ph_B, op_ph_A)
    val_ph_can = fk_u7.eval_pauli_via_split((0, wbit_u7(6), 0, cbit_u7(1)), degree=3)
    check(val_ph_1 == val_ph_2 == val_ph_can == (Fraction(-3, 4), Fraction(0)), "c06_u7_phase_migration_exact_neg3_4")
    # Non-vacuous complex-phase gamma = -i regression:
    # (Y_{w6} x Z_{c1}) * (X_{w6} x I_c) = -i (Z_{w6} x Z_{c1}), with E[Z_{w6} x Z_{c1}] = -3/4
    # and G(A, B) = (-i)(-3/4) = +3i/4 (rejecting both opposite phase -3i/4 and 0).
    op_cx_A = (wbit_u7(6), wbit_u7(6), 0, cbit_u7(1))
    op_cx_B = (wbit_u7(6), 0, 0, 0)
    ph_cx_w, (cx_pw_x, cx_pw_z) = pauli_mul((op_cx_A[0], op_cx_A[1]), (op_cx_B[0], op_cx_B[1]))
    ph_cx_c, (cx_pc_x, cx_pc_z) = pauli_mul((op_cx_A[2], op_cx_A[3]), (op_cx_B[2], op_cx_B[3]))
    check(((ph_cx_w + ph_cx_c) & 3) == 3, "c06_u7_complex_phase_gamma_neg_i")
    check(
        (cx_pw_x, cx_pw_z, cx_pc_x, cx_pc_z) == (0, wbit_u7(6), 0, cbit_u7(1)),
        "c06_u7_complex_phase_prod_zw6_zc1",
    )
    val_cx_pair = fk_u7.eval_pair(op_cx_A, op_cx_B)
    val_cx_can = fk_u7.eval_pauli_via_split((0, wbit_u7(6), 0, cbit_u7(1)), degree=3)
    check(val_cx_can == (Fraction(-3, 4), Fraction(0)), "c06_u7_complex_phase_can_nonzero_neg3_4")
    check(val_cx_pair == (Fraction(0), Fraction(3, 4)), "c06_u7_complex_phase_pair_pos3i_4")
    check(val_cx_pair == mul_pair_by_i_pow(val_cx_can, 3), "c06_u7_complex_phase_linear_extension")
    check(
        val_cx_pair != mul_pair_by_i_pow(val_cx_can, 1) and val_cx_pair != (Fraction(0), Fraction(0)),
        "c06_u7_complex_phase_rejects_opposite_and_zero",
    )

    # Witness 6U-8: Unbuffered even n = 8 (26 qubits, L = 17, L_mid = 8, d = 3)
    enc_u8 = [("H2", (0, 8))] + [("CNOT", (0, j)) for j in range(1, 8)]
    gates_u8 = enc_u8 + [("Z", (0,))] + list(reversed(enc_u8))
    check(len(gates_u8) == 17, "c06_u8_L17")
    fk_u8 = DomainWallFKGramSum(9, gates_u8, L_mid=8, use_q8=False)
    u8_ok, u8_om = verify_dw_fk_hamiltonian_zero(fk_u8, degree=3)
    check(u8_ok == 17 and u8_om == 0, "c06_u8_all_17_5local_Hprop_zero_0_omitted")
    u8_seam, u8_nz, u8_off_nz = verify_dw_fk_unbuffered_seam_invariant(fk_u8, degree=3, n_data=8)

    # Witness 6U-9: Unbuffered n = 9 at d = 4 (29 qubits, L = 19, L_mid = 9, d = 4)
    enc_u9 = [("H2", (0, 9))] + [("CNOT", (0, j)) for j in range(1, 9)]
    gates_u9 = enc_u9 + [("Z", (0,))] + list(reversed(enc_u9))
    check(len(gates_u9) == 19, "c06_u9_L19")
    fk_u9 = DomainWallFKGramSum(10, gates_u9, L_mid=9, use_q8=False)
    u9_ok, u9_om = verify_dw_fk_hamiltonian_zero(fk_u9, degree=4)
    check(u9_ok == 19 and u9_om == 0, "c06_u9_all_19_5local_Hprop_zero_0_omitted")
    u9_seam, u9_nz, u9_off_nz = verify_dw_fk_unbuffered_seam_invariant(fk_u9, degree=4, n_data=9)

    # ========================================================================
    # Part (b): Buffered & Partial-Locality Controls (Witnesses 6A..6E)
    # ========================================================================
    # Witness 6A: Full degree-1 moment matrix control (n_data = 3, 11 qubits, 34 ops)
    n_data1 = 3
    n_w1 = 4
    enc1 = [("H2", (0, 3)), ("CNOT", (0, 1)), ("CNOT", (0, 2))]
    buf1 = [("Z", (0,))]
    gates1 = enc1 + buf1 + list(reversed(enc1))
    fk1 = DomainWallFKGramSum(n_w1, gates1, L_mid=3, use_q8=False)

    basis1 = [(0, 0, 0, 0)]
    for q in range(n_w1):
        b = 1 << q
        basis1.append((b, 0, 0, 0))
        basis1.append((0, b, 0, 0))
        basis1.append((b, b, 0, 0))
    for c in range(fk1.L):
        b = 1 << c
        basis1.append((0, 0, b, 0))
        basis1.append((0, 0, 0, b))
        basis1.append((0, 0, b, b))
    B1 = len(basis1)
    check(B1 == 34, "c06_w6a_basis_34")

    vF1 = [fk1.apply_op_to_branch(fk1.phi, op, True) for op in basis1]
    vB1 = [fk1.apply_op_to_branch(fk1.chi, op, False) for op in basis1]
    M1_re = [[Fraction(0)] * B1 for _ in range(B1)]
    M1_im = [[Fraction(0)] * B1 for _ in range(B1)]
    prod_val_map = {}
    alg_collisions_checked = 0
    for i in range(B1):
        for j in range(B1):
            ipF = fk1.inner_vecs(vF1[i], vF1[j])
            ipB = fk1.inner_vecs(vB1[i], vB1[j])
            vr, vi = ipF[0] + ipB[0], ipF[1] + ipB[1]
            M1_re[i][j] = vr
            M1_im[i][j] = vi
            ph_w, (pxw, pzw) = pauli_mul((basis1[i][0], basis1[i][1]), (basis1[j][0], basis1[j][1]))
            ph_c, (pxc, pzc) = pauli_mul((basis1[i][2], basis1[i][3]), (basis1[j][2], basis1[j][3]))
            cr, ci = mul_pair_by_i_pow((vr, vi), -(ph_w + ph_c))
            pkey = (pxw, pzw, pxc, pzc)
            if pkey in prod_val_map:
                check(prod_val_map[pkey] == (cr, ci), f"c06_w6a_alg_consistent_{i}_{j}")
                alg_collisions_checked += 1
            else:
                prod_val_map[pkey] = (cr, ci)
    check(alg_collisions_checked > 50, "c06_w6a_nontrivial_alg_collisions")
    R1 = hermitian_to_real_block(M1_re, M1_im)
    ok_r1, rk_r1, _ = certify_psd_ldlt(R1, strict=False, label="c06_w6a_d1_full_ldlt")
    check(ok_r1, "c06_w6a_d1_full_psd")
    prop_ok_1, prop_om_1 = verify_dw_fk_hamiltonian_zero(fk1, degree=1)
    check(prop_ok_1 == 0 and prop_om_1 == 7, "c06_w6a_d1_partial_locality_counts")
    seam_1_tested, seam_1_nz = verify_dw_fk_seam_invariant(fk1, degree=1, n_data=n_data1, has_ancilla=True)

    # Witness 6B: Pure-Fraction FULL 5-local Kitaev at d = 3, odd n_data = 7 (27 qubits)
    n_data3 = 7
    n_w3 = 8
    enc3 = [("H2", (0, 7))] + [("CNOT", (0, j)) for j in range(1, 7)]
    buf3 = [("Z", (j,)) for j in range(5)]
    gates3 = enc3 + buf3 + list(reversed(enc3))
    check(len(gates3) == 19, "c06_w6b_L19")
    fk3 = DomainWallFKGramSum(n_w3, gates3, L_mid=9, use_q8=False)

    prop_ok_3, prop_om_3 = verify_dw_fk_hamiltonian_zero(fk3, degree=3)
    check(prop_ok_3 == 19 and prop_om_3 == 0, "c06_w6b_all_19_5local_Hprop_exact_zero_0_omitted")
    seam_3_tested, seam_3_nz = verify_dw_fk_seam_invariant(fk3, degree=3, n_data=n_data3, has_ancilla=True)

    def cbit(c_1based):
        return 1 << (fk3.L - c_1based)

    def wbit(q_0based):
        return 1 << (n_w3 - 1 - q_0based)

    sub3_ops = [
        (0, 0, 0, 0),
        (0, wbit(0), 0, 0), (wbit(0), 0, 0, 0), (0, wbit(1), 0, 0), (0, wbit(2), 0, 0),
        (0, wbit(3), 0, 0), (0, wbit(4), 0, 0),
        (0, 0, cbit(8), 0), (0, 0, cbit(9), 0), (0, 0, cbit(10), 0), (0, 0, cbit(11), 0), (0, 0, cbit(12), 0),
        (0, 0, 0, cbit(9)), (0, 0, 0, cbit(10)), (0, 0, 0, cbit(11)),
        (0, 0, cbit(10), cbit(10)),
        (0, wbit(2), cbit(10), 0),
        (0, wbit(2), cbit(10), cbit(10)),
        (0, wbit(2), cbit(10), cbit(9)),
        (0, wbit(2), cbit(10), cbit(11)),
        (0, 0, cbit(9) | cbit(10), 0),
        (0, 0, cbit(10) | cbit(11), 0),
        (0, wbit(1), cbit(9) | cbit(10), 0),
        (0, wbit(2), cbit(9) | cbit(10), 0),
        (0, 0, cbit(9) | cbit(10) | cbit(11), 0),
        (0, wbit(1) | wbit(2), 0, cbit(10)),
        (wbit(0) | wbit(1), 0, cbit(10), 0),
        (0, wbit(0) | wbit(1) | wbit(2), 0, 0),
        (wbit(0) | wbit(1) | wbit(2), 0, 0, 0),
        (0, wbit(0), 0, cbit(1)),
        (0, wbit(0), 0, cbit(19)),
        (0, 0, 0, cbit(1)), (0, 0, 0, cbit(19)),
        (0, 0, cbit(1), 0), (0, 0, cbit(19), 0),
        (wbit(1), wbit(0), cbit(2), 0),
    ]
    for op in sub3_ops:
        check(pauli_weight(op[0], op[1]) + pauli_weight(op[2], op[3]) <= 3, f"c06_w6b_sub_wt_le_3_{op}")
    B3 = len(sub3_ops)
    check(B3 == 36, "c06_w6b_sub_basis_36")
    vF3 = [fk3.apply_op_to_branch(fk3.phi, op, True) for op in sub3_ops]
    vB3 = [fk3.apply_op_to_branch(fk3.chi, op, False) for op in sub3_ops]
    M3_re = [[Fraction(0)] * B3 for _ in range(B3)]
    M3_im = [[Fraction(0)] * B3 for _ in range(B3)]
    p3_map = {}
    p3_coll = 0
    for i in range(B3):
        for j in range(B3):
            ipF = fk3.inner_vecs(vF3[i], vF3[j])
            ipB = fk3.inner_vecs(vB3[i], vB3[j])
            vr, vi = ipF[0] + ipB[0], ipF[1] + ipB[1]
            M3_re[i][j] = vr
            M3_im[i][j] = vi
            ph_w, (pxw, pzw) = pauli_mul((sub3_ops[i][0], sub3_ops[i][1]), (sub3_ops[j][0], sub3_ops[j][1]))
            ph_c, (pxc, pzc) = pauli_mul((sub3_ops[i][2], sub3_ops[i][3]), (sub3_ops[j][2], sub3_ops[j][3]))
            cr, ci = mul_pair_by_i_pow((vr, vi), -(ph_w + ph_c))
            pkey = (pxw, pzw, pxc, pzc)
            if pkey in p3_map:
                check(p3_map[pkey] == (cr, ci), f"c06_w6b_alg_consistent_{i}_{j}")
                p3_coll += 1
            else:
                p3_map[pkey] = (cr, ci)
    check(p3_coll > 20, "c06_w6b_nontrivial_alg_collisions")
    R3 = hermitian_to_real_block(M3_re, M3_im)
    ok_r3, rk_r3, _ = certify_psd_ldlt(R3, strict=False, label="c06_w6b_d3_ldlt")
    check(ok_r3, "c06_w6b_d3_psd")

    # Witness 6C: Partial-locality 4-T magic-state control at d = 2, n = 5 (19 qubits)
    enc_t = [("H_Q8", (0,))] + [("CNOT", (0, j)) for j in range(1, 5)]
    buf_t = [("T_Q8", (j,)) for j in range(4)]
    gates_t = enc_t + buf_t + list(reversed(enc_t))
    fk_t = DomainWallFKGramSum(5, gates_t, L_mid=7, use_q8=True)
    dense_t6 = [fk_t.phi[6].get(x, Q8_ZERO) for x in range(32)]
    inv_m2_t6 = sv_stabilizer_renyi2_inv(dense_t6, 5)
    check(inv_m2_t6 == Q8(Fraction(3, 4)), "c06_w6c_tbuffer_magic_state_3_4")
    prop_ok_t, prop_om_t = verify_dw_fk_hamiltonian_zero(fk_t, degree=2)
    check(prop_ok_t == 6 and prop_om_t == 8, "c06_w6c_tbuffer_6_checked_8_omitted")
    seam_t5_tested, seam_t5_nz = verify_dw_fk_seam_invariant(fk_t, degree=2, n_data=5, has_ancilla=False)

    # Witness 6D: FULL 5-local Kitaev non-stabilizer 12-T buffer at d = 3, odd n = 7 (33 qubits)
    enc_t7 = [("H_Q8", (0,))] + [("CNOT", (0, j)) for j in range(1, 7)]
    buf_t7 = [("T_Q8", (j % 7,)) for j in range(12)]
    gates_t7 = enc_t7 + buf_t7 + list(reversed(enc_t7))
    check(len(gates_t7) == 26, "c06_w6d_L26")
    fk_t7 = DomainWallFKGramSum(7, gates_t7, L_mid=13, use_q8=True)
    check(fk_t7.phi[12][0] == Q8_ISQRT2 and fk_t7.phi[12][127] == -(Q8_ISQRT2 * Q8_Z), "c06_w6d_t12_magic_state")
    prop_ok_t7, prop_om_t7 = verify_dw_fk_hamiltonian_zero(fk_t7, degree=3)
    check(prop_ok_t7 == 26 and prop_om_t7 == 0, "c06_w6d_all_26_5local_Hprop_exact_zero_0_omitted")
    seam_t7_tested, seam_t7_nz = verify_dw_fk_seam_invariant(fk_t7, degree=3, n_data=7, has_ancilla=False)

    # Witness 6E: EVEN-n FULL 5-local Kitaev witness at d = 3, even n_data = 8 (30 qubits)
    n_data8 = 8
    n_w8 = 9
    enc8 = [("H2", (0, 8))] + [("CNOT", (0, j)) for j in range(1, 8)]
    buf8 = [("Z", (j,)) for j in range(5)]
    gates8 = enc8 + buf8 + list(reversed(enc8))
    check(len(gates8) == 21, "c06_w6e_even_n8_L21")
    fk8 = DomainWallFKGramSum(n_w8, gates8, L_mid=10, use_q8=False)
    prop_ok_8, prop_om_8 = verify_dw_fk_hamiltonian_zero(fk8, degree=3)
    check(prop_ok_8 == 21 and prop_om_8 == 0, "c06_w6e_even_n8_all_21_5local_Hprop_exact_zero_0_omitted")
    seam_8_tested, seam_8_nz = verify_dw_fk_seam_invariant(fk8, degree=3, n_data=n_data8, has_ancilla=True)

    return {
        "w6u_unbuf_n7_d3_23q": {
            "L": 15,
            "Hprop_checked": u7_ok,
            "sub_rank": rk_ru7,
            "seam_tested": u7_seam,
            "seam_nz": u7_nz,
            "offdiag_nz": u7_off_nz,
        },
        "w6u_unbuf_n8_d3_26q": {
            "L": 17,
            "Hprop_checked": u8_ok,
            "seam_tested": u8_seam,
            "seam_nz": u8_nz,
            "offdiag_nz": u8_off_nz,
        },
        "w6u_unbuf_n9_d4_29q": {
            "L": 19,
            "Hprop_checked": u9_ok,
            "seam_tested": u9_seam,
            "seam_nz": u9_nz,
            "offdiag_nz": u9_off_nz,
        },
        "w6a_d1_n3": {"full_basis": B1, "ldlt_rank": rk_r1, "Hprop_checked": prop_ok_1, "seam_tested": seam_1_tested},
        "w6b_d3_n7_27q": {"Hprop_checked": prop_ok_3, "sub_rank": rk_r3, "seam_tested": seam_3_tested, "seam_nz": seam_3_nz},
        "w6c_d2_n5_4T": {"magic_inv_m2": str(inv_m2_t6.a), "Hprop_checked": prop_ok_t, "seam_tested": seam_t5_tested},
        "w6d_d3_n7_12T_33q": {"Hprop_checked": prop_ok_t7, "seam_tested": seam_t7_tested, "seam_nz": seam_t7_nz},
        "w6e_d3_n8_30q": {"Hprop_checked": prop_ok_8, "seam_tested": seam_8_tested, "seam_nz": seam_8_nz},
    }


# ============================================================================
# Check 07: Exact-Clock FK 2-Stage Tseitin Gates, Dense 96x96 Ground-Energy
# Certification, 2-Sided Extent Checks, & Exact Graph Expansion Certification
# ============================================================================

def exact_comb_min_bdry(m, edges, vertex_transitive=False):
    adj = [0] * m
    for u, v in edges:
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    k_reg = adj[0].bit_count()
    for v in range(m):
        check(adj[v].bit_count() == k_reg, f"c07_graph_reg_m{m}_v{v}")

    half_m = m // 2
    mb = [0] * (half_m + 1)
    for k in range(1, half_m + 1):
        best = k_reg * m + 1
        if vertex_transitive:
            if k == 1:
                es_set = frozenset(edges)
                for u, v in edges:
                    a, b = (u + 1) % m, (v + 1) % m
                    check((min(a, b), max(a, b)) in es_set, f"c07_graph_vt_shift_m{m}")
            need = k - 1
            if need == 0:
                best = k_reg
            else:
                idx = list(range(1, need + 1))
                while True:
                    mask = 1
                    for vv in idx:
                        mask |= (1 << vv)
                    nmask = ~mask
                    b_sz = (adj[0] & nmask).bit_count()
                    for vv in idx:
                        b_sz += (adj[vv] & nmask).bit_count()
                    if b_sz < best:
                        best = b_sz
                    pos = need - 1
                    while pos >= 0 and idx[pos] == m - need + pos:
                        pos -= 1
                    if pos < 0:
                        break
                    idx[pos] += 1
                    for j in range(pos + 1, need):
                        idx[j] = idx[j - 1] + 1
        else:
            idx = list(range(k))
            while True:
                mask = 0
                for vv in idx:
                    mask |= (1 << vv)
                nmask = ~mask
                b_sz = 0
                for vv in idx:
                    b_sz += (adj[vv] & nmask).bit_count()
                if b_sz < best:
                    best = b_sz
                pos = k - 1
                while pos >= 0 and idx[pos] == m - k + pos:
                    pos -= 1
                if pos < 0:
                    break
                idx[pos] += 1
                for j in range(pos + 1, k):
                    idx[j] = idx[j - 1] + 1
        mb[k] = best
    h_val = min(Fraction(mb[k], k) for k in range(1, half_m + 1))
    s_min = m // 4
    mu_val = min(mb[k] for k in range(s_min + 1, half_m + 1))
    return mb, h_val, mu_val


def certify_connected_cut_bound(m, edges, orbit_roots, aut_perms, max_sz, cut_thresh):
    """Exact frontier-exclusion connected-subgraph DFS threshold-certification routine (<= cut_thresh).
    Returns (min_conn_obs, min_conn_lb, min_all_lb, visited).
    """
    es_set = frozenset(edges)
    adj = [0] * m
    for u, v in edges:
        check(0 <= u < v < m, f"c07_conn_dfs_simple_edge_{u}_{v}")
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    check(len(es_set) == len(edges), "c07_conn_dfs_no_parallel_edges")
    k_reg = adj[0].bit_count()
    for v in range(m):
        check(adj[v].bit_count() == k_reg, f"c07_conn_dfs_reg_v{v}")

    for pi, perm in enumerate(aut_perms):
        check(len(perm) == m and len(set(perm)) == m, f"c07_conn_dfs_aut_bij_{pi}")
        for u, v in edges:
            a, b = perm[u], perm[v]
            check((min(a, b), max(a, b)) in es_set, f"c07_conn_dfs_aut_edge_{pi}_{u}_{v}")
    reached = set(orbit_roots)
    frontier_v = list(orbit_roots)
    while frontier_v:
        cur = frontier_v.pop()
        for perm in aut_perms:
            nxt = perm[cur]
            if nxt not in reached:
                reached.add(nxt)
                frontier_v.append(nxt)
    check(len(reached) == m, "c07_conn_dfs_orbits_cover_all_vertices")

    min_conn_obs = [k_reg * m + 1] * (max_sz + 1)
    visited = 0

    def dfs(S_mask, sz, cut, front, forb):
        nonlocal visited
        visited += 1
        if cut < min_conn_obs[sz]:
            min_conn_obs[sz] = cut
        if sz == max_sz:
            return
        if cut - k_reg * (max_sz - sz) > cut_thresh:
            return
        f = front
        fb = forb
        while f:
            lsb = f & -f
            v = lsb.bit_length() - 1
            f ^= lsb
            deg_in = (adj[v] & S_mask).bit_count()
            nc = cut + k_reg - 2 * deg_in
            ns = S_mask | lsb
            nfb = fb | lsb
            nf = f | (adj[v] & ~nfb)
            dfs(ns, sz + 1, nc, nf, nfb)
            fb |= lsb

    for root in orbit_roots:
        dfs(1 << root, 1, k_reg, adj[root], 1 << root)

    min_conn_lb = [min(val, cut_thresh + 1) for val in min_conn_obs]
    min_all_lb = list(min_conn_lb)
    for k in range(2, max_sz + 1):
        for j in range(1, k // 2 + 1):
            cand = min_all_lb[j] + min_all_lb[k - j]
            if cand < min_all_lb[k]:
                min_all_lb[k] = cand
    return min_conn_obs, min_conn_lb, min_all_lb, visited


def certify_spectral_cheeger(m, edges, gamma_rat, label):
    deg = [0] * m
    adj = [[0] * m for _ in range(m)]
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
        adj[u][v] = 1
        adj[v][u] = 1
    k_reg = deg[0]
    for v in range(m):
        check(deg[v] == k_reg, f"{label}_reg_v{v}")
    g_over_m = frac_div(gamma_rat, m)
    M = [[Fraction(0)] * m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            val = g_over_m
            if i == j:
                val = val + Fraction(k_reg) - gamma_rat
            elif adj[i][j]:
                val = val - Fraction(1)
            M[i][j] = val
    ok, rk, _ = certify_psd_ldlt(M, strict=False, label=label)
    check(ok, f"{label}_spectral_psd")
    s_min = m // 4
    k0 = s_min + 1
    lb_frac = frac_div(gamma_rat * k0 * (m - k0), m)
    lb_ceil = (lb_frac.numerator + lb_frac.denominator - 1) // lb_frac.denominator
    return lb_ceil, rk


def run_check_07_exact_clock_gates_and_expansion():
    I4 = [[Q8_ONE if r == c else Q8_ZERO for c in range(4)] for r in range(4)]
    I8 = [[Q8_ONE if r == c else Q8_ZERO for c in range(8)] for r in range(8)]
    I16 = [[Q8_ONE if r == c else Q8_ZERO for c in range(16)] for r in range(16)]

    # 1. Pure-rational 2-qubit Clifford XCNOT and folded X_v * XCNOT
    H0_2 = build_mat_from_pauli_terms_lsb(2, [(1, 0, Q8_ISQRT2), (0, 1, Q8_ISQRT2)])
    CNOT_01 = build_mat_from_pauli_terms_lsb(2, [
        (0, 0, Q8_HALF), (0, 1, Q8_HALF), (2, 0, Q8_HALF), (2, 1, -Q8_HALF),
    ])
    XCNOT_01 = build_mat_from_pauli_terms_lsb(2, [
        (0, 0, Q8_HALF), (1, 0, Q8_HALF), (2, 0, Q8_HALF), (3, 0, -Q8_HALF),
    ])
    X1_2 = build_mat_from_pauli_terms_lsb(2, [(2, 0, Q8_ONE)])
    XCNOT_B1 = build_mat_from_pauli_terms_lsb(2, [
        (2, 0, Q8_HALF), (3, 0, Q8_HALF), (0, 0, Q8_HALF), (1, 0, -Q8_HALF),
    ])
    check(mat_mul_dense(mat_mul_dense(H0_2, CNOT_01, True), H0_2, True) == XCNOT_01, "c07_xcnot_h_conj_exact")
    check(mat_mul_dense(X1_2, XCNOT_01, True) == XCNOT_B1, "c07_xcnot_b1_product_exact")
    for lbl_g, G_m in (("CNOT", CNOT_01), ("XCNOT", XCNOT_01), ("XCNOT_B1", XCNOT_B1)):
        for r in range(4):
            for c in range(4):
                check(G_m[r][c].is_real_rational(), f"c07_{lbl_g}_pure_Q_{r}_{c}")
        check(mat_dagger(G_m, True) == G_m, f"c07_{lbl_g}_hermitian")
        check(mat_mul_dense(G_m, G_m, True) == I4, f"c07_{lbl_g}_involutory_unitary")
        for p1 in ((1, 0), (0, 1), (1, 1), (2, 0), (0, 2), (2, 2)):
            Pm = pauli_mat_q8_lsb(2, p1)
            conj_d = expand_pauli_dict_q8(mat_mul_dense(mat_mul_dense(G_m, Pm, True), G_m, True), 2)
            check(len(conj_d) == 1, f"c07_{lbl_g}_clifford_{p1}")

    # 2. Pure-rational 3-qubit NON-CLIFFORD XToffoli
    qtr = Q8(Fraction(1, 4))
    TOFF_012 = build_mat_from_pauli_terms_lsb(3, [
        (0, 0, qtr * 3), (0, 1, qtr), (0, 2, qtr), (0, 3, -qtr),
        (4, 0, qtr), (4, 1, -qtr), (4, 2, -qtr), (4, 3, qtr),
    ])
    XTOFF_012 = build_mat_from_pauli_terms_lsb(3, [
        (0, 0, qtr * 3), (1, 0, qtr), (2, 0, qtr), (3, 0, -qtr),
        (4, 0, qtr), (5, 0, -qtr), (6, 0, -qtr), (7, 0, qtr),
    ])
    H01_3 = build_mat_from_pauli_terms_lsb(3, [
        (3, 0, Q8_HALF), (1, 2, Q8_HALF), (2, 1, Q8_HALF), (0, 3, Q8_HALF),
    ])
    check(mat_mul_dense(mat_mul_dense(H01_3, TOFF_012, True), H01_3, True) == XTOFF_012, "c07_xtoff_h2_conj_exact")
    for r in range(8):
        for c in range(8):
            check(XTOFF_012[r][c].is_real_rational(), f"c07_xtoff_pure_Q_{r}_{c}")
    check(mat_dagger(XTOFF_012, True) == XTOFF_012, "c07_xtoff_hermitian")
    check(mat_mul_dense(XTOFF_012, XTOFF_012, True) == I8, "c07_xtoff_involutory_unitary")
    Z2_3 = pauli_mat_q8_lsb(3, (0, 4))
    z2_conj = expand_pauli_dict_q8(mat_mul_dense(mat_mul_dense(XTOFF_012, Z2_3, True), XTOFF_012, True), 3)
    check(len(z2_conj) == 4, "c07_xtoff_genuinely_non_clifford_4_terms")
    xtoff_paulis = expand_pauli_dict_q8(XTOFF_012, 3)
    check(max(pauli_weight(xm, zm) for xm, zm in xtoff_paulis) == 3, "c07_xtoff_max_pauli_wt_3")

    # 3. Exact 16x16 intertwining for both b_v = 0 and folded b_v = 1
    W4 = build_mat_from_pauli_terms_lsb(4, [
        (0, 0, qtr * 3), (0, 2, qtr), (0, 4, qtr), (0, 6, -qtr),
        (1, 0, qtr), (1, 2, -qtr), (1, 4, -qtr), (1, 6, qtr),
    ])
    C4 = build_mat_from_pauli_terms_lsb(4, [
        (0, 0, Q8_HALF), (0, 1, Q8_HALF), (8, 0, Q8_HALF), (8, 1, -Q8_HALF),
    ])
    C4_b1 = build_mat_from_pauli_terms_lsb(4, [
        (8, 0, Q8_HALF), (8, 1, Q8_HALF), (0, 0, Q8_HALF), (0, 1, -Q8_HALF),
    ])
    F4 = build_mat_from_pauli_terms_lsb(4, [
        (0, 0, qtr * 3), (0, 2, qtr), (0, 4, qtr), (0, 6, -qtr),
        (8, 0, qtr), (8, 2, -qtr), (8, 4, -qtr), (8, 6, qtr),
    ])
    W_mid_b0 = mat_mul_dense(mat_mul_dense(C4, W4, True), C4, True)
    W_mid_b1 = mat_mul_dense(mat_mul_dense(C4_b1, W4, True), C4_b1, True)
    FW4 = mat_mul_dense(F4, W4, True)
    check(W_mid_b0 == FW4 and W_mid_b1 == FW4, "c07_wmid_eq_FW_both_b0_and_b1")
    check(mat_mul_dense(mat_mul_dense(FW4, C4, True), W4, True) == C4, "c07_intertwine_C_b0")
    check(mat_mul_dense(mat_mul_dense(FW4, C4_b1, True), W4, True) == C4_b1, "c07_intertwine_C_b1")
    check(mat_mul_dense(mat_mul_dense(W4, F4, True), FW4, True) == I16, "c07_intertwine_F_to_I")
    check(mat_mul_dense(W4, F4, True) == FW4, "c07_W_commutes_with_F")

    # 4. Standard-|0^11>-input simulation of C_Tseitin^{2stage}(K_4, [1,0,0,0]) & dense 96x96 FK ground-energy check
    k4_edges = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
    k4_inc = [[ei for ei, (u, v) in enumerate(k4_edges) if u == vert or v == vert] for vert in range(4)]
    st11 = [Q8_ONE] + [Q8_ZERO] * ((1 << 11) - 1)
    for v in range(4):
        qv = 6 + v
        for j, ei in enumerate(k4_inc[v]):
            st11 = sv_apply_xcnot_lsb(st11, 11, ei, qv, flip_x=(v == 0 and j == 1))
    for v in range(4):
        st11 = sv_apply_cnot_lsb(st11, 11, 6 + v, 10)
    check(sv_expect_zq_lsb(st11, 11, 10) == Q8_MONE, "c07_k4_2stage_std_input_beta_neg1")

    def gate_mat_4q(kind, qs):
        if kind == "XCNOT":
            be, bv = 1 << qs[0], 1 << qs[1]
            return build_mat_from_pauli_terms_lsb(4, [
                (0, 0, Q8_HALF), (be, 0, Q8_HALF), (bv, 0, Q8_HALF), (be | bv, 0, -Q8_HALF),
            ])
        if kind == "XCNOT_B1":
            be, bv = 1 << qs[0], 1 << qs[1]
            return build_mat_from_pauli_terms_lsb(4, [
                (bv, 0, Q8_HALF), (be | bv, 0, Q8_HALF), (0, 0, Q8_HALF), (be, 0, -Q8_HALF),
            ])
        bc, bt = 1 << qs[0], 1 << qs[1]
        return build_mat_from_pauli_terms_lsb(4, [
            (0, 0, Q8_HALF), (0, bc, Q8_HALF), (bt, 0, Q8_HALF), (bt, bc, -Q8_HALF),
        ])

    g4_spec = (
        ("XCNOT", (0, 2)),
        ("XCNOT_B1", (1, 2)),
        ("XCNOT", (0, 3)),
        ("XCNOT", (1, 3)),
        ("CNOT", (3, 2)),
    )
    g4_mats = [[[v.a for v in row] for row in gate_mat_4q(k, q)] for k, q in g4_spec]
    st4_t = [Q8_ONE] + [Q8_ZERO] * 15
    st4_t = sv_apply_xcnot_lsb(st4_t, 4, 0, 2, flip_x=False)
    st4_t = sv_apply_xcnot_lsb(st4_t, 4, 1, 2, flip_x=True)
    st4_t = sv_apply_xcnot_lsb(st4_t, 4, 0, 3, flip_x=False)
    st4_t = sv_apply_xcnot_lsb(st4_t, 4, 1, 3, flip_x=False)
    st4_t = sv_apply_cnot_lsb(st4_t, 4, 3, 2)
    check(sv_expect_zq_lsb(st4_t, 4, 2) == Q8_MONE, "c07_4q_2stage_dense_beta_neg1")

    dim4 = 16
    L4 = 5
    tot4 = dim4 * (L4 + 1)
    H4 = [[Fraction(0)] * tot4 for _ in range(tot4)]
    for x in range(dim4):
        wt = x.bit_count()
        if wt:
            H4[x][x] = H4[x][x] + Fraction(wt)
    base_L4 = L4 * dim4
    for x in range(dim4):
        if x & (1 << 2):
            H4[base_L4 + x][base_L4 + x] = H4[base_L4 + x][base_L4 + x] + Fraction(1)
    for t_i in range(1, L4 + 1):
        U_i = g4_mats[t_i - 1]
        bt_i = t_i * dim4
        bp_i = (t_i - 1) * dim4
        for x in range(dim4):
            H4[bt_i + x][bt_i + x] = H4[bt_i + x][bt_i + x] + Fraction(1, 2)
            H4[bp_i + x][bp_i + x] = H4[bp_i + x][bp_i + x] + Fraction(1, 2)
        for r in range(dim4):
            for c in range(dim4):
                v_u = U_i[r][c]
                if v_u != 0:
                    H4[bt_i + r][bp_i + c] = H4[bt_i + r][bp_i + c] - v_u * Fraction(1, 2)
                    H4[bp_i + c][bt_i + r] = H4[bp_i + c][bt_i + r] - v_u * Fraction(1, 2)
    lam4 = Fraction(1, (L4 + 1) * (L4 + 1))
    for i in range(tot4):
        H4[i][i] = H4[i][i] - lam4
    ok_h4, rk_h4, _ = certify_psd_ldlt(H4, strict=True, label="c07_4q_dense_fk_gap")
    check(ok_h4 and tot4 == 96 and rk_h4 == 96, "c07_4q_dense_fk_96x96_rank96_strict_pd")

    # 5. 8-qubit 2-stage non-Clifford Toffoli-Tseitin: beta=-1, 2^{-M_2}=11/32, 8/8 -> |CCZ>, & 2^m upper-bound decomp
    st8_mid = [Q8_ONE] + [Q8_ZERO] * 255
    st8_mid = sv_apply_xcnot_lsb(st8_mid, 8, 0, 6, flip_x=True)
    st8_mid = sv_apply_xtoffoli_lsb(st8_mid, 8, 1, 2, 6)
    st8_mid = sv_apply_xcnot_lsb(st8_mid, 8, 3, 6, flip_x=False)
    st8_mid = sv_apply_xtoffoli_lsb(st8_mid, 8, 4, 5, 6)
    st8_mid = sv_apply_xcnot_lsb(st8_mid, 8, 0, 7, flip_x=False)
    st8_mid = sv_apply_xtoffoli_lsb(st8_mid, 8, 1, 2, 7)
    st8_mid = sv_apply_xcnot_lsb(st8_mid, 8, 3, 7, flip_x=False)
    st8_mid = sv_apply_xtoffoli_lsb(st8_mid, 8, 4, 5, 7)
    st8_end = sv_apply_cnot_lsb(st8_mid, 8, 7, 6)
    check(sv_expect_zq_lsb(st8_end, 8, 6) == Q8_MONE, "c07_nl_2stage_8q_std_input_beta_neg1")

    st4 = [Q8_ONE] + [Q8_ZERO] * 15
    st4 = sv_apply_xcnot_lsb(st4, 4, 0, 3, flip_x=False)
    st4 = sv_apply_xtoffoli_lsb(st4, 4, 1, 2, 3)
    inv_m2 = sv_stabilizer_renyi2_inv(st4, 4)
    check(inv_m2 == Q8(Fraction(11, 32)), "c07_nl_2stage_single_edge_magic_11_32")

    st8_rot = list(st8_mid)
    for q_e in range(6):
        st8_rot = sv_apply_1q_lsb(st8_rot, 8, q_e, H_Q8)
    st8_vh = sv_apply_1q_lsb(sv_apply_1q_lsb(st8_rot, 8, 6, H_Q8), 8, 7, H_Q8)
    st8_vh_recon = [Q8_ZERO] * 256
    for y_bits in range(4):
        y0 = y_bits & 1
        y1 = (y_bits >> 1) & 1
        par_e = y0 ^ y1
        sgn_y = Q8_MONE if y0 else Q8_ONE
        term_y = [Q8_ZERO] * 256
        for e_bits in range(64):
            ph_bit = 0
            if par_e:
                a0, b0, c0 = (e_bits >> 0) & 1, (e_bits >> 1) & 1, (e_bits >> 2) & 1
                a1, b1, c1 = (e_bits >> 3) & 1, (e_bits >> 4) & 1, (e_bits >> 5) & 1
                ph_bit = (a0 ^ (b0 & c0) ^ a1 ^ (b1 & c1)) & 1
            term_y[e_bits | (y_bits << 6)] = Q8(Fraction(-1 if ph_bit else 1, 8))
        for idx_s in range(256):
            st8_vh_recon[idx_s] = st8_vh_recon[idx_s] + sgn_y * Q8_HALF * term_y[idx_s]
    check(st8_vh_recon == st8_vh, "c07_nl_vertex_hadamard_2m_stabilizer_decomp_exact")

    ref_5q = [Q8_ONE] + [Q8_ZERO] * 31
    for q_h in (0, 1, 2, 3):
        ref_5q = sv_apply_1q_lsb(ref_5q, 5, q_h, H_Q8)
    ref_5q = sv_apply_ccz_lsb(ref_5q, 5, 1, 2, 3)

    p_tot = Q8_ZERO
    for r_bits in range(8):
        xA1 = (r_bits >> 0) & 1
        xB1 = (r_bits >> 1) & 1
        xC1 = (r_bits >> 2) & 1
        q_e1 = xA1 ^ (xB1 & xC1)
        br5 = [Q8_ZERO] * 32
        for lo3 in range(8):
            for hi2 in range(4):
                br5[lo3 | (hi2 << 3)] = st8_rot[lo3 | (r_bits << 3) | (hi2 << 6)]
        pr = Q8_ZERO
        for amp in br5:
            pr = pr + amp.conj() * amp
        check(pr == Q8(Fraction(1, 8)), f"c07_nl_meas_prob_1_8_r{r_bits}")
        p_tot = p_tot + pr
        st5 = [amp * (Q8_SQRT2 * 2) for amp in br5]
        if 1 ^ q_e1:
            st5 = sv_apply_1q_lsb(st5, 5, 3, X_Q8)
        if 0 ^ q_e1:
            st5 = sv_apply_1q_lsb(st5, 5, 4, X_Q8)
        st5 = sv_apply_cnot_lsb(st5, 5, 3, 4)
        st5 = sv_apply_cnot_lsb(st5, 5, 0, 3)
        st5 = sv_apply_1q_lsb(st5, 5, 3, H_Q8)
        check(st5 == ref_5q, f"c07_nl_component_clifford_to_ccz_r{r_bits}")
    check(p_tot == Q8_ONE, "c07_nl_meas_probs_sum_1")

    # 6. Exhaustive combinatorial + spectral LDL^T + connected-subgraph DFS graph expansion certification
    mb_k4, _, mu_k4 = exact_comb_min_bdry(*k4_graph(), vertex_transitive=False)
    check(mb_k4[1:] == [3, 4] and mu_k4 == 4, "c07_k4_mu_4")

    mb_k33, h_k33, mu_k33 = exact_comb_min_bdry(*k33_graph(), vertex_transitive=False)
    check(mb_k33[1:] == [3, 4, 5] and h_k33 == Fraction(5, 3) and mu_k33 == 4, "c07_k33_mu_4")

    mb_p10, h_p10, mu_p10 = exact_comb_min_bdry(*petersen_graph(), vertex_transitive=False)
    check(mb_p10[1:] == [3, 4, 5, 6, 5] and h_p10 == Fraction(1) and mu_p10 == 5, "c07_p10_mu_5")

    mb_h14, h_h14, mu_h14 = exact_comb_min_bdry(*heawood_graph(), vertex_transitive=False)
    check(mb_h14[1:] == [3, 4, 5, 6, 7, 6, 7] and h_h14 == Fraction(1) and mu_h14 == 6, "c07_h14_mu_6")

    mb_k55, _, mu_k55 = exact_comb_min_bdry(*k55_graph(), vertex_transitive=False)
    check(mb_k55[1:] == [5, 8, 11, 12, 13] and mu_k55 == 11, "c07_k55_mu_11")

    mb_p13, _, mu_p13 = exact_comb_min_bdry(*paley_graph(13), vertex_transitive=True)
    check(mb_p13[1:] == [6, 10, 12, 14, 16, 16] and mu_p13 == 14, "c07_p13_mu_14")

    mb_p17, _, mu_p17 = exact_comb_min_bdry(*paley_graph(17), vertex_transitive=True)
    check(mb_p17[1:] == [8, 14, 18, 22, 24, 26, 28, 28] and mu_p17 == 24, "c07_p17_mu_24")

    p17_m, p17_e = paley_graph(17)
    spec_lb_p17, spec_rk_p17 = certify_spectral_cheeger(p17_m, p17_e, Fraction(32, 5), "c07_p17_spectral")
    check(
        p17_m == 17 and spec_lb_p17 == 23 and spec_lb_p17 <= mu_p17 and spec_rk_p17 == 16,
        "c07_p17_spectral_lb23_17x17_rank16",
    )

    h14_m, h14_e = heawood_graph()
    h14_aut1 = [(i + 2) % 14 for i in range(14)]
    h14_aut2 = [(1 - i) % 14 for i in range(14)]
    _, _, h14_dfs_all_lb, _ = certify_connected_cut_bound(
        h14_m, h14_e, orbit_roots=(0,), aut_perms=(h14_aut1, h14_aut2), max_sz=7, cut_thresh=21,
    )
    check(h14_dfs_all_lb[1:] == mb_h14[1:], "c07_conn_dfs_matches_bruteforce_heawood")

    g24_m, g24_e = mcgee_graph()
    g24_aut1 = [(i + 3) % 24 for i in range(24)]
    g24_aut2 = [(-i) % 24 for i in range(24)]
    for sz_p in range(1, 7):
        check(3 * sz_p <= 6 + 3 * (12 - sz_p), f"c07_mcgee_no_prune_sz{sz_p}")
    g24_conn_obs, g24_conn_lb, g24_all_lb, g24_vis = certify_connected_cut_bound(
        g24_m, g24_e, orbit_roots=(0, 1), aut_perms=(g24_aut1, g24_aut2), max_sz=12, cut_thresh=6,
    )
    check(g24_conn_obs[1:7] == [3, 4, 5, 6, 7, 8], "c07_mcgee_girth7_prefix_exact")
    check(g24_conn_lb[7:13] == [7, 7, 7, 7, 7, 7], "c07_mcgee_conn_lb_ge_7")
    mu_g24 = min(g24_all_lb[7:13])
    check(mu_g24 == 7 and g24_conn_obs[7] == 7, "c07_mcgee_mu_7_certified")

    return {
        "dense_4q_fk_96x96_rank": rk_h4,
        "single_edge_inv_m2": str(inv_m2.a),
        "vertex_hadamard_2m_decomp": True,
        "mu": {
            "K4": mu_k4, "K33": mu_k33, "P10": mu_p10, "H14": mu_h14,
            "McGee24": mu_g24, "K55": mu_k55, "P13": mu_p13, "P17": mu_p17,
        },
        "mcgee_dfs_nodes": g24_vis,
        "p17_spectral_lb": spec_lb_p17,
    }


# ============================================================================
# Check 08: Theorems 7 & 8 — Exact-Clock Feynman-Kitaev ncSoS (`Model II-A`)
# Lower Bounds on Non-Mirror Pure-Clifford & Non-Clifford Toffoli-Tseitin
# ============================================================================

class ExactClockFKTseitinModel:
    """Exact rational evaluator for the X-basis block-rank-1 Exact-Clock FK pseudo-expectation
    on C_Tseitin^{2stage}(G, b) (worked in the H^{x E}-rotated basis, 1-qubit-unitarily
    equivalent to standard |0^n> input with XCNOT_{e->v} gates, preserving Pauli weight).
    """

    def __init__(self, m, edges, b_vec, s_min, pad_nl=False):
        self.m = m
        self.edges = list(edges)
        self.E = len(edges)
        self.n = self.E + m + 1
        self.q_out = self.E + m
        self.b = list(b_vec)
        check(len(self.b) == m and (sum(self.b) & 1) == 1, "c08_odd_charge_vec")
        self.b_mask = 0
        for v, bv in enumerate(self.b):
            if bv:
                self.b_mask |= (1 << v)
        self.all_V_mask = (1 << m) - 1
        self.s_min = s_min

        self.inc = [[] for _ in range(m)]
        seen_e = set()
        for ei, (u, v) in enumerate(edges):
            check(0 <= u < m and 0 <= v < m and u != v, f"c08_simple_loopless_e{ei}")
            key_e = (u, v) if u < v else (v, u)
            check(key_e not in seen_e, f"c08_simple_no_parallel_e{ei}")
            seen_e.add(key_e)
            self.inc[u].append(ei)
            self.inc[v].append(ei)
        self.k_reg = len(self.inc[0])
        for v in range(m):
            check(len(self.inc[v]) == self.k_reg, f"c08_kreg_v{v}")
        self.j_star = (self.k_reg - 1) // 2
        self.r_max = self.k_reg // 2

        self.gates = []
        self.mid_ev = [None]
        cur_M = [0] * (m + 1)
        cur_A = [0] * (m + 1)
        self.M_rows = [list(cur_M)]
        self.A_rows = [list(cur_A)]

        for v in range(m):
            for j, ei in enumerate(self.inc[v]):
                fold_x = (j == self.j_star) and (self.b[v] == 1)
                self.gates.append(("XCNOT_B1" if fold_x else "CNOT", (ei, self.E + v)))
                cur_M[v] ^= (1 << ei)
                if j == self.j_star:
                    cur_A[v] |= (1 << v)
                self.M_rows.append(list(cur_M))
                self.A_rows.append(list(cur_A))
                self.mid_ev.append((ei, v) if pad_nl else None)
                if pad_nl:
                    self.gates.append(("I", (ei, self.E + v)))
                    self.M_rows.append(list(cur_M))
                    self.A_rows.append(list(cur_A))
                    self.mid_ev.append(None)

        self.t_stageA = len(self.gates)
        for v in range(m):
            self.gates.append(("CNOT", (self.E + v, self.q_out)))
            cur_M[m] ^= cur_M[v]
            cur_A[m] ^= (1 << v)
            self.M_rows.append(list(cur_M))
            self.A_rows.append(list(cur_A))
            self.mid_ev.append(None)

        self.L = len(self.gates)
        self.inv_Lp1 = Fraction(1, self.L + 1)
        self._rref_cache = {}
        self._unshifted_ref_cache = {}

        vert_bdry = [0] * m
        for v in range(m):
            bm = 0
            for ei in self.inc[v]:
                bm |= (1 << ei)
            vert_bdry[v] = bm

        def edge_bdry(v_mask):
            out_b = 0
            tmp_v = v_mask
            while tmp_v:
                lsb_v = tmp_v & -tmp_v
                out_b ^= vert_bdry[lsb_v.bit_length() - 1]
                tmp_v ^= lsb_v
            return out_b

        for t_chk in range(self.L + 1):
            nz_res_coords = 0
            for r_chk in range(m + 1):
                res_e = self.M_rows[t_chk][r_chk] ^ edge_bdry(self.A_rows[t_chk][r_chk])
                if res_e != 0:
                    nz_res_coords += 1
                    check(res_e.bit_count() <= self.r_max, f"c08_res_wt_le_rmax_t{t_chk}_r{r_chk}")
            check(nz_res_coords <= 1, f"c08_at_most_one_mid_coord_t{t_chk}")

    def chi(self, D_mask):
        w = D_mask.bit_count()
        if w <= self.s_min:
            return -1 if ((D_mask & self.b_mask).bit_count() & 1) else 1
        comp = D_mask ^ self.all_V_mask
        if comp.bit_count() <= self.s_min:
            return -1 if ((comp & self.b_mask).bit_count() & 1) else 1
        return None

    def apply_MT(self, t, z_vec):
        rows = self.M_rows[t]
        out = 0
        tmp = z_vec
        while tmp:
            lsb = tmp & -tmp
            out ^= rows[lsb.bit_length() - 1]
            tmp ^= lsb
        return out

    def apply_M(self, t, a_e):
        rows = self.M_rows[t]
        out = 0
        for r, row_mask in enumerate(rows):
            if (row_mask & a_e).bit_count() & 1:
                out |= (1 << r)
        return out

    def apply_A(self, t, z_vec):
        rows = self.A_rows[t]
        out = 0
        tmp = z_vec
        while tmp:
            lsb = tmp & -tmp
            out ^= rows[lsb.bit_length() - 1]
            tmp ^= lsb
        return out

    def get_diff_rref(self, t, u):
        key = (t, u) if t <= u else (u, t)
        if key in self._rref_cache:
            return self._rref_cache[key]
        m1 = self.m + 1
        E = self.E
        Mt = self.M_rows[t]
        Mu = self.M_rows[u]
        rows = []
        for ei in range(E):
            rm = 0
            ebit = 1 << ei
            for r in range(m1):
                if (Mt[r] ^ Mu[r]) & ebit:
                    rm |= (1 << r)
            rows.append([rm, ebit])

        piv_cols = []
        r_idx = 0
        for col in range(m1):
            cbit = 1 << col
            found = -1
            for i in range(r_idx, E):
                if rows[i][0] & cbit:
                    found = i
                    break
            if found == -1:
                continue
            rows[r_idx], rows[found] = rows[found], rows[r_idx]
            pr_m, pr_t = rows[r_idx]
            for i in range(E):
                if i != r_idx and (rows[i][0] & cbit):
                    rows[i][0] ^= pr_m
                    rows[i][1] ^= pr_t
            piv_cols.append(col)
            r_idx += 1

        piv_rows = [(rows[i][0], rows[i][1]) for i in range(len(piv_cols))]
        zero_checks = [rows[i][1] for i in range(r_idx, E)]
        piv_set = frozenset(piv_cols)
        free_cols = [c for c in range(m1) if c not in piv_set]
        ker_basis = []
        for fc in free_cols:
            kv = 1 << fc
            for pi, pcol in enumerate(piv_cols):
                if (piv_rows[pi][0] >> fc) & 1:
                    kv |= (1 << pcol)
            ker_basis.append(kv)

        res = (piv_cols, piv_rows, zero_checks, ker_basis)
        self._rref_cache[key] = res
        return res

    def eval_E(self, t, u, xm, zm):
        """Fast shifted evaluator over affine coset z0 + ker(M_t^T ^ M_u^T).
        Valid because for every k in ker(M_t^T ^ M_u^T), |bdry(A_t(k) ^ A_u(k))|
        = |r_t(k) ^ r_u(k)| <= 2*floor(k/2) < mu(G, s_min), placing A_t(k) ^ A_u(k)
        in the admissible band where chi is multiplicative. Hence the summand factor
        on k is a {+1,-1}-valued character of the F_2-subspace ker, summing to 0 iff
        nontrivial on some basis vector and to |ker| times its value at z0 otherwise.
        """
        ph0 = (xm & zm).bit_count() & 3
        e_mask = (1 << self.E) - 1
        aE = xm & e_mask
        cE = zm & e_mask
        aV = xm >> self.E
        cV = zm >> self.E

        rhs = cE ^ self.apply_MT(u, cV)
        piv_cols, piv_rows, zero_checks, ker_basis = self.get_diff_rref(t, u)

        for zc in zero_checks:
            if (zc & rhs).bit_count() & 1:
                return (Fraction(0), Fraction(0))

        z0 = 0
        for pi, pcol in enumerate(piv_cols):
            if (piv_rows[pi][1] & rhs).bit_count() & 1:
                z0 |= (1 << pcol)

        D0 = self.apply_A(t, z0) ^ self.apply_A(u, z0 ^ cV)
        chi0 = self.chi(D0)
        check(chi0 is not None, f"c08_D0_in_band_t{t}_u{u}")

        for kv in ker_basis:
            Dk = self.apply_A(t, kv) ^ self.apply_A(u, kv)
            chik = self.chi(Dk)
            check(chik is not None, f"c08_Dk_in_band_t{t}_u{u}")
            bit_chi = 1 if chik == -1 else 0
            bit_lin = ((self.apply_MT(t, kv) & aE).bit_count() ^ (kv & aV).bit_count()) & 1
            if bit_chi ^ bit_lin:
                return (Fraction(0), Fraction(0))

        bit_z0 = ((self.apply_MT(t, z0) & aE).bit_count() ^ (z0 & aV).bit_count()) & 1
        sgn = chi0 * (-1 if bit_z0 else 1)
        shift = (self.m + 1) - len(ker_basis)
        mag = Fraction(sgn, (1 << shift) * (self.L + 1))
        return mul_pair_by_i_pow((mag, Fraction(0)), ph0)

    def eval_E_bruteforce_z(self, t, u, xm, zm):
        ph0 = (xm & zm).bit_count() & 3
        e_mask = (1 << self.E) - 1
        aE = xm & e_mask
        cE = zm & e_mask
        aV = xm >> self.E
        cV = zm >> self.E
        acc = 0
        for zp in range(1 << (self.m + 1)):
            mt_z = self.apply_MT(t, zp)
            mu_zc = self.apply_MT(u, zp ^ cV)
            if (mt_z ^ mu_zc) == cE:
                D = self.apply_A(t, zp) ^ self.apply_A(u, zp ^ cV)
                ch = self.chi(D)
                check(ch is not None, "c08_bf_in_band")
                bit = ((mt_z & aE).bit_count() ^ (zp & aV).bit_count()) & 1
                acc += ch * (-1 if bit else 1)
        mag = Fraction(acc, (1 << (self.m + 1)) * (self.L + 1))
        return mul_pair_by_i_pow((mag, Fraction(0)), ph0)

    def _get_unshifted_ref(self, t, u):
        key = (t, u) if t <= u else (u, t)
        if key in self._unshifted_ref_cache:
            return self._unshifted_ref_cache[key]
        m1 = self.m + 1
        E = self.E
        Mt = self.M_rows[t]
        Mu = self.M_rows[u]
        rows = []
        for ei in range(E):
            rm = 0
            ebit = 1 << ei
            for r in range(m1):
                if (Mt[r] ^ Mu[r]) & ebit:
                    rm |= (1 << r)
            rows.append([rm, ebit])

        piv_cols = []
        r_idx = 0
        for col in range(m1):
            cbit = 1 << col
            found = -1
            for i in range(r_idx, E):
                if rows[i][0] & cbit:
                    found = i
                    break
            if found == -1:
                continue
            rows[r_idx], rows[found] = rows[found], rows[r_idx]
            pr_m, pr_t = rows[r_idx]
            for i in range(r_idx + 1, E):
                if rows[i][0] & cbit:
                    rows[i][0] ^= pr_m
                    rows[i][1] ^= pr_t
            piv_cols.append(col)
            r_idx += 1

        ech_rows = [(rows[i][0], rows[i][1]) for i in range(r_idx)]
        zero_checks = [rows[i][1] for i in range(r_idx, E)]
        piv_set = frozenset(piv_cols)
        ker_basis = []
        for fc in range(m1):
            if fc in piv_set:
                continue
            kv = 1 << fc
            for pi in range(r_idx - 1, -1, -1):
                pcol = piv_cols[pi]
                if (ech_rows[pi][0] & kv).bit_count() & 1:
                    kv |= (1 << pcol)
            check(self.apply_MT(t, kv) == self.apply_MT(u, kv), f"c08_unshifted_ker_t{t}_u{u}")
            ker_basis.append(kv)

        res = (piv_cols, ech_rows, zero_checks, ker_basis)
        self._unshifted_ref_cache[key] = res
        return res

    def eval_unshifted_pair(self, t, op1, u, op2):
        x1, z1 = op1
        x2, z2 = op2
        ph1 = (x1 & z1).bit_count() & 3
        ph2 = (x2 & z2).bit_count() & 3
        e_mask = (1 << self.E) - 1
        aE1, cE1 = x1 & e_mask, z1 & e_mask
        aV1, cV1 = x1 >> self.E, z1 >> self.E
        aE2, cE2 = x2 & e_mask, z2 & e_mask
        aV2, cV2 = x2 >> self.E, z2 >> self.E

        rhs = (cE1 ^ self.apply_MT(t, cV1)) ^ (cE2 ^ self.apply_MT(u, cV2))
        piv_cols, ech_rows, zero_checks, ker_basis = self._get_unshifted_ref(t, u)
        for zc in zero_checks:
            if (zc & rhs).bit_count() & 1:
                return (Fraction(0), Fraction(0))

        z_part = 0
        for pi in range(len(piv_cols) - 1, -1, -1):
            pcol = piv_cols[pi]
            rm, tmask = ech_rows[pi]
            rhs_bit = (tmask & rhs).bit_count() & 1
            above_bit = (rm & z_part).bit_count() & 1
            if rhs_bit ^ above_bit:
                z_part |= (1 << pcol)
        check(
            (self.apply_MT(t, z_part) ^ self.apply_MT(u, z_part)) == rhs,
            f"c08_unshifted_zpart_t{t}_u{u}",
        )

        m1_vec = self.apply_M(t, aE1)
        m2_vec = self.apply_M(u, aE2)
        p_const1 = ((cV1 & m1_vec).bit_count() ^ (cE1 & aE1).bit_count()) & 1
        p_const2 = ((cV2 & m2_vec).bit_count() ^ (cE2 & aE2).bit_count()) & 1
        lin_diff = (m1_vec ^ aV1) ^ (m2_vec ^ aV2)

        D_part = self.apply_A(t, z_part ^ cV1) ^ self.apply_A(u, z_part ^ cV2)
        chi_part = self.chi(D_part)
        check(chi_part is not None, f"c08_unshifted_Dpart_t{t}_u{u}")

        for kv in ker_basis:
            Dk = self.apply_A(t, kv) ^ self.apply_A(u, kv)
            chik = self.chi(Dk)
            check(chik is not None, f"c08_unshifted_Dk_t{t}_u{u}")
            bit_chi = 1 if chik == -1 else 0
            bit_lin = (kv & lin_diff).bit_count() & 1
            if bit_chi ^ bit_lin:
                return (Fraction(0), Fraction(0))

        z_bit = (z_part & lin_diff).bit_count() & 1
        sgn = chi_part * (-1 if (p_const1 ^ p_const2 ^ z_bit) else 1)
        shift = (self.m + 1) - len(ker_basis)
        mag = Fraction(sgn, (1 << shift) * (self.L + 1))
        return mul_pair_by_i_pow((mag, Fraction(0)), (ph2 - ph1) & 3)

    def verify_hamiltonian_zero(self, tag):
        norm = Fraction(0)
        for t in range(self.L + 1):
            r, im = self.eval_E(t, t, 0, 0)
            check(r == self.inv_Lp1 and im == 0, f"{tag}_norm_t{t}")
            norm = norm + r
        check(norm == Fraction(1), f"{tag}_norm_sum_1")

        for ei in range(self.E):
            r, im = self.eval_E(0, 0, 1 << ei, 0)
            check(r == self.inv_Lp1 and im == 0, f"{tag}_Hin_e{ei}")
        for q in range(self.E, self.n):
            r, im = self.eval_E(0, 0, 0, 1 << q)
            check(r == self.inv_Lp1 and im == 0, f"{tag}_Hin_q{q}")

        r_out, im_out = self.eval_E(self.L, self.L, 0, 1 << self.q_out)
        check(r_out == self.inv_Lp1 and im_out == 0, f"{tag}_Hout_zero")

        for t in range(1, self.L + 1):
            kind, qs = self.gates[t - 1]
            if kind == "I":
                terms = ((0, 0, Fraction(1)),)
            elif kind == "CNOT":
                bc = 1 << qs[0]
                bt = 1 << qs[1]
                terms = (
                    (0, 0, Fraction(1, 2)), (0, bc, Fraction(1, 2)),
                    (bt, 0, Fraction(1, 2)), (bt, bc, Fraction(-1, 2)),
                )
            elif kind == "XCNOT_B1":
                bc = 1 << qs[0]
                bt = 1 << qs[1]
                terms = (
                    (bt, 0, Fraction(1, 2)), (bt, bc, Fraction(1, 2)),
                    (0, 0, Fraction(1, 2)), (0, bc, Fraction(-1, 2)),
                )
            else:
                raise RuntimeError(f"Unknown Clifford gate kind: {kind}")
            acc_r = Fraction(0)
            acc_i = Fraction(0)
            for xm, zm, c in terms:
                vr, vi = self.eval_E(t, t - 1, xm, zm)
                acc_r = acc_r + c * vr
                acc_i = acc_i + c * vi
                vr2, vi2 = self.eval_E(t - 1, t, xm, zm)
                check(vr2 == vr and vi2 == -vi, f"{tag}_Hprop_herm_t{t}")
            check(acc_r == self.inv_Lp1 and acc_i == 0, f"{tag}_Hprop_zero_t{t}")
        return self.L


def build_and_certify_thm7_psd(model, basis, max_deg, tag, prop_kernel_gates=()):
    B = len(basis)
    for t, xm, zm in basis:
        check(0 <= t <= model.L, f"{tag}_t_range")
        check(pauli_weight(xm, zm) <= max_deg, f"{tag}_deg_le_{max_deg}")

    M_re = [[Fraction(0)] * B for _ in range(B)]
    M_im = [[Fraction(0)] * B for _ in range(B)]
    prod_map = {}
    repeated_prod_checks = 0
    unshifted_matches = 0
    unshifted_rev_herm = 0
    for i in range(B):
        ti, xi, zi = basis[i]
        for j in range(i, B):
            tj, xj, zj = basis[j]
            ph, (xp, zp) = pauli_mul((xi, zi), (xj, zj))
            vr, vi = model.eval_E(ti, tj, xp, zp)
            rr, ri = mul_pair_by_i_pow((vr, vi), ph)
            ur, ui = model.eval_unshifted_pair(ti, (xi, zi), tj, (xj, zj))
            check(ur == rr and ui == ri, f"{tag}_unshifted_eq_canonical_{i}_{j}")
            unshifted_matches += 1
            if i != j:
                ur_rev, ui_rev = model.eval_unshifted_pair(tj, (xj, zj), ti, (xi, zi))
                check(ur_rev == rr and ui_rev == -ri, f"{tag}_unshifted_rev_herm_{i}_{j}")
                unshifted_rev_herm += 1
            M_re[i][j] = rr
            M_im[i][j] = ri
            M_re[j][i] = rr
            M_im[j][i] = -ri
            # Genuine factorization-independence check: compare phase-normalized
            # independently computed unshifted evaluations across repeated (t, u, P^dag Q)
            unshifted_norm = mul_pair_by_i_pow((ur, ui), (-ph) & 3)
            pkey = (ti, tj, xp, zp)
            if pkey in prod_map:
                check(prod_map[pkey] == unshifted_norm, f"{tag}_unshifted_repeated_prod_consistent_{i}_{j}")
                repeated_prod_checks += 1
            else:
                prod_map[pkey] = unshifted_norm

    R = hermitian_to_real_block(M_re, M_im)
    ok, rk, _ = certify_psd_ldlt(R, strict=False, label=f"{tag}_ldlt")
    check(ok, f"{tag}_exact_psd")

    idx_map = {item: idx for idx, item in enumerate(basis)}
    ker_verified = 0
    for t_g in prop_kernel_gates:
        kind, qs = model.gates[t_g - 1]
        if kind == "CNOT":
            bc = 1 << qs[0]
            bt = 1 << qs[1]
            u_terms = (
                (0, 0, Fraction(1, 2)), (0, bc, Fraction(1, 2)),
                (bt, 0, Fraction(1, 2)), (bt, bc, Fraction(-1, 2)),
            )
        elif kind == "XCNOT_B1":
            bc = 1 << qs[0]
            bt = 1 << qs[1]
            u_terms = (
                (bt, 0, Fraction(1, 2)), (bt, bc, Fraction(1, 2)),
                (0, 0, Fraction(1, 2)), (0, bc, Fraction(-1, 2)),
            )
        else:
            u_terms = ((0, 0, Fraction(1)),)
        vec = [Fraction(0)] * B
        vec[idx_map[(t_g, 0, 0)]] = Fraction(1)
        for xm, zm, c in u_terms:
            vec[idx_map[(t_g - 1, xm, zm)]] = vec[idx_map[(t_g - 1, xm, zm)]] - c
        for row in range(B):
            sr = Fraction(0)
            si = Fraction(0)
            for col in range(B):
                vc = vec[col]
                if vc != 0:
                    sr = sr + M_re[row][col] * vc
                    si = si + M_im[row][col] * vc
            check(sr == 0 and si == 0, f"{tag}_prop_ker_t{t_g}_row{row}")
        ker_verified += 1

    return {
        "selected_basis_size": B,
        "ldlt_dim": 2 * B,
        "ldlt_rank": rk,
        "unshifted_xbasis_matches": unshifted_matches,
        "unshifted_rev_herm": unshifted_rev_herm,
        "repeated_prod_checks": repeated_prod_checks,
        "prop_vectors_in_ker": ker_verified,
    }


def build_w3_conjugation_table_lsb():
    """Exact 64-entry Pauli conjugation table of W_e = Toffoli_{e_B, e_C -> e_A} (LSB: 0=e_A, 1=e_B, 2=e_C)."""
    qtr = Q8(Fraction(1, 4))
    W3 = build_mat_from_pauli_terms_lsb(3, [
        (0, 0, qtr * 3), (0, 2, qtr), (0, 4, qtr), (0, 6, -qtr),
        (1, 0, qtr), (1, 2, -qtr), (1, 4, -qtr), (1, 6, qtr),
    ])
    table = {}
    for x3 in range(8):
        for z3 in range(8):
            Pm = pauli_mat_q8_lsb(3, (x3, z3))
            C = mat_mul_dense(mat_mul_dense(W3, Pm, True), W3, True)
            exp_d = expand_pauli_dict_q8(C, 3)
            items = []
            for (ox, oz), cv in exp_d.items():
                check(pauli_weight(ox, oz) <= 3, "c08_w3_wt_le_3")
                check(cv.b == 0 and cv.d == 0, "c08_w3_gaussian_rat")
                check((2 * cv.a).denominator == 1 and (2 * cv.c).denominator == 1, "c08_w3_dyadic_half")
                items.append(((ox & 1, oz & 1), (ox >> 1, oz >> 1), cv.a, cv.c))
            table[(x3, z3)] = tuple(items)
    return table


class NonCliffordExactClockFKModel:
    """Exact evaluator for Theorem 8:
      E~_NL[P x |t><u|] = (E~_{cl-pad}^{(D)} x E_idle)[(V_t P V_u^dag) x |t><u|],
    with V_t = R_t W and sharp Clifford work-degree budget D = d + 1.
    """

    def __init__(self, cl_pad_model, w3_table):
        self.cl = cl_pad_model
        self.w3 = w3_table
        self.E = cl_pad_model.E
        self.m = cl_pad_model.m
        self.L = cl_pad_model.L
        self.n_nl = 3 * self.E + self.m + 1
        self.inv_Lp1 = cl_pad_model.inv_Lp1
        self.F_terms = (
            ((0, 0), 0, Fraction(3, 4)),
            ((0, 1), 0, Fraction(1, 4)),
            ((0, 2), 0, Fraction(1, 4)),
            ((0, 3), 0, Fraction(-1, 4)),
            ((0, 0), 1, Fraction(1, 4)),
            ((0, 1), 1, Fraction(-1, 4)),
            ((0, 2), 1, Fraction(-1, 4)),
            ((0, 3), 1, Fraction(1, 4)),
        )

    def op_weight(self, op):
        edge_ops, vo_xm, vo_zm = op
        w = (vo_xm | vo_zm).bit_count()
        for _, (x3, z3) in edge_ops:
            w += pauli_weight(x3, z3)
        return w

    def mul_nl_ops(self, op1, op2):
        e1, vx1, vz1 = op1
        e2, vx2, vz2 = op2
        ph_v, (vx3, vz3) = pauli_mul((vx1, vz1), (vx2, vz2))
        d1 = dict(e1)
        d2 = dict(e2)
        all_e = sorted(set(d1.keys()) | set(d2.keys()))
        ph_tot = ph_v
        e3 = []
        for ei in all_e:
            p1 = d1.get(ei, (0, 0))
            p2 = d2.get(ei, (0, 0))
            ph_e, p3 = pauli_mul(p1, p2)
            ph_tot = (ph_tot + ph_e) & 3
            if p3 != (0, 0):
                e3.append((ei, p3))
        return ph_tot, (tuple(e3), vx3, vz3)

    def _expand_W_conj(self, op):
        edge_ops, vo_xm, vo_zm = op
        terms = {(vo_xm << self.E, vo_zm << self.E, ()): (Fraction(1), Fraction(0))}
        for ei, p3 in edge_ops:
            w_items = self.w3[p3]
            new_terms = {}
            ebit = 1 << ei
            for (cx, cz, bc_t), (cr, ci) in terms.items():
                for (xA, zA), pBC, wr, wi in w_items:
                    ncx = cx | (ebit if xA else 0)
                    ncz = cz | (ebit if zA else 0)
                    nbc = bc_t + ((ei, pBC),) if pBC != (0, 0) else bc_t
                    nr = cr * wr - ci * wi
                    ni = cr * wi + ci * wr
                    key = (ncx, ncz, nbc)
                    if key in new_terms:
                        pr, pi = new_terms[key]
                        sr, si = pr + nr, pi + ni
                        if sr == 0 and si == 0:
                            new_terms.pop(key)
                        else:
                            new_terms[key] = (sr, si)
                    else:
                        if nr != 0 or ni != 0:
                            new_terms[key] = (nr, ni)
            terms = new_terms
        return terms

    def _mul_terms_by_F(self, terms, ei, v, on_left):
        vbit = 1 << (self.E + v)
        out = {}
        for (cx, cz, bc_t), (cr, ci) in terms.items():
            bc_d = dict(bc_t)
            cur_bc = bc_d.get(ei, (0, 0))
            for f_bc, f_vx, fc in self.F_terms:
                if on_left:
                    ph_bc, n_bc_p = pauli_mul(f_bc, cur_bc)
                    ph_cl, (ncx, ncz) = pauli_mul((vbit if f_vx else 0, 0), (cx, cz))
                else:
                    ph_bc, n_bc_p = pauli_mul(cur_bc, f_bc)
                    ph_cl, (ncx, ncz) = pauli_mul((cx, cz), (vbit if f_vx else 0, 0))
                nr, ni = mul_pair_by_i_pow((cr * fc, ci * fc), ph_bc + ph_cl)
                new_d = dict(bc_d)
                if n_bc_p == (0, 0):
                    new_d.pop(ei, None)
                else:
                    new_d[ei] = n_bc_p
                nbc = tuple(sorted(new_d.items()))
                key = (ncx, ncz, nbc)
                if key in out:
                    pr, pi = out[key]
                    sr, si = pr + nr, pi + ni
                    if sr == 0 and si == 0:
                        out.pop(key)
                    else:
                        out[key] = (sr, si)
                else:
                    if nr != 0 or ni != 0:
                        out[key] = (nr, ni)
        return out

    def expand_gram_B(self, t, op):
        terms = self._expand_W_conj(op)
        mid = self.cl.mid_ev[t]
        if mid is not None:
            terms = self._mul_terms_by_F(terms, mid[0], mid[1], on_left=False)
        return [(cx, cz, bc_t, cr, ci) for (cx, cz, bc_t), (cr, ci) in terms.items()]

    def eval_NL_direct(self, t, u, op):
        terms = self._expand_W_conj(op)
        mid_t = self.cl.mid_ev[t]
        if mid_t is not None:
            terms = self._mul_terms_by_F(terms, mid_t[0], mid_t[1], on_left=True)
        mid_u = self.cl.mid_ev[u]
        if mid_u is not None:
            terms = self._mul_terms_by_F(terms, mid_u[0], mid_u[1], on_left=False)
        acc_r = Fraction(0)
        acc_i = Fraction(0)
        for (cx, cz, bc_t), (cr, ci) in terms.items():
            idle_ok = True
            for _, (_, zbc) in bc_t:
                if zbc != 0:
                    idle_ok = False
                    break
            if not idle_ok:
                continue
            vr, vi = self.cl.eval_E(t, u, cx, cz)
            acc_r = acc_r + cr * vr - ci * vi
            acc_i = acc_i + cr * vi + ci * vr
        return (acc_r, acc_i)

    def bc_inner(self, bc1, bc2):
        if not bc1 and not bc2:
            return (1, 0)
        d1 = dict(bc1)
        d2 = dict(bc2)
        ph_tot = 0
        for ei in set(d1.keys()) | set(d2.keys()):
            p1 = d1.get(ei, (0, 0))
            p2 = d2.get(ei, (0, 0))
            ph, (_, z3) = pauli_mul(p1, p2)
            if z3 != 0:
                return (0, 0)
            ph_tot = (ph_tot + ph) & 3
        if ph_tot == 0:
            return (1, 0)
        if ph_tot == 1:
            return (0, 1)
        if ph_tot == 2:
            return (-1, 0)
        return (0, -1)

    def verify_all_nl_hamiltonian(self, tag):
        norm = Fraction(0)
        for t in range(self.L + 1):
            r, im = self.eval_NL_direct(t, t, ((), 0, 0))
            check(r == self.inv_Lp1 and im == 0, f"{tag}_norm_t{t}")
            norm = norm + r
        check(norm == Fraction(1), f"{tag}_norm_1")

        for ei in range(self.E):
            for bit3 in (1, 2, 4):
                r, im = self.eval_NL_direct(0, 0, (((ei, (bit3, 0)),), 0, 0))
                check(r == self.inv_Lp1 and im == 0, f"{tag}_Hin_e{ei}_b{bit3}")
        for qv in range(self.m + 1):
            r, im = self.eval_NL_direct(0, 0, ((), 0, 1 << qv))
            check(r == self.inv_Lp1 and im == 0, f"{tag}_Hin_vo{qv}")

        r_out, im_out = self.eval_NL_direct(self.L, self.L, ((), 0, 1 << self.m))
        check(r_out == self.inv_Lp1 and im_out == 0, f"{tag}_Hout_zero")

        toff_checked = 0
        cnot_checked = 0
        for t in range(1, self.L + 1):
            kind, qs = self.cl.gates[t - 1]
            if kind == "I":
                ei = qs[0]
                v = qs[1] - self.E
                vbit = 1 << v
                acc_r = Fraction(0)
                acc_i = Fraction(0)
                for (xbc, zbc), vx_bit, fc in self.F_terms:
                    eops = ((ei, (xbc << 1, zbc << 1)),) if (xbc or zbc) else ()
                    op_f = (eops, vbit if vx_bit else 0, 0)
                    vr, vi = self.eval_NL_direct(t, t - 1, op_f)
                    acc_r = acc_r + fc * vr
                    acc_i = acc_i + fc * vi
                check(acc_r == self.inv_Lp1 and acc_i == 0, f"{tag}_Hprop_TOFF_t{t}")
                toff_checked += 1
            elif kind == "CNOT":
                if qs[1] == self.cl.q_out:
                    v = qs[0] - self.E
                    bc = 1 << v
                    bt = 1 << self.m
                    terms = (
                        (((), 0, 0), Fraction(1, 2)),
                        (((), 0, bc), Fraction(1, 2)),
                        (((), bt, 0), Fraction(1, 2)),
                        (((), bt, bc), Fraction(-1, 2)),
                    )
                else:
                    ei = qs[0]
                    v = qs[1] - self.E
                    bt = 1 << v
                    terms = (
                        (((), 0, 0), Fraction(1, 2)),
                        ((((ei, (0, 1)),), 0, 0), Fraction(1, 2)),
                        (((), bt, 0), Fraction(1, 2)),
                        ((((ei, (0, 1)),), bt, 0), Fraction(-1, 2)),
                    )
                acc_r = Fraction(0)
                acc_i = Fraction(0)
                for op_c, fc in terms:
                    vr, vi = self.eval_NL_direct(t, t - 1, op_c)
                    acc_r = acc_r + fc * vr
                    acc_i = acc_i + fc * vi
                check(acc_r == self.inv_Lp1 and acc_i == 0, f"{tag}_Hprop_CNOT_t{t}")
                cnot_checked += 1
            elif kind == "XCNOT_B1":
                ei = qs[0]
                v = qs[1] - self.E
                bt = 1 << v
                terms = (
                    (((), bt, 0), Fraction(1, 2)),
                    ((((ei, (0, 1)),), bt, 0), Fraction(1, 2)),
                    (((), 0, 0), Fraction(1, 2)),
                    ((((ei, (0, 1)),), 0, 0), Fraction(-1, 2)),
                )
                acc_r = Fraction(0)
                acc_i = Fraction(0)
                for op_c, fc in terms:
                    vr, vi = self.eval_NL_direct(t, t - 1, op_c)
                    acc_r = acc_r + fc * vr
                    acc_i = acc_i + fc * vi
                check(acc_r == self.inv_Lp1 and acc_i == 0, f"{tag}_Hprop_XCNOT_B1_t{t}")
                cnot_checked += 1
        check(toff_checked + cnot_checked == self.L, f"{tag}_all_L_NL_accounted")
        return toff_checked, cnot_checked


def run_check_08_thm7_thm8_exact_clock_fk_tseitin():
    # --- Part A: Theorem 7 (Pure-Clifford Non-Mirror Tseitin in Exact-Clock FK) ---
    k33_m, k33_e = k33_graph()
    mod_k33 = ExactClockFKTseitinModel(k33_m, k33_e, [1, 0, 0, 0, 0, 0], s_min=k33_m // 4)
    mod_k33.verify_hamiltonian_zero("c08_thm7_k33_xcheck")
    bf_matches = 0
    for t in (0, 2, 5, 18, 21, 24):
        for u in (0, 2, 5, 18, 21, 24):
            for xm, zm in (
                (0, 0), (1, 0), (0, 1), (1 << 9, 0), (0, 1 << 9),
                (1 << 15, 0), (0, 1 << 15), (1 << 9, 1 << 15), (1 << 9, 1 << 9),
            ):
                check(
                    mod_k33.eval_E(t, u, xm, zm) == mod_k33.eval_E_bruteforce_z(t, u, xm, zm),
                    f"c08_k33_fast_eq_bf_{t}_{u}_{xm}_{zm}",
                )
                bf_matches += 1
    check(bf_matches == 324, "c08_k33_324_bf_matches")

    p10_m, p10_e = petersen_graph()
    mod_p10 = ExactClockFKTseitinModel(p10_m, p10_e, [1] + [0] * 9, s_min=p10_m // 4)
    p10_bf_matches = 0
    for t in (0, 2, 30, 40):
        for u in (0, 2, 30, 40):
            for xm, zm in ((0, 0), (1 << 15, 0), (0, 1 << 25)):
                check(
                    mod_p10.eval_E(t, u, xm, zm) == mod_p10.eval_E_bruteforce_z(t, u, xm, zm),
                    f"c08_p10_fast_eq_bf_{t}_{u}_{xm}_{zm}",
                )
                p10_bf_matches += 1
    check(p10_bf_matches == 48, "c08_p10_48_bf_matches")

    # K_4 majority-vote tie-break control (mu(K_4, 1) = 4 < 6 at d = 2)
    k4_m, k4_e = k4_graph()
    E_k4 = len(k4_e)
    k4_inc = [[ei for ei, (u, v) in enumerate(k4_e) if u == vert or v == vert] for vert in range(4)]
    b_k4 = [0, 1, 1, 1]
    k4_yes_sts = []
    k4_yes_sets = []
    for vs in range(4):
        by = list(b_k4)
        by[vs] ^= 1
        st_list = list(range(1 << E_k4))
        traj = [list(st_list)]
        for v in range(4):
            qv = E_k4 + v
            for j, ei in enumerate(k4_inc[v]):
                bc = 1 << ei
                bt = 1 << qv
                st_list = [(s ^ bt) if (s & bc) else s for s in st_list]
                if j == 1 and by[v]:
                    st_list = [s ^ bt for s in st_list]
                traj.append(list(st_list))
        for v in range(4):
            bc = 1 << (E_k4 + v)
            bt = 1 << (E_k4 + 4)
            st_list = [(s ^ bt) if (s & bc) else s for s in st_list]
            traj.append(list(st_list))
        k4_yes_sts.append(traj)
        k4_yes_sets.append([frozenset(b) for b in traj])
    L_k4 = 16
    inv_k4 = Fraction(1, (1 << E_k4) * (L_k4 + 1))

    def k4_maj_entry(t, u, xm, zm, prefer_larger=True):
        vals = []
        for vs in range(4):
            sl = k4_yes_sets[vs][t]
            lr = k4_yes_sts[vs][u]
            re = 0
            im = 0
            for s in lr:
                ph, s2 = apply_pauli_to_basis((xm, zm), s)
                if s2 in sl:
                    if ph == 0:
                        re += 1
                    elif ph == 1:
                        im += 1
                    elif ph == 2:
                        re -= 1
                    else:
                        im -= 1
            vals.append((Fraction(re) * inv_k4, Fraction(im) * inv_k4))
        cnts = {}
        for v in vals:
            cnts[v] = cnts.get(v, 0) + 1
        top_cnt = max(cnts.values())
        if top_cnt == 2:
            check(sorted(cnts.values()) == [2, 2], "c08_k4_genuine_22_tie")
            check(
                set(cnts.keys()) == {(Fraction(1, 136), Fraction(0)), (Fraction(-1, 136), Fraction(0))},
                "c08_k4_tie_exact_signed_pair",
            )
        top_vals = [v for v, c in cnts.items() if c == top_cnt]
        chosen = max(top_vals) if prefer_larger else min(top_vals)
        return chosen, top_cnt

    k4_basis = []
    k4_seen = set()
    for t in (0, 1, 2, 3, 12, 16):
        if (t, 0, 0) not in k4_seen:
            k4_seen.add((t, 0, 0))
            k4_basis.append((t, 0, 0))
    for v in range(4):
        e0, e1, e2 = k4_inc[v]
        qv = E_k4 + v
        for t in (0, 12, 16):
            for op in ((t, 0, (1 << qv) | (1 << e0)), (t, 0, (1 << e1) | (1 << e2))):
                if op not in k4_seen:
                    k4_seen.add(op)
                    k4_basis.append(op)
    Bk4 = len(k4_basis)
    Mk4_re = [[Fraction(0)] * Bk4 for _ in range(Bk4)]
    Mk4_im = [[Fraction(0)] * Bk4 for _ in range(Bk4)]
    Mk4_alt_re = [[Fraction(0)] * Bk4 for _ in range(Bk4)]
    Mk4_alt_im = [[Fraction(0)] * Bk4 for _ in range(Bk4)]
    vote_40 = 0
    vote_31 = 0
    vote_22 = 0
    tied_pairs = []
    for i in range(Bk4):
        ti, xi, zi = k4_basis[i]
        for j in range(i, Bk4):
            tj, xj, zj = k4_basis[j]
            ph, (xp, zp) = pauli_mul((xi, zi), (xj, zj))
            (vr, vi), top_c = k4_maj_entry(ti, tj, xp, zp, prefer_larger=True)
            if top_c == 4:
                vote_40 += 1
            elif top_c == 3:
                vote_31 += 1
            else:
                check(top_c == 2, "c08_k4_only_22_ties")
                vote_22 += 1
                tied_pairs.append((i, j))
            rr, ri = mul_pair_by_i_pow((vr, vi), ph)
            Mk4_re[i][j] = rr
            Mk4_im[i][j] = ri
            Mk4_re[j][i] = rr
            Mk4_im[j][i] = -ri
            if top_c == 2:
                (vr_alt, vi_alt), _ = k4_maj_entry(ti, tj, xp, zp, prefer_larger=False)
                rr_alt, ri_alt = mul_pair_by_i_pow((vr_alt, vi_alt), ph)
                Mk4_alt_re[i][j] = rr_alt
                Mk4_alt_im[i][j] = ri_alt
                Mk4_alt_re[j][i] = rr_alt
                Mk4_alt_im[j][i] = -ri_alt
            else:
                Mk4_alt_re[i][j] = rr
                Mk4_alt_im[i][j] = ri
                Mk4_alt_re[j][i] = rr
                Mk4_alt_im[j][i] = -ri
    check(vote_40 == 415 and vote_31 == 46 and vote_22 == 4, "c08_k4_vote_hist_415_46_4")
    check(tied_pairs == [(7, 15), (7, 17), (9, 13), (11, 13)], "c08_k4_exact_4_tied_pairs")
    ok_k4_neg, _, _ = certify_psd_ldlt(
        hermitian_to_real_block(Mk4_re, Mk4_im), strict=False, label="c08_k4_pos_tiebreak",
    )
    check(not ok_k4_neg, "c08_k4_d2_pos_tiebreak_extension_rejected")
    ok_k4_alt, rk_k4_alt, _ = certify_psd_ldlt(
        hermitian_to_real_block(Mk4_alt_re, Mk4_alt_im), strict=False, label="c08_k4_neg_tiebreak",
    )
    check(ok_k4_alt and rk_k4_alt == 32, "c08_k4_d2_neg_tiebreak_minor_psd_rank32")

    # Witness 7.1: Petersen P_10 (3-regular, d = 1)
    p10_prop = mod_p10.verify_hamiltonian_zero("c08_thm7_p10")
    check(p10_prop == 40, "c08_thm7_p10_40_Hprop_zero")
    p10_basis = []
    p10_seen = set()

    def add_p10(t, xm, zm):
        if (t, xm, zm) not in p10_seen:
            p10_seen.add((t, xm, zm))
            p10_basis.append((t, xm, zm))

    for t in (0, 1, 2, 3, 15, 29, 30, 31, 35, 40):
        add_p10(t, 0, 0)
        add_p10(t, 1 << mod_p10.E, 0)
        add_p10(t, 0, 1 << mod_p10.E)
        add_p10(t, 1 << mod_p10.q_out, 0)
        add_p10(t, 0, 1 << mod_p10.q_out)
        add_p10(t, 1 << mod_p10.q_out, 1 << mod_p10.q_out)
        add_p10(t, 1 << 0, 0)
        add_p10(t, 0, 1 << 0)
    w_p10 = build_and_certify_thm7_psd(mod_p10, p10_basis, max_deg=1, tag="c08_thm7_p10_d1")
    check(w_p10["ldlt_dim"] == 160 and w_p10["ldlt_rank"] == 84, "c08_thm7_p10_d1_dim160_rank84")

    # Witness 7.2 (Flagship 3-regular): McGee G_24 (m = 24, n = 61, L = 96, d = 2)
    g24_m, g24_e = mcgee_graph()
    mod_g24 = ExactClockFKTseitinModel(g24_m, g24_e, [1] + [0] * 23, s_min=6)
    g24_prop = mod_g24.verify_hamiltonian_zero("c08_thm7_mcgee24")
    check(g24_prop == 96, "c08_thm7_mcgee24_96_Hprop_zero")
    g24_basis = []
    g24_seen = set()

    def add_g24(t, xm, zm):
        if (t, xm, zm) not in g24_seen:
            g24_seen.add((t, xm, zm))
            g24_basis.append((t, xm, zm))

    for t in (0, 1, 2, 3, 4, 5, 6, 35, 36, 37, 70, 71, 72, 73, 74, 84, 95, 96):
        add_g24(t, 0, 0)
    g24_ker_gates = (1, 2, 3, 4, 36, 72, 73, 84, 96)
    for t_g in g24_ker_gates:
        add_g24(t_g, 0, 0)
        add_g24(t_g - 1, 0, 0)
        _, qs = mod_g24.gates[t_g - 1]
        bc = 1 << qs[0]
        bt = 1 << qs[1]
        add_g24(t_g - 1, 0, bc)
        add_g24(t_g - 1, bt, 0)
        add_g24(t_g - 1, bt, bc)
    E24 = mod_g24.E
    qout24 = mod_g24.q_out
    for v in (0, 1, 11, 23):
        e0, e1, e2 = mod_g24.inc[v]
        qv = E24 + v
        for t in (0, 72, 96):
            add_g24(t, 0, (1 << qv) | (1 << e0))
            add_g24(t, 0, (1 << e1) | (1 << e2))
            add_g24(t, 1 << qv, 0)
            add_g24(t, 1 << qv, 1 << qv)
    for t in (0, 72, 73, 84, 96):
        add_g24(t, 1 << qout24, 0)
        add_g24(t, 0, 1 << qout24)
        add_g24(t, (1 << E24) | (1 << qout24), 0)
        add_g24(t, 1 << E24, 1 << (E24 + 1))
    w_g24 = build_and_certify_thm7_psd(
        mod_g24, g24_basis, max_deg=2, tag="c08_thm7_mcgee24_d2", prop_kernel_gates=g24_ker_gates,
    )
    check(w_g24["prop_vectors_in_ker"] == len(g24_ker_gates), "c08_thm7_mcgee24_all_ker_gates_exact")
    check(w_g24["ldlt_dim"] == 224 and w_g24["ldlt_rank"] == 122, "c08_thm7_mcgee24_d2_dim224_rank122")

    # Witness 7.3: Paley P_13 (6-regular, n = 53, L = 91, d = 3)
    p13_m, p13_e = paley_graph(13)
    mod_p13 = ExactClockFKTseitinModel(p13_m, p13_e, [1] + [0] * 12, s_min=3)
    p13_prop = mod_p13.verify_hamiltonian_zero("c08_thm7_p13")
    check(p13_prop == 91, "c08_thm7_p13_91_Hprop_zero")
    p13_basis = []
    p13_seen = set()

    def add_p13(t, xm, zm):
        if (t, xm, zm) not in p13_seen:
            p13_seen.add((t, xm, zm))
            p13_basis.append((t, xm, zm))

    p13_ker_gates = (1, 3, 6, 78, 79, 91)
    for t in (0, 1, 2, 3, 6, 39, 77, 78, 79, 85, 91):
        add_p13(t, 0, 0)
    for t_g in p13_ker_gates:
        add_p13(t_g, 0, 0)
        add_p13(t_g - 1, 0, 0)
        _, qs = mod_p13.gates[t_g - 1]
        bc = 1 << qs[0]
        bt = 1 << qs[1]
        add_p13(t_g - 1, 0, bc)
        add_p13(t_g - 1, bt, 0)
        add_p13(t_g - 1, bt, bc)
    E13 = mod_p13.E
    qout13 = mod_p13.q_out
    e0, e1, e2, e3, e4, _ = mod_p13.inc[0]
    for t in (0, 3, 78, 91):
        add_p13(t, 0, (1 << E13) | (1 << e0) | (1 << e1))
        add_p13(t, 0, (1 << e2) | (1 << e3) | (1 << e4))
        add_p13(t, (1 << e0) | (1 << E13), 1 << qout13)
        add_p13(t, (1 << E13) | (1 << (E13 + 1)), 1 << qout13)
        add_p13(t, 1 << E13, 1 << E13)
    w_p13 = build_and_certify_thm7_psd(
        mod_p13, p13_basis, max_deg=3, tag="c08_thm7_p13_d3", prop_kernel_gates=p13_ker_gates,
    )
    check(w_p13["ldlt_dim"] == 102 and w_p13["ldlt_rank"] == 64, "c08_thm7_p13_d3_dim102_rank64")

    # --- Part B: Theorem 8 (Non-Clifford Toffoli-Tseitin in Exact-Clock FK) ---
    w3_table = build_w3_conjugation_table_lsb()
    check(len(w3_table) == 64, "c08_thm8_w3_table_64_entries")

    def greedy_matching(edges_list):
        used = set()
        cnt = 0
        for u, v in edges_list:
            if u not in used and v not in used:
                used.add(u)
                used.add(v)
                cnt += 1
        return cnt

    for g_name, (mg, eg), k_r in (
        ("McGee24", mcgee_graph(), 3),
        ("K55", k55_graph(), 5),
        ("Paley17", paley_graph(17), 8),
    ):
        msz = greedy_matching(eg)
        check((2 * k_r - 1) * msz >= len(eg), f"c08_thm8_matching_lb_{g_name}")

    # Witness 8.1: K_{5,5} (n_NL = 86, L_NL = 110, d = 2, D = 3)
    k55_m, k55_e = k55_graph()
    cl_k55 = ExactClockFKTseitinModel(k55_m, k55_e, [1] + [0] * 9, s_min=2, pad_nl=True)
    nl_k55 = NonCliffordExactClockFKModel(cl_k55, w3_table)
    k55_toff, k55_cnot = nl_k55.verify_all_nl_hamiltonian("c08_thm8_k55_nl")
    check(k55_toff == 50 and k55_cnot == 60, "c08_thm8_k55_all_110_nl_Hprop_zero")

    # Witness 8.2 (Flagship Non-Clifford): Paley P_17 (n_NL = 222, L_NL = 289, d = 3, D = 4)
    p17_m, p17_e = paley_graph(17)
    cl_p17 = ExactClockFKTseitinModel(p17_m, p17_e, [1] + [0] * 16, s_min=4, pad_nl=True)
    nl_p17 = NonCliffordExactClockFKModel(cl_p17, w3_table)
    p17_toff, p17_cnot = nl_p17.verify_all_nl_hamiltonian("c08_thm8_p17_nl")
    check(p17_toff == 136 and p17_cnot == 153, "c08_thm8_p17_all_289_nl_Hprop_zero")

    nl_basis = []
    nl_seen = set()

    def add_nl(t, op):
        check(nl_p17.op_weight(op) <= 3, "c08_thm8_p17_basis_wt_le_3")
        key = (t, op)
        if key not in nl_seen:
            nl_seen.add(key)
            nl_basis.append(key)

    for t in (0, 1, 2, 6, 7, 8, 272, 273, 289):
        add_nl(t, ((), 0, 0))
    e0_p17 = cl_p17.inc[0][0]
    add_nl(0, (((e0_p17, (0, 1)),), 0, 0))
    add_nl(0, ((), 1, 0))
    add_nl(0, (((e0_p17, (0, 1)),), 1, 0))
    for (xbc, zbc), vx_bit, _ in nl_p17.F_terms:
        eops = ((e0_p17, (xbc << 1, zbc << 1)),) if (xbc or zbc) else ()
        add_nl(1, (eops, 1 if vx_bit else 0, 0))
    e3_p17 = cl_p17.inc[0][3]
    add_nl(6, (((e3_p17, (0, 1)),), 0, 0))
    add_nl(6, ((), 1, 0))
    add_nl(6, (((e3_p17, (0, 1)),), 1, 0))
    qout_b = 1 << 17
    add_nl(272, ((), 0, 1))
    add_nl(272, ((), qout_b, 0))
    add_nl(272, ((), qout_b, 1))
    for t in (0, 2, 272, 289):
        add_nl(t, (((e0_p17, (2, 0)),), 0, 0))
        add_nl(t, (((e0_p17, (0, 7)),), 0, 0))
        add_nl(t, (((e0_p17, (3, 4)),), 0, 0))
        add_nl(t, ((), 0, qout_b))
        add_nl(t, ((), 1, 1))
    e1_p17 = cl_p17.inc[0][1]
    e2_p17 = cl_p17.inc[0][2]
    add_nl(1, (((e0_p17, (0, 1)), (e1_p17, (2, 0)), (e2_p17, (4, 0))), 0, 0))
    add_nl(1, (((e1_p17, (0, 1)), (e2_p17, (2, 0))), 0, 1 << 1))

    B_nl = len(nl_basis)
    expanded_B = [nl_p17.expand_gram_B(t, op) for t, op in nl_basis]
    max_cl_wt_seen = 0
    for term_list in expanded_B:
        for cx, cz, _, _, _ in term_list:
            w_cl = pauli_weight(cx, cz)
            check(w_cl <= 4, "c08_thm8_p17_gram_cl_wt_le_D4")
            if w_cl > max_cl_wt_seen:
                max_cl_wt_seen = w_cl
    check(max_cl_wt_seen == 4, "c08_thm8_p17_sharp_D4_exercised")

    M_nl_re = [[Fraction(0)] * B_nl for _ in range(B_nl)]
    M_nl_im = [[Fraction(0)] * B_nl for _ in range(B_nl)]
    has_dyadic_frac = False
    direct_xchecks = 0
    for i in range(B_nl):
        ti, op_i = nl_basis[i]
        bi_terms = expanded_B[i]
        for j in range(i, B_nl):
            tj, op_j = nl_basis[j]
            bj_terms = expanded_B[j]
            acc_r = Fraction(0)
            acc_i = Fraction(0)
            for cx1, cz1, bc1, r1, i1 in bi_terms:
                for cx2, cz2, bc2, r2, i2 in bj_terms:
                    br, bi_v = nl_p17.bc_inner(bc1, bc2)
                    if br == 0 and bi_v == 0:
                        continue
                    ph_cl, (cxp, czp) = pauli_mul((cx1, cz1), (cx2, cz2))
                    vr, vi = cl_p17.eval_E(ti, tj, cxp, czp)
                    if vr == 0 and vi == 0:
                        continue
                    vr, vi = mul_pair_by_i_pow((vr, vi), ph_cl)
                    c12_r = r1 * r2 + i1 * i2
                    c12_i = r1 * i2 - i1 * r2
                    t1_r = c12_r * br - c12_i * bi_v
                    t1_i = c12_r * bi_v + c12_i * br
                    acc_r = acc_r + t1_r * vr - t1_i * vi
                    acc_i = acc_i + t1_r * vi + t1_i * vr
            M_nl_re[i][j] = acc_r
            M_nl_im[i][j] = acc_i
            M_nl_re[j][i] = acc_r
            M_nl_im[j][i] = -acc_i
            den_r = (acc_r * (nl_p17.L + 1)).denominator
            den_i = (acc_i * (nl_p17.L + 1)).denominator
            check((den_r & (den_r - 1)) == 0 and (den_i & (den_i - 1)) == 0, f"c08_thm8_p17_dyadic_pow2_{i}_{j}")
            if den_r > 1 or den_i > 1:
                has_dyadic_frac = True

            ph_p, op_prod = nl_p17.mul_nl_ops(op_i, op_j)
            dr, di = nl_p17.eval_NL_direct(ti, tj, op_prod)
            dr, di = mul_pair_by_i_pow((dr, di), ph_p)
            check(dr == acc_r and di == acc_i, f"c08_thm8_p17_gram_eq_direct_{i}_{j}")
            direct_xchecks += 1
    check(direct_xchecks == (B_nl * (B_nl + 1)) // 2, "c08_thm8_p17_100pct_pairs_xchecked")
    check(has_dyadic_frac, "c08_thm8_p17_has_genuine_dyadic_fractional_entries")

    R_nl = hermitian_to_real_block(M_nl_re, M_nl_im)
    ok_nl, rk_nl, _ = certify_psd_ldlt(R_nl, strict=False, label="c08_thm8_p17_nl_d3_ldlt")
    check(ok_nl and 2 * B_nl == 94 and rk_nl == 54, "c08_thm8_p17_nl_d3_exact_psd_dim94_rank54")

    nl_idx = {item: idx for idx, item in enumerate(nl_basis)}

    def check_in_ker_nl(coeffs_dict, lbl):
        for row in range(B_nl):
            sr = Fraction(0)
            si = Fraction(0)
            for col, cv in coeffs_dict.items():
                sr = sr + M_nl_re[row][col] * cv
                si = si + M_nl_im[row][col] * cv
            check(sr == 0 and si == 0, f"c08_thm8_p17_ker_{lbl}_row{row}")

    v_toff = {nl_idx[(2, ((), 0, 0))]: Fraction(1)}
    for (xbc, zbc), vx_bit, fc in nl_p17.F_terms:
        eops = ((e0_p17, (xbc << 1, zbc << 1)),) if (xbc or zbc) else ()
        k_idx = nl_idx[(1, (eops, 1 if vx_bit else 0, 0))]
        v_toff[k_idx] = v_toff.get(k_idx, Fraction(0)) - fc
    check_in_ker_nl(v_toff, "3q_toffoli_prop")

    check_in_ker_nl({
        nl_idx[(1, ((), 0, 0))]: Fraction(1),
        nl_idx[(0, ((), 0, 0))]: Fraction(-1, 2),
        nl_idx[(0, (((e0_p17, (0, 1)),), 0, 0))]: Fraction(-1, 2),
        nl_idx[(0, ((), 1, 0))]: Fraction(-1, 2),
        nl_idx[(0, (((e0_p17, (0, 1)),), 1, 0))]: Fraction(1, 2),
    }, "cnot_stageA_prop")

    check_in_ker_nl({
        nl_idx[(7, ((), 0, 0))]: Fraction(1),
        nl_idx[(6, ((), 1, 0))]: Fraction(-1, 2),
        nl_idx[(6, (((e3_p17, (0, 1)),), 1, 0))]: Fraction(-1, 2),
        nl_idx[(6, ((), 0, 0))]: Fraction(-1, 2),
        nl_idx[(6, (((e3_p17, (0, 1)),), 0, 0))]: Fraction(1, 2),
    }, "xcnot_b1_folded_prop")

    check_in_ker_nl({
        nl_idx[(273, ((), 0, 0))]: Fraction(1),
        nl_idx[(272, ((), 0, 0))]: Fraction(-1, 2),
        nl_idx[(272, ((), 0, 1))]: Fraction(-1, 2),
        nl_idx[(272, ((), qout_b, 0))]: Fraction(-1, 2),
        nl_idx[(272, ((), qout_b, 1))]: Fraction(1, 2),
    }, "cnot_stageB_prop")

    check_in_ker_nl({
        nl_idx[(0, (((e0_p17, (2, 0)),), 0, 0))]: Fraction(1),
        nl_idx[(0, ((), 0, 0))]: Fraction(-1),
    }, "input_X_e0B")

    return {
        "thm7_p10_d1": w_p10,
        "thm7_mcgee24_d2": w_g24,
        "thm7_paley13_d3": w_p13,
        "thm8_k55_d2": {"n_nl": nl_k55.n_nl, "toff_zero": k55_toff, "cnot_zero": k55_cnot},
        "thm8_paley17_d3": {
            "n_nl": nl_p17.n_nl,
            "toff_zero": p17_toff,
            "cnot_zero": p17_cnot,
            "ldlt_dim": 2 * B_nl,
            "ldlt_rank": rk_nl,
            "gram_vs_direct": direct_xchecks,
            "max_cl_wt": max_cl_wt_seen,
        },
    }


# ============================================================================
# Check 09: Proposition 1 — Structural Controls: Stage-3 P_- Compatibility,
# Universal K_4 Naive NO-Mixture Failure, & Serial Stage-1 H_e Disclosure
# ============================================================================

def run_check_09_prop1_structural_controls():
    # 1. Stage-3 shortcut compatibility on McGee G_24
    g24_m, g24_e = mcgee_graph()
    mod_g24 = ExactClockFKTseitinModel(g24_m, g24_e, [1] + [0] * 23, s_min=6)
    r_eq, i_eq = mod_g24.eval_E(mod_g24.t_stageA, mod_g24.L, 0, 0)
    check(r_eq == mod_g24.inv_Lp1 and i_eq == 0, "c09_mcgee_vL_eq_vt2")
    r_x1, i_x1 = mod_g24.eval_E(0, mod_g24.t_stageA, 1 << mod_g24.E, 0)
    r_x2, i_x2 = mod_g24.eval_E(0, mod_g24.t_stageA, (1 << mod_g24.E) | (1 << mod_g24.q_out), 0)
    pminus_r = (r_x1 - r_x2) * Fraction(1, 2)
    pminus_i = (i_x1 - i_x2) * Fraction(1, 2)
    check(pminus_r == 0 and pminus_i == 0, "c09_mcgee_Xv0_Pminus_zero")

    # 2. Naive NO-circuit quasi-mixture explicit indefinite 2x2 minor on K_4
    _, k4_e = k4_graph()
    E4 = len(k4_e)
    k4_inc = [[ei for ei, (u, v) in enumerate(k4_e) if u == vert or v == vert] for vert in range(4)]

    def w_sym(A_mask):
        c = A_mask.bit_count()
        if c < 2:
            return 1
        if c > 2:
            return -1
        return 0

    lam_beta = []
    for beta in range(16):
        s_val = 0
        for A in range(16):
            s_val += w_sym(A) * (-1 if ((beta & A).bit_count() & 1) else 1)
        lam_beta.append(Fraction(s_val, 16))
    check(sum(lam_beta) == Fraction(1), "c09_naive_mix_norm_1")
    nz_lam = sum(1 for v in lam_beta if v != 0)
    check(len(lam_beta) == 16 and nz_lam == 8, "c09_naive_mix_8_of_16_fourier_nonzero")

    inv_norm4 = Fraction(1, (1 << E4) * 17)
    q_v0 = 1 << E4
    q_v1 = 1 << (E4 + 1)
    q_out4 = 1 << (E4 + 4)

    # Verify the explicit indefinite 2x2 minor [[0, 1/272], [1/272, 1/34]]
    # over ALL 8 odd-parity charge vectors b in F_2^4 on K_4!
    def k4_beta_overlap(b_mask, beta, t_sel_l, t_sel_r, xm, zm):
        def state_set_and_list(t_sel):
            out_b = []
            for x in range(1 << E4):
                if t_sel == 0:
                    y_mask = beta
                    o_bit = 0
                else:
                    y_mask = beta ^ b_mask
                    for v in range(4):
                        par = 0
                        for ei in k4_inc[v]:
                            par ^= (x >> ei) & 1
                        if par:
                            y_mask ^= (1 << v)
                    o_bit = y_mask & 1
                out_b.append(x | (y_mask << E4) | (o_bit << (E4 + 4)))
            return out_b

        bl = frozenset(state_set_and_list(t_sel_l))
        br = state_set_and_list(t_sel_r)
        re = 0
        for s in br:
            ph, s2 = apply_pauli_to_basis((xm, zm), s)
            if s2 in bl:
                check(ph in (0, 2), "c09_k4_real_overlap")
                re += 1 if ph == 0 else -1
        return Fraction(re) * inv_norm4

    odd_charges_checked = 0
    g01 = Fraction(0)
    ok_mix = True
    for b_mask in range(16):
        if (b_mask.bit_count() & 1) == 0:
            continue

        def eval_mix(tl, tr, xm, zm):
            acc = Fraction(0)
            for beta in range(16):
                if lam_beta[beta] != 0:
                    acc = acc + lam_beta[beta] * k4_beta_overlap(b_mask, beta, tl, tr, xm, zm)
            return acc

        g00_b = Fraction(2) * (eval_mix(0, 0, 0, 0) - eval_mix(0, 0, 0, q_v1))
        g11_b = Fraction(1, 2) * (eval_mix(1, 1, 0, 0) - eval_mix(1, 1, q_out4, 0))
        g01_b = Fraction(1, 2) * (
            eval_mix(0, 1, q_v0, q_v1) - eval_mix(0, 1, q_v0 | q_out4, q_v1)
            - eval_mix(0, 1, q_v0, 0) + eval_mix(0, 1, q_v0 | q_out4, 0)
        )
        check(
            g00_b == 0 and g01_b == Fraction(1, 16 * 17) and g11_b == Fraction(1, 34),
            f"c09_naive_mix_exact_2x2_entries_b{b_mask}",
        )
        ok_b, _, _ = certify_psd_ldlt([[g00_b, g01_b], [g01_b, g11_b]], strict=False, label=f"c09_naive_mix_2x2_b{b_mask}")
        check(not ok_b, f"c09_naive_mix_rejected_at_deg2_b{b_mask}")
        g01 = g01_b
        ok_mix = ok_b
        odd_charges_checked += 1
    check(odd_charges_checked == 8, "c09_naive_mix_all_8_odd_charges_checked")

    # 3. Serial Stage-1 H_e sweep balanced-cut 3-vs-3 overlap split on K_{3,3}
    _, k33_e = k33_graph()
    comp_A = frozenset((0, 1, 3))
    E1_edges = [ei for ei, (u, v) in enumerate(k33_e) if (u in comp_A) == (v in comp_A)]
    check(len(E1_edges) == 4, "c09_k33_balanced_cut_4_internal_edges")
    b_k33 = [1, 0, 0, 0, 0, 0]
    k33_inc = [[ei for ei, (u, v) in enumerate(k33_e) if u == vert or v == vert] for vert in range(6)]
    sol_counts = []
    for vs in range(6):
        by = list(b_k33)
        by[vs] ^= 1
        cnt = 0
        for mask4 in range(16):
            x_e = 0
            for idx4, ei in enumerate(E1_edges):
                if (mask4 >> idx4) & 1:
                    x_e |= (1 << ei)
            ok_y = True
            for v in range(6):
                par = by[v]
                for ei in k33_inc[v]:
                    par ^= (x_e >> ei) & 1
                if par != 0:
                    ok_y = False
                    break
            if ok_y:
                cnt += 1
        sol_counts.append(cnt)
    check(sol_counts == [1, 1, 0, 1, 0, 0], "c09_serial_stage1_3vs3_split_on_I")

    return {
        "mcgee_stage3_shortcut": True,
        "naive_no_mixture_indef_2x2_offdiag": str(g01),
        "naive_no_mixture_rejected_deg2": not ok_mix,
        "serial_stage1_k33_P_I_splits": sol_counts,
    }


def _format_elapsed_ns(elapsed_ns):
    ms = elapsed_ns // 1_000_000
    secs, rem_ms = divmod(ms, 1000)
    return f"{secs}.{rem_ms:03d}s"


def main():
    t0 = monotonic_ns()
    c00 = run_check_00_contract()
    c01 = run_check_01_thm1_classical_collapse()
    c02 = run_check_02_thm2_fk_ground_energy_and_mirror_ghz()
    c03 = run_check_03_thm3_positive_upper_bounds()
    c04 = run_check_04_thm4_heisenberg_clifford_tseitin()
    c05 = run_check_05_thm5_heisenberg_nonclifford_tseitin()
    c06 = run_check_06_thm6_domain_wall_fk()
    c07 = run_check_07_exact_clock_gates_and_expansion()
    c08 = run_check_08_thm7_thm8_exact_clock_fk_tseitin()
    c09 = run_check_09_prop1_structural_controls()
    elapsed_ns = monotonic_ns() - t0

    print("=== SHARP-PROMISE FEYNMAN-KITAEV ncSoS HIERARCHY VERIFIER (v1.0.0) ===")
    print(f"python_version      : {sys.version.split()[0]}")
    print(f"source_sha256       : {c00['sha256']}")
    print(f"ast_nodes           : {c00['ast_nodes']} (0 float/complex, 0 ast.Div, 0 ast.Pow, 0 pow(), 0 bare assert)")
    print(
        f"bytecode_code_objs  : {c00['bytecode_code_objects_per_mode']} per mode / "
        f"{c00['bytecode_code_objects_aggregate']} aggregate (optimize=0 and optimize=1 audited)"
    )
    print(f"formal_coverage     : {PREPRINT_METADATA['formal_coverage']}")
    print(f"ordinary_bpp_vs_bqp : {PREPRINT_METADATA['ordinary_bpp_vs_bqp']}")
    print(f"[Check 01 Thm 1]    : {c01}")
    print(f"[Check 02 Thm 2]    : {c02}")
    print(f"[Check 03 Thm 3]    : {c03}")
    print(f"[Check 04 Thm 4]    : {c04}")
    print(f"[Check 05 Thm 5]    : {c05}")
    print(f"[Check 06 Thm 6]    : {c06}")
    print(f"[Check 07 Gates/Exp]: {c07}")
    print(f"[Check 08 Thm 7-8]  : {c08}")
    print(f"[Check 09 Prop 1]   : {c09}")
    print(f"total_exact_checks  : {_CHECK_COUNT}")
    print(f"elapsed             : {_format_elapsed_ns(elapsed_ns)}")
    print("STATUS              : ALL 10 MODULES PASSED (ORDINARY BPP vs BQP REMAINS STRICTLY OPEN)")


if __name__ == "__main__":
    main()
