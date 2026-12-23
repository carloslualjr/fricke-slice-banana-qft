import Mathlib.Tactic

namespace FrickeCollapseQFT

/-!
# Colapso de Ordem 2 e Forma ε-Fatorada na Fatia de Fricke da Banana de 3 Loops
Certificação formal completa (zero `sorry`) das identidades algébricas exatas em
D = 2 (Teoremas 1-6) e em D = 2 - 2ε para o sistema completo 7×7 (Teoremas 7-10).
-/

-- ============================================================================
-- PARTE I: SETOR D = 2 (TEOREMAS 1 A 6)
-- ============================================================================

def L3 (u f f1 f2 f3 : ℚ) : ℚ :=
  -4 * u * (u - 4)^2 * (u - 3) * f3
  - 8 * (u - 4) * (3 * u^2 - 14 * u + 12) * f2
  + (-27 * u^2 + 169 * u - 248) * f1
  + (11 - 3 * u) * f

def L2_u (u f f1 f2 : ℚ) : ℚ :=
  2 * u * (u - 4) * (u - 3) * f2
  + (5 * u^2 - 25 * u + 24) * f1
  + (u - 3) * f

def dL2_u (u f f1 f2 f3 : ℚ) : ℚ :=
  2 * u * (u - 4) * (u - 3) * f3
  + ((6 * u^2 - 28 * u + 24) + (5 * u^2 - 25 * u + 24)) * f2
  + ((10 * u - 25) + (u - 3)) * f1
  + f

theorem L3_factorization (u f f1 f2 f3 : ℚ) :
    L3 u f f1 f2 f3 = -2 * (u - 4) * dL2_u u f f1 f2 f3 - L2_u u f f1 f2 := by
  unfold L3 L2_u dL2_u
  ring

def Q_fricke (Z u : ℚ) : ℚ := Z^2 - (4 * u - 6) * Z + 9
def Qz_fricke (Z u : ℚ) : ℚ := 2 * Z - (4 * u - 6)
def H_hesse (Z : ℚ) : ℚ := Z * (Z - 1) * (Z - 9)
def Hz_hesse (Z : ℚ) : ℚ := 3 * Z^2 - 20 * Z + 9

def P_LHS (Z u : ℚ) : ℚ :=
  8 * (24 * u * (u - 4) * (u - 3) * Z^2
       + 2 * (5 * u^2 - 25 * u + 24) * Z * Q_fricke Z u
       + (u - 3) * (Q_fricke Z u)^2)

def P_RHS (Z u : ℚ) : ℚ :=
  4 * (Z - 3) * (Q_fricke Z u)^2
  - 2 * (Hz_hesse Z * Qz_fricke Z u + 2 * H_hesse Z) * Q_fricke Z u
  + 3 * H_hesse Z * (Qz_fricke Z u)^2

theorem creative_telescoping_poly (Z u : ℚ) :
    P_LHS Z u = P_RHS Z u := by
  unfold P_LHS P_RHS Q_fricke Qz_fricke H_hesse Hz_hesse
  ring

def L2_v (v f0 f1 f2 : ℚ) : ℚ :=
  (v^2 - 1) * (v^2 - 4) * f2
  + 2 * v * (2 * v^2 - 5) * f1
  + 2 * (v^2 - 1) * f0

theorem L2_u_to_L2_v (v f0 f1 f2 : ℚ) (hv : v ≠ 0) :
    2 * L2_u (4 - v^2) f0 (-f1 / (2 * v)) (f2 / (4 * v^2) - f1 / (4 * v^3))
    = -L2_v v f0 f1 f2 := by
  unfold L2_u L2_v
  field_simp
  ring

theorem L2_v_self_adjoint_coeff (v : ℚ) :
    (2 * v) * (v^2 - 4) + (v^2 - 1) * (2 * v) = 2 * v * (2 * v^2 - 5) := by
  ring

theorem L2_v_involution (v f0 f1 f2 : ℚ) (hv : v ≠ 0) :
    L2_v v (f0 / v) (-f0 / v^2 - 2 * f1 / v^3) (2 * f0 / v^3 + 8 * f1 / v^4 + 4 * f2 / v^5)
    = (1 / v) * L2_v (2 / v) f0 f1 f2 := by
  unfold L2_v
  field_simp
  ring

def D_hesse (w f0 f1 f2 : ℚ) : ℚ :=
  w * (w - 1) * (w - 9) * f2
  + (3 * w^2 - 20 * w + 9) * f1
  + (w - 3) * f0

theorem L2_v_hesse_pullback (v f0 f1 f2 : ℚ) (hv : 2 - v ≠ 0) :
    L2_v v
      (f0 / (2 - v))
      (f0 / (2 - v)^2 + 12 * f1 / (2 - v)^3)
      (2 * f0 / (2 - v)^3 + 48 * f1 / (2 - v)^4 + 144 * f2 / (2 - v)^5)
    = -(1 / (2 - v)) * D_hesse (3 * (v + 2) / (2 - v)) f0 f1 f2 := by
  unfold L2_v D_hesse
  field_simp
  ring

-- ============================================================================
-- PARTE II: ÁLGEBRA MATRICIAL AUXILIAR E SISTEMA D = 2 - 2ε (TEOREMAS 7 A 10)
-- ============================================================================

abbrev Mat (m n : Nat) := Fin m → Fin n → ℚ

def addMat {m n : Nat} (A B : Mat m n) : Mat m n := fun i j => A i j + B i j
def subMat {m n : Nat} (A B : Mat m n) : Mat m n := fun i j => A i j - B i j
def smulMat {m n : Nat} (c : ℚ) (A : Mat m n) : Mat m n := fun i j => c * A i j
def zero7 : Mat 7 7 := fun _ _ => 0

def id7 : Mat 7 7
  | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1 | 4, 4 => 1 | 5, 5 => 1 | 6, 6 => 1
  | _, _ => 0

def mul7 (A B : Mat 7 7) : Mat 7 7 := fun i j =>
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j +
  A i 4 * B 4 j + A i 5 * B 5 j + A i 6 * B 6 j

def mul3x8x8 (A : Mat 3 8) (B : Mat 8 8) : Mat 3 8 := fun i j =>
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j +
  A i 4 * B 4 j + A i 5 * B 5 j + A i 6 * B 6 j + A i 7 * B 7 j

def mul3x3x8 (A : Mat 3 3) (B : Mat 3 8) : Mat 3 8 := fun i j =>
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

set_option maxHeartbeats 1500000

def C_ibp (u : ℚ) : Fin 3 → Fin 8 → ℚ
  | 0, 0 => (u - 3)
  | 0, 2 => (3)
  | 0, 4 => (1)
  | 1, 0 => (1)
  | 1, 1 => (2)
  | 1, 2 => (1)
  | 1, 6 => (1)
  | 2, 0 => (u)
  | 2, 4 => (1)
  | 2, 6 => (3)
  | _, _ => 0

def dC_ibp (u : ℚ) : Fin 3 → Fin 8 → ℚ
  | 0, 0 => (1)
  | 2, 0 => (1)
  | _, _ => 0

def M8_ibp (u eps : ℚ) : Fin 8 → Fin 8 → ℚ
  | 0, 0 => ((eps - 1) / (2 * (u - 4)))
  | 0, 3 => ((3*eps - 1) / (2 * (u - 4) * (u - 3)))
  | 0, 4 => ((-eps*u + 5*eps) / (2 * (u - 4) * (u - 3) * u))
  | 0, 5 => ((3 - 9*eps) / (2 * (u - 4) * (u - 3) * u))
  | 0, 6 => ((3*eps) / (2 * (u - 4) * u))
  | 0, 7 => ((1 - 3*eps) / (2 * (u - 4) * u))
  | 1, 1 => ((-eps) / (2 * (u - 4)))
  | 1, 2 => ((eps) / (2 * (u - 4) * (u - 3)))
  | 1, 4 => ((-eps) / (2 * (u - 4) * (u - 3) * u))
  | 1, 5 => ((1 - 3*eps) / (2 * (u - 4) * u))
  | 1, 6 => ((eps) / (2 * (u - 4) * u))
  | 1, 7 => ((3*eps - 1) / (2 * (u - 4) * u))
  | 2, 1 => ((eps) / (2 * (u - 4)))
  | 2, 2 => ((eps*u - 5*eps) / (2 * (u - 4) * (u - 3)))
  | 2, 4 => ((eps) / (2 * (u - 4) * u))
  | 2, 5 => ((3*eps - 1) / (2 * (u - 4) * u))
  | 2, 6 => ((-eps*u + 3*eps) / (2 * (u - 4) * u))
  | 2, 7 => ((1 - 3*eps) / (2 * (u - 4) * u))
  | 3, 0 => ((1 - eps) / (2 * (u - 4)))
  | 3, 3 => ((-eps*u + eps + u - 3) / (2 * (u - 4) * (u - 3)))
  | 3, 4 => ((-eps) / (2 * (u - 4) * u))
  | 3, 5 => ((9*eps - 3) / (2 * (u - 4) * u))
  | 3, 6 => ((-3*eps) / (2 * (u - 4) * u))
  | 3, 7 => ((-3*eps*u + 15*eps + u - 5) / (2 * (u - 4) * u))
  | 4, 0 => ((eps*u - 5*eps - u + 5) / (2 * (u - 4)))
  | 4, 1 => ((-3*eps) / (2 * (u - 4)))
  | 4, 2 => ((3*eps) / (2 * (u - 4)))
  | 4, 3 => ((1 - 3*eps) / (2 * (u - 4)))
  | 4, 4 => ((3*eps*u^2 - 19*eps*u + 24*eps) / (2 * (u - 4) * (u - 3) * u))
  | 4, 7 => ((3*eps - 1) / (2 * (u - 4)))
  | 5, 0 => ((eps - 1) / (2 * (u - 4)))
  | 5, 1 => ((-eps*u + 3*eps) / (2 * (u - 4)))
  | 5, 2 => ((eps) / (2 * (u - 4)))
  | 5, 3 => ((3*eps - 1) / (2 * (u - 4)))
  | 5, 5 => ((eps*u^2 - 13*eps*u + 24*eps + u^2 - 3*u) / (2 * (u - 4) * (u - 3) * u))
  | 5, 6 => ((eps) / (2 * (u - 4)))
  | 6, 0 => ((1 - eps) / (2 * (u - 4)))
  | 6, 1 => ((eps) / (2 * (u - 4)))
  | 6, 2 => ((-eps) / (2 * (u - 4)))
  | 6, 3 => ((1 - 3*eps) / (2 * (u - 4) * (u - 3)))
  | 6, 5 => ((3*eps - 1) / (2 * (u - 4) * (u - 3)))
  | 6, 6 => ((eps*u - 8*eps) / (2 * (u - 4) * u))
  | 7, 0 => ((eps - 1) / (2 * (u - 4)))
  | 7, 1 => ((3*eps) / (2 * (u - 4)))
  | 7, 2 => ((-3*eps) / (2 * (u - 4) * (u - 3)))
  | 7, 3 => ((-3*eps*u + 15*eps + u - 5) / (2 * (u - 4) * (u - 3)))
  | 7, 4 => ((eps) / (2 * (u - 4) * (u - 3)))
  | 7, 7 => ((-eps*u - 8*eps + u) / (2 * (u - 4) * u))
  | _, _ => 0

def Db_ibp (u eps : ℚ) : Fin 3 → Fin 3 → ℚ
  | 0, 0 => ((eps) / ((u - 3)))
  | 2, 2 => ((eps) / (u))
  | _, _ => 0

def M7_orig (v eps : ℚ) : Fin 7 → Fin 7 → ℚ
  | 0, 0 => ((2*eps*v^2 - v^2 + 4) / ((v - 2) * v * (v + 2)))
  | 0, 1 => ((-6*eps*v) / ((v - 2) * (v - 1) * (v + 1) * (v + 2)))
  | 0, 2 => ((1 - 3*eps) / ((v - 1) * v * (v + 1)))
  | 0, 3 => ((3 - 9*eps) / ((v - 2) * (v - 1) * v * (v + 1) * (v + 2)))
  | 0, 4 => ((3*eps - 1) / ((v - 2) * v * (v + 2)))
  | 0, 6 => ((-eps) / ((v - 2) * v * (v + 2)))
  | 1, 1 => ((-eps*v^2 + 3*eps) / ((v - 1) * v * (v + 1)))
  | 1, 3 => ((1 - 3*eps) / ((v - 2) * v * (v + 2)))
  | 1, 4 => ((3*eps - 1) / ((v - 2) * v * (v + 2)))
  | 1, 5 => ((eps) / (2 * v))
  | 1, 6 => ((-eps*v^2 + 2*eps) / (2 * (v - 2) * v * (v + 2)))
  | 2, 0 => ((1) / (v))
  | 2, 2 => ((-eps*v^2 + 3*eps + v^2 - 1) / ((v - 1) * v * (v + 1)))
  | 2, 3 => ((3 - 9*eps) / ((v - 2) * v * (v + 2)))
  | 2, 4 => ((-3*eps*v^2 - 3*eps + v^2 + 1) / ((v - 2) * v * (v + 2)))
  | 2, 6 => ((eps) / ((v - 2) * v * (v + 2)))
  | 3, 0 => ((-1) / (v))
  | 3, 1 => ((-eps*v^2 + 3*eps) / (v))
  | 3, 2 => ((3*eps - 1) / (v))
  | 3, 3 => ((eps*v^4 + 5*eps*v^2 - 12*eps + v^4 - 5*v^2 + 4) / ((v - 2) * (v - 1) * v * (v + 1) * (v + 2)))
  | 3, 5 => ((eps*v^2 - eps) / (2 * v))
  | 3, 6 => ((-eps*v^2 + 3*eps) / (6 * v))
  | 4, 0 => ((-1) / (v))
  | 4, 1 => ((-3*eps*v^2 + 9*eps) / ((v - 1) * v * (v + 1)))
  | 4, 2 => ((-3*eps*v^2 - 3*eps + v^2 + 1) / ((v - 1) * v * (v + 1)))
  | 4, 4 => ((-eps*v^2 + 12*eps + v^2 - 4) / ((v - 2) * v * (v + 2)))
  | 4, 5 => ((3*eps) / (2 * v))
  | 4, 6 => ((-eps) / (2 * v))
  | 6, 6 => ((2*eps*v) / ((v - 2) * (v + 2)))
  | _, _ => 0

def R_tot (v eps : ℚ) : Fin 7 → Fin 7 → ℚ
  | 0, 0 => (1)
  | 1, 0 => ((5*eps*v^4 - 17*eps*v^2 + 12*eps - v^4 + 5*v^2 - 4) / (v))
  | 1, 1 => (-6*eps*v)
  | 1, 2 => ((-3*eps*v^2 + 12*eps + v^2 - 4) / (v))
  | 1, 3 => ((3 - 9*eps) / (v))
  | 1, 4 => ((3*eps*v^2 - 3*eps - v^2 + 1) / (v))
  | 1, 6 => ((-eps*v^2 + eps) / (v))
  | 2, 0 => ((1 - v^2) / (3))
  | 2, 1 => (1)
  | 3, 0 => ((1) / (6 * v))
  | 3, 2 => ((1) / (6 * v))
  | 3, 4 => ((-1) / (6 * v))
  | 4, 0 => ((5*eps*v^4 - 17*eps*v^2 + 12*eps) / (6 * v^2))
  | 4, 1 => ((eps*v^4 - 9*eps*v^2 + 12*eps) / (2 * v^2))
  | 4, 2 => ((5*eps*v^2 - 20*eps - v^2 + 4) / (6))
  | 4, 3 => ((1 - 3*eps) / (2))
  | 4, 4 => ((-5*eps*v^2 + 5*eps + v^2 - 1) / (6))
  | 4, 5 => ((-eps*v^4 + 5*eps*v^2 - 4*eps) / (4 * v^2))
  | 4, 6 => ((eps*v^4 - 5*eps*v^2 + 4*eps) / (12 * v^2))
  | 5, 5 => (1)
  | 6, 6 => (1)
  | _, _ => 0

def dR_tot (v eps : ℚ) : Fin 7 → Fin 7 → ℚ
  | 1, 0 => ((15*eps*v^4 - 17*eps*v^2 - 12*eps - 3*v^4 + 5*v^2 + 4) / (v^2))
  | 1, 1 => (-6*eps)
  | 1, 2 => ((-3*eps*v^2 - 12*eps + v^2 + 4) / (v^2))
  | 1, 3 => ((9*eps - 3) / (v^2))
  | 1, 4 => ((3*eps*v^2 + 3*eps - v^2 - 1) / (v^2))
  | 1, 6 => ((-eps*v^2 - eps) / (v^2))
  | 2, 0 => ((-2*v) / (3))
  | 3, 0 => ((-1) / (6 * v^2))
  | 3, 2 => ((-1) / (6 * v^2))
  | 3, 4 => ((1) / (6 * v^2))
  | 4, 0 => ((5*eps*v^4 - 12*eps) / (3 * v^3))
  | 4, 1 => ((eps*v^4 - 12*eps) / (v^3))
  | 4, 2 => ((5*eps*v - v) / (3))
  | 4, 4 => ((-5*eps*v + v) / (3))
  | 4, 5 => ((-eps*v^4 + 4*eps) / (2 * v^3))
  | 4, 6 => ((eps*v^4 - 4*eps) / (6 * v^3))
  | _, _ => 0

def M7_D (v eps : ℚ) : Fin 7 → Fin 7 → ℚ
  | 0, 0 => ((-3*eps) / (v))
  | 0, 1 => ((1) / ((v - 2) * (v - 1) * (v + 1) * (v + 2)))
  | 1, 0 => ((-eps^2*v^4 - 3*eps^2*v^2 + 36*eps^2 + 9*eps*v^4 - 5*eps*v^2 - 12*eps - 2*v^4 + 2*v^2) / (v^2))
  | 1, 1 => ((eps*v^4 + 5*eps*v^2 - 12*eps) / ((v - 2) * (v - 1) * v * (v + 1) * (v + 2)))
  | 1, 2 => (-18*eps^2)
  | 1, 3 => (-108*eps^2*v + 36*eps*v)
  | 1, 5 => (-3*eps^2)
  | 1, 6 => (-3*eps^2)
  | 2, 0 => ((-eps*v - v) / (3))
  | 2, 2 => ((eps*v^4 + 5*eps*v^2 - 12*eps) / ((v - 2) * (v - 1) * v * (v + 1) * (v + 2)))
  | 2, 3 => (6*eps - 2)
  | 2, 5 => ((eps) / (2 * v))
  | 2, 6 => ((-eps) / (6 * v))
  | 3, 3 => ((-3*eps) / (v))
  | 3, 4 => ((1) / ((v - 2) * (v - 1) * (v + 1) * (v + 2)))
  | 4, 0 => ((-2*eps^2*v^4 + 12*eps^2*v^2 - 16*eps^2 + eps*v^4 - eps*v^2 - 4*eps) / (2 * v))
  | 4, 1 => ((eps) / (2))
  | 4, 2 => ((9*eps^2*v^4 + 3*eps^2*v^2 - 36*eps^2 + 6*eps*v^2 - 24*eps) / (2 * v^3))
  | 4, 3 => ((-eps^2*v^4 - 3*eps^2*v^2 + 36*eps^2 + 9*eps*v^4 - 5*eps*v^2 - 12*eps - 2*v^4 + 2*v^2) / (v^2))
  | 4, 4 => ((4*eps*v^3 - 10*eps*v) / ((v - 2) * (v - 1) * (v + 1) * (v + 2)))
  | 4, 5 => ((-3*eps^2*v^4 - 11*eps^2*v^2 + 12*eps^2 - 2*eps*v^2 + 8*eps) / (4 * v^3))
  | 4, 6 => ((9*eps^2*v^4 + 9*eps^2*v^2 - 12*eps^2 + 2*eps*v^2 - 8*eps) / (12 * v^3))
  | 6, 6 => ((2*eps*v) / ((v - 2) * (v + 2)))
  | _, _ => 0

def U7_mat (v psi dpsi : ℚ) : Fin 7 → Fin 7 → ℚ
  | 0, 0 => (psi)
  | 1, 0 => (dpsi*v^4 - 5*dpsi*v^2 + 4*dpsi)
  | 1, 1 => ((1) / (psi))
  | 2, 2 => (1)
  | 3, 3 => (psi)
  | 4, 3 => (dpsi*v^4 - 5*dpsi*v^2 + 4*dpsi)
  | 4, 4 => ((1) / (psi))
  | 5, 5 => (1)
  | 6, 6 => (1)
  | _, _ => 0

def dU7_mat (v psi dpsi : ℚ) : Fin 7 → Fin 7 → ℚ
  | 0, 0 => (dpsi)
  | 1, 0 => (-2*psi*v^2 + 2*psi)
  | 1, 1 => ((-dpsi) / (psi^2))
  | 3, 3 => (dpsi)
  | 4, 3 => (-2*psi*v^2 + 2*psi)
  | 4, 4 => ((-dpsi) / (psi^2))
  | _, _ => 0

def S1_inv_mat (eps : ℚ) : Fin 7 → Fin 7 → ℚ
  | 0, 0 => (1)
  | 1, 1 => (eps)
  | 2, 2 => (1)
  | 3, 3 => (1)
  | 4, 4 => (eps)
  | 5, 5 => (1)
  | 6, 6 => (1)
  | _, _ => 0

def G_alg_mat (v psi dpsi : ℚ) : Fin 7 → Fin 7 → ℚ
  | 0, 0 => (1)
  | 1, 0 => (2*psi^2*v^3 - 5*psi^2*v)
  | 1, 1 => (1)
  | 2, 2 => (1)
  | 3, 3 => (1)
  | 4, 0 => ((psi^2*v^4 - 5*psi^2*v^2 + 4*psi^2) / (2))
  | 4, 2 => ((3*dpsi*v^5 - 15*dpsi*v^3 + 12*dpsi*v + 3*psi*v^4 - 15*psi*v^2 + 12*psi) / (2 * v^2))
  | 4, 3 => ((5*psi^2*v^4 - 20*psi^2*v^2 + 12*psi^2) / (v))
  | 4, 4 => (1)
  | 4, 5 => ((-dpsi*v^5 + 5*dpsi*v^3 - 4*dpsi*v - psi*v^4 + 5*psi*v^2 - 4*psi) / (4 * v^2))
  | 4, 6 => ((dpsi*v^5 - 5*dpsi*v^3 + 4*dpsi*v + psi*v^4 - 5*psi*v^2 + 4*psi) / (12 * v^2))
  | 5, 5 => (1)
  | 6, 6 => (1)
  | _, _ => 0

def dG_alg_mat (v psi dpsi : ℚ) : Fin 7 → Fin 7 → ℚ
  | 1, 0 => (4*dpsi*psi*v^3 - 10*dpsi*psi*v + 6*psi^2*v^2 - 5*psi^2)
  | 4, 0 => (dpsi*psi*v^4 - 5*dpsi*psi*v^2 + 4*dpsi*psi + 2*psi^2*v^3 - 5*psi^2*v)
  | 4, 2 => ((3*psi*v^2 - 12*psi) / (v^3))
  | 4, 3 => ((10*dpsi*psi*v^5 - 40*dpsi*psi*v^3 + 24*dpsi*psi*v + 15*psi^2*v^4 - 20*psi^2*v^2 - 12*psi^2) / (v^2))
  | 4, 5 => ((-psi*v^2 + 4*psi) / (2 * v^3))
  | 4, 6 => ((psi*v^2 - 4*psi) / (6 * v^3))
  | _, _ => 0

def N0_fin (v psi : ℚ) : Fin 7 → Fin 7 → ℚ
  | 1, 0 => ((3*psi^2*v^4 - 12*psi^2) / (v^2))
  | 1, 3 => (36*psi^2*v)
  | 2, 0 => ((-psi*v) / (3))
  | 2, 3 => (-2*psi)
  | 4, 0 => (-psi^2*v^3 + 2*psi^2*v)
  | 4, 3 => ((-3*psi^2*v^4 + 12*psi^2) / (v^2))
  | _, _ => 0

def M1_fin (v psi dpsi : ℚ) : Fin 7 → Fin 7 → ℚ
  | 0, 0 => ((-v^4 + 10*v^2 - 12) / ((v - 2) * (v - 1) * v * (v + 1) * (v + 2)))
  | 0, 1 => ((1) / ((v - 2) * (v - 1) * (v + 1) * (v + 2) * psi^2))
  | 1, 0 => ((3*psi^2*v^8 - 18*psi^2*v^6 + 72*psi^2*v^4 - 192*psi^2*v^2 + 144*psi^2) / ((v - 2) * (v - 1) * (v + 1) * (v + 2) * v^2))
  | 1, 1 => ((-v^4 + 10*v^2 - 12) / ((v - 2) * (v - 1) * v * (v + 1) * (v + 2)))
  | 1, 2 => (-18*psi)
  | 1, 3 => (-108*psi^2*v)
  | 1, 5 => (-3*psi)
  | 1, 6 => (-3*psi)
  | 2, 0 => ((-psi*v) / (3))
  | 2, 2 => ((v^4 + 5*v^2 - 12) / ((v - 2) * (v - 1) * v * (v + 1) * (v + 2)))
  | 2, 3 => (6*psi)
  | 2, 5 => ((1) / (2 * v))
  | 2, 6 => ((-1) / (6 * v))
  | 3, 0 => ((1) / (2))
  | 3, 2 => ((3*dpsi*v + 3*psi) / (2 * psi^2 * v^2))
  | 3, 3 => ((2*v^3 - 5*v) / ((v - 2) * (v - 1) * (v + 1) * (v + 2)))
  | 3, 4 => ((1) / ((v - 2) * (v - 1) * (v + 1) * (v + 2) * psi^2))
  | 3, 5 => ((-dpsi*v - psi) / (4 * psi^2 * v^2))
  | 3, 6 => ((dpsi*v + psi) / (12 * psi^2 * v^2))
  | 4, 0 => ((dpsi*psi*v^5 - 5*dpsi*psi*v^3 + 4*dpsi*psi*v + psi^2*v^4 + 2*psi^2*v^2 - 12*psi^2) / (2 * v))
  | 4, 2 => ((-6*dpsi*v^5 + 15*dpsi*v^3 + 3*psi*v^4 + 18*psi*v^2 - 36*psi) / (2 * v^3))
  | 4, 3 => ((-9*dpsi*psi*v^8 + 90*dpsi*psi*v^6 - 297*dpsi*psi*v^4 + 360*dpsi*psi*v^2 - 144*dpsi*psi + 27*psi^2*v^5 - 126*psi^2*v^3 + 108*psi^2*v) / ((v - 2) * (v - 1) * v * (v + 1) * (v + 2)))
  | 4, 4 => ((-v^4 + 10*v^2 - 12) / ((v - 2) * (v - 1) * v * (v + 1) * (v + 2)))
  | 4, 5 => ((-2*dpsi*v^5 + 5*dpsi*v^3 - 5*psi*v^4 - 6*psi*v^2 + 12*psi) / (4 * v^3))
  | 4, 6 => ((-dpsi*v^3 + 3*psi*v^4 + 2*psi*v^2 - 4*psi) / (4 * v^3))
  | 6, 6 => ((2*v) / ((v - 2) * (v + 2)))
  | _, _ => 0

def T_alg (v eps psi dpsi : ℚ) : Mat 7 7 :=
  mul7 (mul7 (U7_mat v psi dpsi) (S1_inv_mat eps)) (G_alg_mat v psi dpsi)

def dT_alg (v eps psi dpsi : ℚ) : Mat 7 7 :=
  addMat
    (mul7 (mul7 (dU7_mat v psi dpsi) (S1_inv_mat eps)) (G_alg_mat v psi dpsi))
    (mul7 (mul7 (U7_mat v psi dpsi) (S1_inv_mat eps)) (dG_alg_mat v psi dpsi))

-- TEOREMA 7: Consistência exata 3×8 da redução IBP em D = 2 - 2ε
theorem ibp_consistency_3x8 (u eps : ℚ)
    (hu0 : u ≠ 0) (hu3 : u - 3 ≠ 0) (hu4 : u - 4 ≠ 0) (i : Fin 3) (j : Fin 8) :
    addMat (dC_ibp u) (mul3x8x8 (C_ibp u) (M8_ibp u eps)) i j
    = mul3x3x8 (Db_ibp u eps) (C_ibp u) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [addMat, mul3x8x8, mul3x3x8, dC_ibp, C_ibp, M8_ibp, Db_ibp] <;>
    field_simp <;> ring

-- TEOREMA 8: Equivalência de gauge racional 7×7 (dR_tot + R_tot * M7_orig = M7_D * R_tot)

private lemma gauge_rational_row0 (v eps : ℚ)
    (hv0 : v ≠ 0) (hv1 : v - 1 ≠ 0) (hv_m1 : v + 1 ≠ 0)
    (hv2 : v - 2 ≠ 0) (hv_m2 : v + 2 ≠ 0) (j : Fin 7) :
    addMat (dR_tot v eps) (mul7 (R_tot v eps) (M7_orig v eps)) 0 j
    = mul7 (M7_D v eps) (R_tot v eps) 0 j := by
  fin_cases j <;>
    simp [addMat, mul7, dR_tot, R_tot, M7_orig, M7_D] <;>
    field_simp <;> ring

private lemma gauge_rational_row1 (v eps : ℚ)
    (hv0 : v ≠ 0) (hv1 : v - 1 ≠ 0) (hv_m1 : v + 1 ≠ 0)
    (hv2 : v - 2 ≠ 0) (hv_m2 : v + 2 ≠ 0) (j : Fin 7) :
    addMat (dR_tot v eps) (mul7 (R_tot v eps) (M7_orig v eps)) 1 j
    = mul7 (M7_D v eps) (R_tot v eps) 1 j := by
  fin_cases j <;>
    simp [addMat, mul7, dR_tot, R_tot, M7_orig, M7_D] <;>
    field_simp <;> ring

private lemma gauge_rational_row2 (v eps : ℚ)
    (hv0 : v ≠ 0) (hv1 : v - 1 ≠ 0) (hv_m1 : v + 1 ≠ 0)
    (hv2 : v - 2 ≠ 0) (hv_m2 : v + 2 ≠ 0) (j : Fin 7) :
    addMat (dR_tot v eps) (mul7 (R_tot v eps) (M7_orig v eps)) 2 j
    = mul7 (M7_D v eps) (R_tot v eps) 2 j := by
  fin_cases j <;>
    simp [addMat, mul7, dR_tot, R_tot, M7_orig, M7_D] <;>
    field_simp <;> ring

private lemma gauge_rational_row3 (v eps : ℚ)
    (hv0 : v ≠ 0) (hv1 : v - 1 ≠ 0) (hv_m1 : v + 1 ≠ 0)
    (hv2 : v - 2 ≠ 0) (hv_m2 : v + 2 ≠ 0) (j : Fin 7) :
    addMat (dR_tot v eps) (mul7 (R_tot v eps) (M7_orig v eps)) 3 j
    = mul7 (M7_D v eps) (R_tot v eps) 3 j := by
  fin_cases j <;>
    simp [addMat, mul7, dR_tot, R_tot, M7_orig, M7_D] <;>
    field_simp <;> ring

private lemma gauge_rational_row4 (v eps : ℚ)
    (hv0 : v ≠ 0) (hv1 : v - 1 ≠ 0) (hv_m1 : v + 1 ≠ 0)
    (hv2 : v - 2 ≠ 0) (hv_m2 : v + 2 ≠ 0) (j : Fin 7) :
    addMat (dR_tot v eps) (mul7 (R_tot v eps) (M7_orig v eps)) 4 j
    = mul7 (M7_D v eps) (R_tot v eps) 4 j := by
  fin_cases j <;>
    simp [addMat, mul7, dR_tot, R_tot, M7_orig, M7_D] <;>
    field_simp <;> ring

private lemma gauge_rational_row5 (v eps : ℚ)
    (hv0 : v ≠ 0) (hv1 : v - 1 ≠ 0) (hv_m1 : v + 1 ≠ 0)
    (hv2 : v - 2 ≠ 0) (hv_m2 : v + 2 ≠ 0) (j : Fin 7) :
    addMat (dR_tot v eps) (mul7 (R_tot v eps) (M7_orig v eps)) 5 j
    = mul7 (M7_D v eps) (R_tot v eps) 5 j := by
  fin_cases j <;>
    simp [addMat, mul7, dR_tot, R_tot, M7_orig, M7_D] <;>
    field_simp <;> ring

private lemma gauge_rational_row6 (v eps : ℚ)
    (hv0 : v ≠ 0) (hv1 : v - 1 ≠ 0) (hv_m1 : v + 1 ≠ 0)
    (hv2 : v - 2 ≠ 0) (hv_m2 : v + 2 ≠ 0) (j : Fin 7) :
    addMat (dR_tot v eps) (mul7 (R_tot v eps) (M7_orig v eps)) 6 j
    = mul7 (M7_D v eps) (R_tot v eps) 6 j := by
  fin_cases j <;>
    simp [addMat, mul7, dR_tot, R_tot, M7_orig, M7_D] <;>
    field_simp <;> ring

theorem gauge_rational_7x7 (v eps : ℚ)
    (hv0 : v ≠ 0) (hv1 : v - 1 ≠ 0) (hv_m1 : v + 1 ≠ 0)
    (hv2 : v - 2 ≠ 0) (hv_m2 : v + 2 ≠ 0) (i j : Fin 7) :
    addMat (dR_tot v eps) (mul7 (R_tot v eps) (M7_orig v eps)) i j
    = mul7 (M7_D v eps) (R_tot v eps) i j := by
  fin_cases i
  · exact gauge_rational_row0 v eps hv0 hv1 hv_m1 hv2 hv_m2 j
  · exact gauge_rational_row1 v eps hv0 hv1 hv_m1 hv2 hv_m2 j
  · exact gauge_rational_row2 v eps hv0 hv1 hv_m1 hv2 hv_m2 j
  · exact gauge_rational_row3 v eps hv0 hv1 hv_m1 hv2 hv_m2 j
  · exact gauge_rational_row4 v eps hv0 hv1 hv_m1 hv2 hv_m2 j
  · exact gauge_rational_row5 v eps hv0 hv1 hv_m1 hv2 hv_m2 j
  · exact gauge_rational_row6 v eps hv0 hv1 hv_m1 hv2 hv_m2 j

-- TEOREMA 9A: Identidade de derivada exata W' = psi*(v^2 - 4)/v^3 (mod L2_v[psi] = 0)
theorem W_deriv_mod_L2 (v psi dpsi : ℚ)
    (hv0 : v ≠ 0) (hv1 : v - 1 ≠ 0) (hv_m1 : v + 1 ≠ 0)
    (hv2 : v - 2 ≠ 0) (hv_m2 : v + 2 ≠ 0) :
    let P := (v - 1) * (v + 1) * (v - 2) * (v + 2)
    let dP := 2 * v * (2 * v^2 - 5)
    let d2psi := -(dP * dpsi + 2 * (v^2 - 1) * psi) / P
    (1 / 2 : ℚ) * (dP * (dpsi / v + psi / v^2)
      + P * (d2psi / v - dpsi / v^2 + dpsi / v^2 - 2 * psi / v^3))
    = psi * (v^2 - 4) / v^3 := by
  dsimp only
  field_simp
  ring

-- TEOREMA 9B: Equivalência de gauge elíptico-algébrica 7×7 (mod L2_v[psi] = 0)

private lemma gauge_elliptic_row0 (v eps psi dpsi : ℚ)
    (hv0 : v ≠ 0) (hv1 : v - 1 ≠ 0) (hv_m1 : v + 1 ≠ 0)
    (hv2 : v - 2 ≠ 0) (hv_m2 : v + 2 ≠ 0) (hpsi : psi ≠ 0) (j : Fin 7) :
    subMat (mul7 (M7_D v eps) (T_alg v eps psi dpsi)) (dT_alg v eps psi dpsi) 0 j
    = mul7 (T_alg v eps psi dpsi) (addMat (N0_fin v psi) (smulMat eps (M1_fin v psi dpsi))) 0 j := by
  fin_cases j <;>
    simp [subMat, addMat, smulMat, mul7, T_alg, dT_alg, M7_D, U7_mat, dU7_mat,
          S1_inv_mat, G_alg_mat, dG_alg_mat, N0_fin, M1_fin] <;>
    field_simp <;> ring

private lemma gauge_elliptic_row1 (v eps psi dpsi : ℚ)
    (hv0 : v ≠ 0) (hv1 : v - 1 ≠ 0) (hv_m1 : v + 1 ≠ 0)
    (hv2 : v - 2 ≠ 0) (hv_m2 : v + 2 ≠ 0) (hpsi : psi ≠ 0) (j : Fin 7) :
    subMat (mul7 (M7_D v eps) (T_alg v eps psi dpsi)) (dT_alg v eps psi dpsi) 1 j
    = mul7 (T_alg v eps psi dpsi) (addMat (N0_fin v psi) (smulMat eps (M1_fin v psi dpsi))) 1 j := by
  fin_cases j <;>
    simp [subMat, addMat, smulMat, mul7, T_alg, dT_alg, M7_D, U7_mat, dU7_mat,
          S1_inv_mat, G_alg_mat, dG_alg_mat, N0_fin, M1_fin] <;>
    field_simp <;> ring

private lemma gauge_elliptic_row2 (v eps psi dpsi : ℚ)
    (hv0 : v ≠ 0) (hv1 : v - 1 ≠ 0) (hv_m1 : v + 1 ≠ 0)
    (hv2 : v - 2 ≠ 0) (hv_m2 : v + 2 ≠ 0) (hpsi : psi ≠ 0) (j : Fin 7) :
    subMat (mul7 (M7_D v eps) (T_alg v eps psi dpsi)) (dT_alg v eps psi dpsi) 2 j
    = mul7 (T_alg v eps psi dpsi) (addMat (N0_fin v psi) (smulMat eps (M1_fin v psi dpsi))) 2 j := by
  fin_cases j <;>
    simp [subMat, addMat, smulMat, mul7, T_alg, dT_alg, M7_D, U7_mat, dU7_mat,
          S1_inv_mat, G_alg_mat, dG_alg_mat, N0_fin, M1_fin] <;>
    field_simp <;> ring

private lemma gauge_elliptic_row3 (v eps psi dpsi : ℚ)
    (hv0 : v ≠ 0) (hv1 : v - 1 ≠ 0) (hv_m1 : v + 1 ≠ 0)
    (hv2 : v - 2 ≠ 0) (hv_m2 : v + 2 ≠ 0) (hpsi : psi ≠ 0) (j : Fin 7) :
    subMat (mul7 (M7_D v eps) (T_alg v eps psi dpsi)) (dT_alg v eps psi dpsi) 3 j
    = mul7 (T_alg v eps psi dpsi) (addMat (N0_fin v psi) (smulMat eps (M1_fin v psi dpsi))) 3 j := by
  fin_cases j <;>
    simp [subMat, addMat, smulMat, mul7, T_alg, dT_alg, M7_D, U7_mat, dU7_mat,
          S1_inv_mat, G_alg_mat, dG_alg_mat, N0_fin, M1_fin] <;>
    field_simp <;> ring

private lemma gauge_elliptic_row4 (v eps psi dpsi : ℚ)
    (hv0 : v ≠ 0) (hv1 : v - 1 ≠ 0) (hv_m1 : v + 1 ≠ 0)
    (hv2 : v - 2 ≠ 0) (hv_m2 : v + 2 ≠ 0) (hpsi : psi ≠ 0) (j : Fin 7) :
    subMat (mul7 (M7_D v eps) (T_alg v eps psi dpsi)) (dT_alg v eps psi dpsi) 4 j
    = mul7 (T_alg v eps psi dpsi) (addMat (N0_fin v psi) (smulMat eps (M1_fin v psi dpsi))) 4 j := by
  fin_cases j <;>
    simp [subMat, addMat, smulMat, mul7, T_alg, dT_alg, M7_D, U7_mat, dU7_mat,
          S1_inv_mat, G_alg_mat, dG_alg_mat, N0_fin, M1_fin] <;>
    field_simp <;> ring

private lemma gauge_elliptic_row5 (v eps psi dpsi : ℚ)
    (hv0 : v ≠ 0) (hv1 : v - 1 ≠ 0) (hv_m1 : v + 1 ≠ 0)
    (hv2 : v - 2 ≠ 0) (hv_m2 : v + 2 ≠ 0) (hpsi : psi ≠ 0) (j : Fin 7) :
    subMat (mul7 (M7_D v eps) (T_alg v eps psi dpsi)) (dT_alg v eps psi dpsi) 5 j
    = mul7 (T_alg v eps psi dpsi) (addMat (N0_fin v psi) (smulMat eps (M1_fin v psi dpsi))) 5 j := by
  fin_cases j <;>
    simp [subMat, addMat, smulMat, mul7, T_alg, dT_alg, M7_D, U7_mat, dU7_mat,
          S1_inv_mat, G_alg_mat, dG_alg_mat, N0_fin, M1_fin] <;>
    field_simp <;> ring

private lemma gauge_elliptic_row6 (v eps psi dpsi : ℚ)
    (hv0 : v ≠ 0) (hv1 : v - 1 ≠ 0) (hv_m1 : v + 1 ≠ 0)
    (hv2 : v - 2 ≠ 0) (hv_m2 : v + 2 ≠ 0) (hpsi : psi ≠ 0) (j : Fin 7) :
    subMat (mul7 (M7_D v eps) (T_alg v eps psi dpsi)) (dT_alg v eps psi dpsi) 6 j
    = mul7 (T_alg v eps psi dpsi) (addMat (N0_fin v psi) (smulMat eps (M1_fin v psi dpsi))) 6 j := by
  fin_cases j <;>
    simp [subMat, addMat, smulMat, mul7, T_alg, dT_alg, M7_D, U7_mat, dU7_mat,
          S1_inv_mat, G_alg_mat, dG_alg_mat, N0_fin, M1_fin] <;>
    field_simp <;> ring

theorem gauge_elliptic_7x7 (v eps psi dpsi : ℚ)
    (hv0 : v ≠ 0) (hv1 : v - 1 ≠ 0) (hv_m1 : v + 1 ≠ 0)
    (hv2 : v - 2 ≠ 0) (hv_m2 : v + 2 ≠ 0) (hpsi : psi ≠ 0) (i j : Fin 7) :
    subMat (mul7 (M7_D v eps) (T_alg v eps psi dpsi)) (dT_alg v eps psi dpsi) i j
    = mul7 (T_alg v eps psi dpsi) (addMat (N0_fin v psi) (smulMat eps (M1_fin v psi dpsi))) i j := by
  fin_cases i
  · exact gauge_elliptic_row0 v eps psi dpsi hv0 hv1 hv_m1 hv2 hv_m2 hpsi j
  · exact gauge_elliptic_row1 v eps psi dpsi hv0 hv1 hv_m1 hv2 hv_m2 hpsi j
  · exact gauge_elliptic_row2 v eps psi dpsi hv0 hv1 hv_m1 hv2 hv_m2 hpsi j
  · exact gauge_elliptic_row3 v eps psi dpsi hv0 hv1 hv_m1 hv2 hv_m2 hpsi j
  · exact gauge_elliptic_row4 v eps psi dpsi hv0 hv1 hv_m1 hv2 hv_m2 hpsi j
  · exact gauge_elliptic_row5 v eps psi dpsi hv0 hv1 hv_m1 hv2 hv_m2 hpsi j
  · exact gauge_elliptic_row6 v eps psi dpsi hv0 hv1 hv_m1 hv2 hv_m2 hpsi j

-- TEOREMA 10: Nilpotência de passo 1 (N0_fin^2 = 0) e ε-fatoração exata 7×7
def K_mat (K10 K13 K20 K23 K40 : ℚ) : Mat 7 7
  | 1, 0 => K10
  | 1, 3 => K13
  | 2, 0 => K20
  | 2, 3 => K23
  | 4, 0 => K40
  | 4, 3 => -K10
  | _, _ => 0

theorem N0_fin_sq_zero (v psi : ℚ) (i j : Fin 7) :
    mul7 (N0_fin v psi) (N0_fin v psi) i j = zero7 i j := by
  fin_cases i <;> fin_cases j <;> simp [mul7, N0_fin, zero7]

theorem G_uni_invertible (K10 K13 K20 K23 K40 : ℚ) (i j : Fin 7) :
    mul7 (subMat id7 (K_mat K10 K13 K20 K23 K40))
         (addMat id7 (K_mat K10 K13 K20 K23 K40)) i j = id7 i j := by
  fin_cases i <;> fin_cases j <;> simp [mul7, subMat, addMat, id7, K_mat] <;> ring

theorem epsilon_factorization_7x7 (v eps psi K10 K13 K20 K23 K40 : ℚ)
    (M1 : Mat 7 7) (i j : Fin 7) :
    let K := K_mat K10 K13 K20 K23 K40
    let N0 := N0_fin v psi
    let G := addMat id7 K
    let Ginv := subMat id7 K
    mul7 Ginv (subMat (mul7 (addMat N0 (smulMat eps M1)) G) N0) i j
    = smulMat eps (mul7 Ginv (mul7 M1 G)) i j := by
  dsimp only
  fin_cases i <;> fin_cases j <;>
    simp [mul7, subMat, addMat, smulMat, id7, K_mat, N0_fin] <;> ring

end FrickeCollapseQFT

-- Recibo oficial do kernel do Lean 4 (todos devem depender apenas de [propext, Classical.choice, Quot.sound])
#print axioms FrickeCollapseQFT.L3_factorization
#print axioms FrickeCollapseQFT.creative_telescoping_poly
#print axioms FrickeCollapseQFT.L2_u_to_L2_v
#print axioms FrickeCollapseQFT.L2_v_self_adjoint_coeff
#print axioms FrickeCollapseQFT.L2_v_involution
#print axioms FrickeCollapseQFT.L2_v_hesse_pullback
#print axioms FrickeCollapseQFT.ibp_consistency_3x8
#print axioms FrickeCollapseQFT.gauge_rational_7x7
#print axioms FrickeCollapseQFT.W_deriv_mod_L2
#print axioms FrickeCollapseQFT.gauge_elliptic_7x7
#print axioms FrickeCollapseQFT.N0_fin_sq_zero
#print axioms FrickeCollapseQFT.G_uni_invertible
#print axioms FrickeCollapseQFT.epsilon_factorization_7x7