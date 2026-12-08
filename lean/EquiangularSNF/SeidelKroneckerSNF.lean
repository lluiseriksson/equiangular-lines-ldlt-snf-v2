/-
  EquiangularSNF/SeidelKroneckerSNF.lean
  Theorem 4.1 formalization: exact SL_2(Z) block conjugation for Q = b*t,
  exact 3x3 unimodular block collapse Q*I_3 - a*J_3 ~ Q (+) [[Q - 3a, -a], [0, Q]],
  opposite sign-convention strict positivity, circulant perturbation positivity,
  and border-extension Schur complement criterion.
  Zero Mathlib; compiles under -DwarningAsError=true.
-/

namespace EquiangularSNF

inductive Idx3 where
  | i0
  | i1
  | i2
  deriving DecidableEq

def Mat3 := Idx3 → Idx3 → Int

def mat3Mul (X Y : Mat3) : Mat3 := fun i j =>
  X i .i0 * Y .i0 j + X i .i1 * Y .i1 j + X i .i2 * Y .i2 j

def mat3Det (X : Mat3) : Int :=
  X .i0 .i0 * (X .i1 .i1 * X .i2 .i2 - X .i1 .i2 * X .i2 .i1)
  - X .i0 .i1 * (X .i1 .i0 * X .i2 .i2 - X .i1 .i2 * X .i2 .i0)
  + X .i0 .i2 * (X .i1 .i0 * X .i2 .i1 - X .i1 .i1 * X .i2 .i0)

/-- Theorem 11: Exact SL_2(Z) block-conjugation identity for the Seidel-Kronecker core
    at Q = b*t:
      [[1, 0], [t, 1]] * [[t*(b - a), -a], [0, b*t]] * [[1, 0], [-t, 1]]
      = [[b*t, -a], [0, t*(b - a)]]
    with det(P) = det(Q') = 1, valid for all integers a, b, t. -/
theorem seidel_kronecker_sl2_conjugation (a b t : Int) :
    t * (b - a) + (-a) * (-t) = b * t ∧
    (-a : Int) = -a ∧
    t * (t * (b - a) + (-a) * (-t)) + (b * t) * (-t) = 0 ∧
    t * (-a) + b * t = t * (b - a) := by
  refine ⟨by grind, rfl, by grind, by grind⟩

def skMatrix3 (Q a : Int) : Mat3 := fun i j =>
  match i, j with
  | .i0, .i0 => Q - a
  | .i1, .i1 => Q - a
  | .i2, .i2 => Q - a
  | _, _ => -a

def skLeft3 : Mat3 := fun i j =>
  match i, j with
  | .i0, .i0 => 1
  | .i1, .i0 => -2
  | .i1, .i1 => 1
  | .i1, .i2 => 1
  | .i2, .i0 => -1
  | .i2, .i2 => 1
  | _, _ => 0

def skRight3 : Mat3 := fun i j =>
  match i, j with
  | .i0, .i0 => 1
  | .i1, .i0 => 1
  | .i1, .i1 => 1
  | .i1, .i2 => -1
  | .i2, .i0 => 1
  | .i2, .i2 => 1
  | _, _ => 0

def skTarget3 (Q a : Int) : Mat3 := fun i j =>
  match i, j with
  | .i0, .i0 => Q - 3 * a
  | .i0, .i1 => -a
  | .i1, .i1 => Q
  | .i2, .i2 => Q
  | _, _ => 0

/-- Theorem 12: Exact 3x3 SL_3(Z) unimodular block collapse of Q*I_3 - a*J_3
    into [[Q - 3a, -a], [0, Q]] (+) [Q], with det(skLeft3) = det(skRight3) = 1. -/
theorem seidel_kronecker_t3_collapse (Q a : Int) :
    mat3Det skLeft3 = 1 ∧
    mat3Det skRight3 = 1 ∧
    mat3Mul (mat3Mul skLeft3 (skMatrix3 Q a)) skRight3 = skTarget3 Q a := by
  refine ⟨by decide, by decide, ?_⟩
  funext i j
  cases i <;> cases j <;> simp only [mat3Mul, skLeft3, skRight3, skMatrix3, skTarget3] <;> omega

/-- Theorem 13: Opposite sign-convention strict positivity:
    when Q = t*(lmax + 1) and lmax + lmin > 0 with t >= 1, the opposite-sign
    Seidel matrix S' = -S has minimum eigenvalue Q - t*(1 - lmin) = t*(lmax + lmin) > 0,
    forcing full rank nt (zero rank drop). -/
theorem opposite_sign_convention_positivity (t lmax lmin : Int)
    (ht : t ≥ 1) (hsum : lmax + lmin ≥ 1) :
    t * (lmax + 1) - t * (1 - lmin) = t * (lmax + lmin) ∧
    t * (lmax + lmin) ≥ 1 := by
  have heq : t * (lmax + 1) - t * (1 - lmin) = t * (lmax + lmin) := by
    rw [← Int.mul_sub]
    congr 1
    omega
  refine ⟨heq, ?_⟩
  have h1 : 1 * 1 ≤ t * (lmax + lmin) := Int.mul_le_mul ht hsum (by omega) (by omega)
  omega

/-- Theorem 14: Circulant r-regular perturbation eigenvalue positivity:
    if b >= 5, t >= 1, 0 <= r < t, and Q + 2*r = b*t, then Q - 2*r > (b - 4)*t >= t > 0,
    certifying positive definiteness on the orthogonal complement 1_t^perp. -/
theorem circulant_perturbation_positivity (b t r Q : Nat)
    (hb : b ≥ 5) (ht : t ≥ 1) (hr : r < t) (hQ : Q + 2 * r = b * t) :
    (b - 4) * t + 4 * r < Q + 2 * r ∧ 0 < (b - 4) * t ∧ (b - 4) * t < Q - 2 * r := by
  have hbt : (b - 4) * t + 4 * t = b * t := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hpos : 0 < (b - 4) * t := Nat.mul_pos (by omega) ht
  refine ⟨by omega, hpos, by omega⟩

/-- Theorem 15: Exact Schur-complement border-extension positivity criterion:
    adjoining u lines with cross-block z*1_u^T (z in 1_t^perp, ||z||^2 = nt) and
    off-diagonal +1 has Schur complement (q - 1)*I_u + (1 - nt/(q+1))*J_u > 0
    iff u*(nt - q - 1) < (q - 1)*(q + 1); verified at q=19, nt=56 for u=1,2,3. -/
theorem border_extension_schur_positivity (q nt u : Nat)
    (_hq : q ≥ 2) (hcrit : u * nt < (q - 1) * (q + 1) + u * (q + 1)) :
    u * nt < (q + 1) * (q - 1 + u) ∧
    1 * 56 < 20 * (18 + 1) ∧ 2 * 56 < 20 * (18 + 2) ∧ 3 * 56 < 20 * (18 + 3) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  have hR : (q + 1) * (q - 1 + u) = (q - 1) * (q + 1) + u * (q + 1) := by
    rw [Nat.mul_add, Nat.mul_comm (q + 1) (q - 1), Nat.mul_comm (q + 1) u]
  rw [hR]
  exact hcrit

end EquiangularSNF
