import Mathlib.Tactic.Abel
import Uniruledness.AbelianCover.ToricSectionQuotientCech

/-!
# The linear Čech differentials on restricted branch sections
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (R : Type*) [CommRing R] {e : InvariantDivisor}
variable (σ : ToricSection R e) (d : InvariantDivisor)

def toricSectionQuotientCechDZeroLinear : ToricSectionQuotientCechZero R σ →ₗ[R] ToricSectionQuotientCechOne R σ where
  toFun := toricSectionQuotientCechDZero R σ d
  map_add' x y := by
    funext i j
    simp only [toricSectionQuotientCechDZero, Pi.add_apply, map_add, mul_add]
    abel
  map_smul' t x := by
    funext i j
    simp only [toricSectionQuotientCechDZero, Pi.smul_apply, RingHom.id_apply, map_smul,
      smul_sub]
    let B := ToricSectionQuotientRing R σ {i, j} i (by simp)
    have hMul (a b : B) : a * (t • b) = t • (a * b) := by
      rw [Algebra.smul_def t b, Algebra.smul_def t (a * b)]
      ac_rfl
    rw [hMul]

set_option maxHeartbeats 1800000 in
def toricSectionQuotientCechDOneLinear : ToricSectionQuotientCechOne R σ →ₗ[R] ToricSectionQuotientCechTwo R σ where
  toFun := toricSectionQuotientCechDOne R σ d
  map_add' x y := by
    funext i j k
    simp only [toricSectionQuotientCechDOne, Pi.add_apply, map_add, mul_add]
    abel
  map_smul' t x := by
    funext i j k
    simp only [toricSectionQuotientCechDOne, Pi.smul_apply, RingHom.id_apply, map_smul,
      smul_sub, smul_add]
    let B := ToricSectionQuotientRing R σ {i, j, k} i (by simp)
    have hMul (a b : B) : a * (t • b) = t • (a * b) := by
      rw [Algebra.smul_def t b, Algebra.smul_def t (a * b)]
      ac_rfl
    rw [hMul]

variable {ι : Type*}

/-- Degree-zero differential for a family of branch residue complexes. -/
def toricSectionQuotientCechFamilyDZero (s : ι → ToricSection R e) :
    (∀ i, ToricSectionQuotientCechZero R (s i)) →ₗ[R] (∀ i, ToricSectionQuotientCechOne R (s i)) :=
  LinearMap.pi (fun i => (toricSectionQuotientCechDZeroLinear R (s i) d).comp (LinearMap.proj i))

/-- Degree-one differential for a family of branch residue complexes. -/
def toricSectionQuotientCechFamilyDOne (s : ι → ToricSection R e) :
    (∀ i, ToricSectionQuotientCechOne R (s i)) →ₗ[R] (∀ i, ToricSectionQuotientCechTwo R (s i)) :=
  LinearMap.pi (fun i => (toricSectionQuotientCechDOneLinear R (s i) d).comp (LinearMap.proj i))

theorem toricSectionQuotientCechFamilyDOne_comp_zero (s : ι → ToricSection R e)
    (x : ∀ i, ToricSectionQuotientCechZero R (s i)) :
    toricSectionQuotientCechFamilyDOne R d s (toricSectionQuotientCechFamilyDZero R d s x) = 0 :=
  funext fun i => toricSectionQuotientCechDOne_comp_zero R (s i) d (x i)

end

end Uniruledness.AbelianCover
