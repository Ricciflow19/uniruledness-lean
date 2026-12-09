import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Uniruledness.AbelianCover.ToricBoundaryResidueWeights

/-!
# Dimensions of the toric residue coefficient spaces
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

/-- Laurent weights that can occur in boundary residue sections. -/
def BoundaryResidueIndex (k : ℤ) :=
  {p : Fin 6 × Ray // boundaryResidueWeight k p.1 p.2}

private def boundaryResidueIndexPositive (k : ℤ) (hk : 0 < k) :
    BoundaryResidueIndex k ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨(0, ⟨0, 0, 0⟩),
    (boundaryResidueWeight_iff k hk.le 0 _).mpr ⟨rfl, Or.inl rfl⟩⟩
  left_inv p := by
    obtain ⟨hm, ha⟩ := (boundaryResidueWeight_iff k hk.le p.val.1 p.val.2).mp p.property
    exact Subtype.ext (Prod.ext (ha.resolve_right (ne_of_gt hk)).symm hm.symm)
  right_inv p := Subsingleton.elim _ _

variable (F : Type*) [Field F]

/-- The positive negative-H boundary residue coefficients have a single
degree of freedom, supported on the exceptional boundary. -/
theorem positiveBoundaryResidueCoefficients_finrank (k : ℤ) (hk : 0 < k) :
    Module.finrank F (BoundaryResidueIndex k →₀ F) = 1 := by
  let e : (BoundaryResidueIndex k →₀ F) ≃ₗ[F] (PUnit.{1} →₀ F) :=
    Finsupp.domLCongr (boundaryResidueIndexPositive k hk)
  rw [e.finrank_eq, Module.finrank_finsupp_self] <;> decide

/-- Constant logarithmic coefficients give the six boundary residues by
pairing with the six primitive rays. -/
def toricConstantResidueMap : (Fin 3 → F) →ₗ[F] (Fin 6 → F) :=
  LinearMap.pi (fun a =>
    ((ray a).x : F) • LinearMap.proj 0 +
      ((ray a).y : F) • LinearMap.proj 1 +
      ((ray a).z : F) • LinearMap.proj 2)

theorem toricConstantResidueMap_injective : Function.Injective (toricConstantResidueMap F) := by
  intro x y h
  funext j
  fin_cases j
  · simpa [toricConstantResidueMap, ray, v0] using congrFun h (0 : Fin 6)
  · simpa [toricConstantResidueMap, ray, v2] using congrFun h (2 : Fin 6)
  · simpa [toricConstantResidueMap, ray, v3] using congrFun h (3 : Fin 6)

/-- For the untwisted cotangent calculation, the quotient of the six
constant residues by the three constant logarithmic directions has
dimension three. -/
theorem toricConstantResidueQuotient_finrank :
    Module.finrank F ((Fin 6 → F) ⧸ (toricConstantResidueMap F).range) = 3 := by
  let f := toricConstantResidueMap F
  let e : (Fin 3 → F) ≃ₗ[F] f.range :=
    LinearEquiv.ofInjective f (toricConstantResidueMap_injective F)
  have hRange : Module.finrank F f.range = 3 := by
    rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have h := f.range.finrank_quotient_add_finrank
  rw [hRange, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  exact Nat.add_right_cancel (h.trans (show 3 + 3 = 6 by decide).symm)

end Uniruledness.AbelianCover
