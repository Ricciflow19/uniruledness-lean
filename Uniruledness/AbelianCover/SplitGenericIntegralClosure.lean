import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Integral closure in a split generic algebra
-/

namespace Uniruledness.AbelianCover

variable (A F : Type*) [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] (ι : Type*) [Fintype ι]

/-- Coordinatewise inclusion of the base ring in its fraction field. -/
def splitGenericInclusion : (ι → A) →+* (ι → F) where
  toFun a i := algebraMap A F (a i)
  map_one' := funext fun _ => map_one _
  map_mul' a b := funext fun i => map_mul _ (a i) (b i)
  map_zero' := funext fun _ => map_zero _
  map_add' a b := funext fun i => map_add _ (a i) (b i)

private theorem splitGenericInclusion_comp :
    (splitGenericInclusion A F ι).comp (algebraMap A (ι → A)) = algebraMap A (ι → F) := by
  ext a i
  simp [splitGenericInclusion]

set_option backward.isDefEq.respectTransparency false in
/-- Integrality in a finite product of fraction fields is equivalent to
having every coordinate in the integrally closed base. -/
theorem isIntegral_splitGeneric_iff [IsIntegrallyClosed A] {x : ι → F} :
    IsIntegral A x ↔ ∃ a, splitGenericInclusion A F ι a = x := by
  classical
  constructor
  · intro hx
    have hA : IsIntegrallyClosedIn A F :=
      (isIntegrallyClosed_iff_isIntegrallyClosedIn F).mp inferInstance
    have h (i : ι) : ∃ a : A, algebraMap A F a = x i :=
      (isIntegrallyClosedIn_iff.mp hA).2 (hx.map (Pi.evalAlgHom A (fun _ : ι => F) i))
    choose a ha using h
    exact ⟨a, funext ha⟩
  · rintro ⟨a, rfl⟩
    let g : (ι → A) →ₐ[A] (ι → F) :=
      { splitGenericInclusion A F ι with
        commutes' r := DFunLike.congr_fun (splitGenericInclusion_comp A F ι) r }
    let _ : Module.Finite A (ι → A) := Module.Finite.of_basis (Pi.basisFun A ι)
    exact (Algebra.IsIntegral.isIntegral (R := A) a).map g

set_option backward.isDefEq.respectTransparency false in
/-- The product of copies of a normal domain is its integral closure inside
the corresponding product of its fraction field. -/
noncomputable def splitGenericIntegralClosureEquiv [IsIntegrallyClosed A] :
    integralClosure A (ι → F) ≃ₐ[A] (ι → A) := by
  letI : Algebra (ι → A) (ι → F) := (splitGenericInclusion A F ι).toAlgebra
  letI : SMul (ι → A) (ι → F) := (splitGenericInclusion A F ι).toAlgebra.toSMul
  letI : IsScalarTower A (ι → A) (ι → F) :=
    IsScalarTower.of_algebraMap_eq' (splitGenericInclusion_comp A F ι).symm
  letI : IsIntegralClosure (ι → A) A (ι → F) :=
    ⟨fun a b hab => funext fun i =>
      IsFractionRing.injective A F (congrFun hab i), isIntegral_splitGeneric_iff A F ι⟩
  exact IsIntegralClosure.equiv A (integralClosure A (ι → F)) (ι → F) (ι → A)

end Uniruledness.AbelianCover
