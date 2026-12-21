import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Finiteness of normalization of finitely generated domains in characteristic zero
-/

namespace Uniruledness.AbelianCover

noncomputable section

/-- For a finitely generated domain over a characteristic-zero field,
its normalization in its field of fractions is finite. Noether
normalization reduces this to finiteness of the integral closure of
a polynomial ring in a finite separable extension. -/
theorem finitelyGeneratedDomain_integralClosure_finite
    (k A F : Type*) [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Field F] [Algebra A F] [IsFractionRing A F] :
    Module.Finite A (integralClosure A F) := by
  obtain ⟨n,g,hg,hfinite⟩ := exists_finite_inj_algHom_of_fg k A
  let B := MvPolynomial (Fin n) k
  let L := FractionRing B
  let C := integralClosure A F
  letI : Algebra B A := g.toRingHom.toAlgebra
  letI : Module.Finite B A := RingHom.finite_algebraMap.mp hfinite
  letI : Algebra B F := ((algebraMap A F).comp g.toRingHom).toAlgebra
  letI : IsScalarTower B A F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hBF : Function.Injective (algebraMap B F) := (IsFractionRing.injective A F).comp hg
  letI : Algebra L F := (IsFractionRing.lift hBF : L →+* F).toAlgebra
  letI : IsScalarTower B L F := IsScalarTower.of_algebraMap_eq (fun b =>
    (IsFractionRing.lift_algebraMap hBF b).symm)
  letI : Module.IsTorsionFree B A := Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  have hrank : Module.finrank L F = Module.finrank B A := IsFractionRing.finrank_eq B L A F
  letI : FiniteDimensional L F := FiniteDimensional.of_finrank_pos (hrank.symm ▸ Module.finrank_pos)
  letI : Algebra.IsIntegral B A := inferInstance
  letI : Algebra B C := ((algebraMap A C).comp g.toRingHom).toAlgebra
  letI : IsScalarTower B A C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower B C F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsIntegralClosure C B F :=
    ⟨Subtype.val_injective,fun {x} => by
      constructor
      · intro hx
        exact ⟨⟨x,hx.tower_top⟩,rfl⟩
      · rintro ⟨y,rfl⟩
        exact isIntegral_trans (R := B) (A := A) (y : F) y.property⟩
  letI : Module.Finite B C := IsIntegralClosure.finite B L F C
  exact Module.Finite.of_restrictScalars_finite B A C

end

end Uniruledness.AbelianCover
