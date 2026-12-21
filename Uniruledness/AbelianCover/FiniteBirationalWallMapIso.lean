import Uniruledness.AbelianCover.FiniteTypeCurveTranscendenceDimension
import Uniruledness.AbelianCover.WallCechOpens

/-!
# Finite birational maps to a geometric projective line are isomorphisms
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
variable (f : X ⟶ Y) [IsFinite f] [IsDominant f]
variable {A : CommRingCat.{u}} (i : Spec A ⟶ Y) [IsOpenImmersion i] [Nonempty (Spec A)]
variable [IsDomain A] [IsIntegrallyClosed A]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a normal affine chart, a finite dominant map inducing an
isomorphism of function fields is an isomorphism of coordinate rings. -/
theorem finiteDominantChartRingMap_bijective_of_functionField_surjective
    (hF : Function.Surjective (dominantFunctionFieldMap f)) :
    Function.Bijective (finiteChartRingMap f i) := by
  let B := finiteChartSourceRing f i
  letI : IsDomain B := finiteChartSourceRing_isDomain f i
  let k := finiteChartSourceInclusion f i
  letI : Nonempty (Spec B) := inferInstance
  let r := finiteChartRingMap f i
  let F := X.functionField
  let E := RingEquiv.ofBijective (dominantFunctionFieldMap f).hom
    ⟨(dominantFunctionFieldMap f).hom.injective,hF⟩
  letI : Algebra A B := r.hom.toAlgebra
  letI : Module.Finite A B := RingHom.finite_algebraMap.mp (finiteChartRingMap_finite f i)
  letI : Algebra B F := (affineChartFunctionFieldMap k).hom.toAlgebra
  letI : IsFractionRing B F := affineChartFunctionFieldMap_isFractionRing k
  letI : Algebra A Y.functionField := (affineChartFunctionFieldMap i).hom.toAlgebra
  letI : IsFractionRing A Y.functionField := affineChartFunctionFieldMap_isFractionRing i
  letI : Algebra A F := ((algebraMap B F).comp (algebraMap A B)).toAlgebra
  letI : IsScalarTower A B F := IsScalarTower.of_algebraMap_eq' rfl
  let G : Y.functionField ≃ₐ[A] F :=
    { E with commutes' := fun a =>
        (ConcreteCategory.congr_hom (finiteChartFunctionFieldMap f i) a).symm }
  letI : IsFractionRing A F := IsFractionRing.of_algEquiv G
  refine ⟨finiteChartRingMap_injective f i,fun b => ?_⟩
  have hInt : _root_.IsIntegral A (algebraMap B F b) :=
    (Algebra.IsIntegral.isIntegral b).algebraMap
  obtain ⟨a,ha⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed A) hInt
  refine ⟨a,IsFractionRing.injective B F ?_⟩
  exact ha

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual morphism of the inverse image of a normal affine chart
is an isomorphism in the finite birational case. -/
theorem finiteDominantRestrict_isIso_of_functionField_surjective
    (hF : Function.Surjective (dominantFunctionFieldMap f)) :
    IsIso (f ∣_ finiteChartTargetOpen i) := by
  let U := finiteChartTargetOpen i
  let V := f ⁻¹ᵁ U
  let hU := finiteChartTargetOpen_isAffine i
  let hV := finiteChartSourceOpen_isAffine f i
  letI : IsIso (finiteChartRingMap f i) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (finiteDominantChartRingMap_bijective_of_functionField_surjective f i hF)
  letI : IsIso ((affineChartCoordinates i).hom ≫ f.app U) := inferInstanceAs (IsIso (finiteChartRingMap f i))
  letI : IsIso (f.app U) := IsIso.of_isIso_comp_left (affineChartCoordinates i).hom (f.app U)
  have hComp : hV.isoSpec.inv ≫ (f ∣_ U) = Spec.map (f.app U) ≫ hU.isoSpec.inv := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc,morphismRestrict_ι,← Category.assoc,
      Category.assoc (Spec.map (f.app U)) hU.isoSpec.inv U.ι]
    change hV.fromSpec ≫ f = Spec.map (f.app U) ≫ hU.fromSpec
    simpa only [Scheme.Hom.appLE_eq_app] using
      (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl).symm
  letI : IsIso (hV.isoSpec.inv ≫ (f ∣_ U)) := hComp.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_left hV.isoSpec.inv (f ∣_ U)

variable (K : Type u) [Field K] (w : WallIndex)

local instance finiteBirationalWallIntegral : IsIntegral (wallCurve K w) := wallCurve_isIntegral K w
local instance finiteBirationalWallChart (e : Fin 2) : IsOpenImmersion (wallAffineChart K w e) :=
  wallAffineChart_isOpenImmersion K w e

/-- A finite dominant map to the actual projective-line wall whose
function-field pullback is surjective is an isomorphism. -/
theorem finiteBirationalWallMap_isIso (p : X ⟶ wallCurve K w) [IsFinite p] [IsDominant p]
    (hF : Function.Surjective (dominantFunctionFieldMap p)) : IsIso p := by
  apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme) (wallAffineCechOpen K w)
    (wallAffineCechOpen_iSup K w)).mpr
  intro e
  change IsIso (p ∣_ wallAffineCechOpen K w e)
  have h := finiteDominantRestrict_isIso_of_functionField_surjective p (wallAffineChart K w e) hF
  unfold finiteChartTargetOpen at h
  rw [Scheme.Hom.image_top_eq_opensRange] at h
  exact h

end

end Uniruledness.AbelianCover
