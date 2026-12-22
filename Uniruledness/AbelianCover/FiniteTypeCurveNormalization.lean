import Uniruledness.AbelianCover.FiniteTypeCurveNormalizationAffine
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic

/-!
# The finite normal model of an integral curve
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] {X : Scheme.{u}} [IsIntegral X]
  (g : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType g]

include K g in
set_option backward.isDefEq.respectTransparency false in
/-- The normalization in the original function field is finite for
an integral scheme locally of finite type over a characteristic-zero field. -/
theorem finiteTypeNormalizationMap_finite :
    IsFinite (fieldNormalizationMap X X.functionField) := by
  let I := {U : X.affineOpens // Nonempty U.val}
  let U (i : I) : X.affineOpens := i.val
  have hCover : ⨆ i, (U i : X.Opens) = ⊤ := by
    apply le_antisymm le_top
    intro x _
    apply Opens.mem_iSup.mpr
    obtain ⟨_, ⟨V,hV,rfl⟩,hx,_⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨⟨⟨V,hV⟩,⟨⟨x,hx⟩⟩⟩,hx⟩
  let f := fieldNormalizationMap X X.functionField
  apply (HasAffineProperty.iff_of_iSup_eq_top (P := @IsFinite) (f := f) U hCover).mpr
  intro i
  let V : X.Opens := U i
  have hV : IsAffineOpen V := (U i).property
  letI : Nonempty V := i.property
  refine ⟨hV.preimage f,?_⟩
  have hApp := (finiteTypeNormalization_affine_finite_normal K g V hV).1
  have e := arrowResLEAppIso f V (f ⁻¹ᵁ V) le_rfl
  rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appLE_eq_app] at e
  exact (RingHom.finite_respectsIso.arrow_mk_iso_iff e).mpr hApp

include K g in
set_option backward.isDefEq.respectTransparency false in
/-- The actual stalks of the normalization are integrally closed. -/
theorem finiteTypeNormalization_stalk_normal (y : fieldNormalization X X.functionField) :
    IsIntegrallyClosed ((fieldNormalization X X.functionField).presheaf.stalk y) := by
  let f := fieldNormalizationMap X X.functionField
  let x := f y
  obtain ⟨_, ⟨U,hU,rfl⟩,hx,_⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  letI : Nonempty U := ⟨⟨x,hx⟩⟩
  let V := f ⁻¹ᵁ U
  let hV := hU.preimage f
  have hy : y ∈ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    exact hx
  obtain ⟨p,rfl⟩ := hy
  letI : Nonempty V := ⟨⟨hV.fromSpec p,affineOpen_fromSpec_mem hV p⟩⟩
  let B := Γ(fieldNormalization X X.functionField,V)
  letI : IsIntegrallyClosed B := (finiteTypeNormalization_affine_finite_normal K g U hU).2
  letI : IsDomain B := inferInstance
  letI : p.asIdeal.IsPrime := p.isPrime
  letI : IsIntegrallyClosed (Localization.AtPrime p.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors
  letI : Algebra B ((fieldNormalization X X.functionField).presheaf.stalk (hV.fromSpec p)) :=
    ((fieldNormalization X X.functionField).presheaf.germ V (hV.fromSpec p)
      (affineOpen_fromSpec_mem hV p)).hom.toAlgebra
  exact IsIntegrallyClosed.of_equiv (affineOpenStalkAlgEquivLocalization hV p).toRingEquiv.symm

/-- A finite scheme morphism is strictly monotone in the specialization
orders, since its fibers have no nontrivial specialization relations. -/
theorem finiteSchemeMap_strictMono {A B : Scheme.{u}} (f : A ⟶ B) [IsFinite f] :
    StrictMono f := by
  intro a b hab
  have hs : b ⤳ a := Scheme.le_iff_specializes.mp hab.1
  have hle : f a ≤ f b := Scheme.le_iff_specializes.mpr (hs.map f.continuous)
  refine ⟨hle,fun hrev => ?_⟩
  have hEq : f a = f b := inseparable_iff_eq.mp
    ((Scheme.le_iff_specializes.mp hrev).antisymm (Scheme.le_iff_specializes.mp hle))
  have hab' : b = a := (f.isDiscrete_preimage_singleton (f b)).eq_of_specializes hs rfl hEq
  exact hab.2 (hab' ▸ le_rfl)

/-- The codimension of a point does not increase under a finite
scheme map. -/
theorem finiteSchemeMap_coheight_le {A B : Scheme.{u}} (f : A ⟶ B) [IsFinite f] (x : A) :
    coheight x ≤ coheight (f x) :=
  coheight_le_coheight_apply_of_strictMono f (finiteSchemeMap_strictMono f) x

include K g in
/-- The normalization of an integral curve still has dimension at
most one. -/
theorem finiteTypeNormalization_coheight_le_one (hDim : ∀ x : X, coheight x ≤ 1)
    (y : fieldNormalization X X.functionField) : coheight y ≤ 1 := by
  let f := fieldNormalizationMap X X.functionField
  letI : IsFinite f := finiteTypeNormalizationMap_finite K g
  exact (finiteSchemeMap_coheight_le f y).trans (hDim (f y))

end

end Uniruledness.AbelianCover
