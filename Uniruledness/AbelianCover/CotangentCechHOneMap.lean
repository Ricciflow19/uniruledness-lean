import Uniruledness.AbelianCover.CotangentCechFamilyDecomposition

/-!
# The linear map on degree-one Čech cohomology induced by a cochain map
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable {K : Type u} [CommRing K] {X Y : Scheme.{u}}
variable {P : X.Opensᵒᵖ ⥤ ModuleCat.{u} K} {Q : Y.Opensᵒᵖ ⥤ ModuleCat.{u} K}
variable {I J : Type} [DecidableEq I] [DecidableEq J]
variable {U : I → X.Opens} {V : J → Y.Opens}
variable (F : modulePresheafCechComplex P U ⟶ modulePresheafCechComplex Q V)

set_option maxHeartbeats 4400000 in
set_option backward.isDefEq.respectTransparency false in
/-- A cochain map restricts to a map of degree-one cocycles. -/
def modulePresheafCechCyclesOneMap :
    (modulePresheafCechDifferentialOne P U).ker →ₗ[K] (modulePresheafCechDifferentialOne Q V).ker := by
  let d := modulePresheafCechDifferentialOne P U
  let e := modulePresheafCechDifferentialOne Q V
  refine (F.τ₂.hom.domRestrict d.ker).codRestrict e.ker fun x => ?_
  have hx : d x.val = 0 := x.property
  have he : e (F.τ₂.hom x.val) = F.τ₃.hom (d x.val) := ConcreteCategory.congr_hom F.comm₂₃ x.val
  exact he.trans ((congrArg F.τ₃.hom hx).trans F.τ₃.hom.map_zero)

set_option maxHeartbeats 4400000 in
set_option backward.isDefEq.respectTransparency false in
/-- A cochain map descends to first Čech cohomology. -/
def modulePresheafCechHOneMap : ModulePresheafCechHOne P U →ₗ[K] ModulePresheafCechHOne Q V := by
  let d₀ := modulePresheafCechDifferentialZero P U
  let d₁ := modulePresheafCechDifferentialOne P U
  let e₀ := modulePresheafCechDifferentialZero Q V
  let e₁ := modulePresheafCechDifferentialOne Q V
  let bU := cechOneBoundaries d₀ d₁ (modulePresheafCech_square P U)
  let bV := cechOneBoundaries e₀ e₁ (modulePresheafCech_square Q V)
  let A := modulePresheafCechCyclesOneMap F
  refine bU.range.liftQ (bV.range.mkQ.comp A) ?_
  rintro _ ⟨x, rfl⟩
  apply LinearMap.mem_ker.mpr
  change Submodule.Quotient.mk (A (bU x)) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨F.τ₁ x, Subtype.ext ?_⟩
  exact ConcreteCategory.congr_hom F.comm₁₂ x

/-- The induced map applies the cochain map to a cocycle representative. -/
theorem modulePresheafCechHOneMap_apply_mk (x : (modulePresheafCechDifferentialOne P U).ker) :
    modulePresheafCechHOneMap F (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (modulePresheafCechCyclesOneMap F x) :=
  rfl

end

end Uniruledness.AbelianCover
