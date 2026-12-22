import Uniruledness.AbelianCover.CotangentCechFamilyDecomposition

/-!
# The linear map on degree-one Čech cohomology induced by a cochain map
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable {K : Type u} [CommRing K] {L₀ L₁ : Type u} [CompleteLattice L₀] [CompleteLattice L₁]
variable {P : L₀ᵒᵖ ⥤ ModuleCat.{u} K} {Q : L₁ᵒᵖ ⥤ ModuleCat.{u} K}
variable {I J : Type} [DecidableEq I] [DecidableEq J]
variable {U : I → L₀} {V : J → L₁}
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

set_option maxHeartbeats 3400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The map on first cohomology is determined by the degree-one
component of the cochain map. -/
theorem modulePresheafCechHOneMap_eq_of_one_eq
    (G : modulePresheafCechComplex P U ⟶ modulePresheafCechComplex Q V)
    (h : F.τ₂ = G.τ₂) :
    modulePresheafCechHOneMap F = modulePresheafCechHOneMap G := by
  apply LinearMap.ext
  intro z
  let b := cechOneBoundaries (modulePresheafCechDifferentialZero P U)
    (modulePresheafCechDifferentialOne P U) (modulePresheafCech_square P U)
  obtain ⟨x, rfl⟩ := b.range.mkQ_surjective z
  change modulePresheafCechHOneMap F (Submodule.Quotient.mk x) =
    modulePresheafCechHOneMap G (Submodule.Quotient.mk x)
  rw [modulePresheafCechHOneMap_apply_mk, modulePresheafCechHOneMap_apply_mk]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  exact congrArg (fun a => a x.val) h

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Composition of cochain maps gives composition on first Čech cohomology. -/
theorem modulePresheafCechHOneMap_comp
    {L₂ : Type u} [CompleteLattice L₂] {S : L₂ᵒᵖ ⥤ ModuleCat.{u} K}
    {L : Type} [DecidableEq L] {W : L → L₂}
    (G : modulePresheafCechComplex Q V ⟶ modulePresheafCechComplex S W) :
    modulePresheafCechHOneMap (F ≫ G) = (modulePresheafCechHOneMap G).comp (modulePresheafCechHOneMap F) := by
  apply LinearMap.ext
  intro z
  let b := cechOneBoundaries (modulePresheafCechDifferentialZero P U)
    (modulePresheafCechDifferentialOne P U) (modulePresheafCech_square P U)
  obtain ⟨x, rfl⟩ := b.range.mkQ_surjective z
  change modulePresheafCechHOneMap (F ≫ G) (Submodule.Quotient.mk x) =
    modulePresheafCechHOneMap G (modulePresheafCechHOneMap F (Submodule.Quotient.mk x))
  simp only [modulePresheafCechHOneMap_apply_mk]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem modulePresheafCechHOneMap_id :
    modulePresheafCechHOneMap (𝟙 (modulePresheafCechComplex P U)) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  let b := cechOneBoundaries (modulePresheafCechDifferentialZero P U)
    (modulePresheafCechDifferentialOne P U) (modulePresheafCech_square P U)
  obtain ⟨x, rfl⟩ := b.range.mkQ_surjective z
  change modulePresheafCechHOneMap (𝟙 (modulePresheafCechComplex P U)) (Submodule.Quotient.mk x) =
    Submodule.Quotient.mk x
  rw [modulePresheafCechHOneMap_apply_mk]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem modulePresheafCechHOneMap_natTrans_comp
    {S : L₀ᵒᵖ ⥤ ModuleCat.{u} K} {Q' : L₀ᵒᵖ ⥤ ModuleCat.{u} K}
    (η : P ⟶ S) (θ : S ⟶ Q') :
    modulePresheafCechHOneMap (modulePresheafCechMap (η ≫ θ) U) =
      (modulePresheafCechHOneMap (modulePresheafCechMap θ U)).comp
        (modulePresheafCechHOneMap (modulePresheafCechMap η U)) := by
  let A := modulePresheafCechMap η U
  let B := modulePresheafCechMap θ U
  apply (modulePresheafCechHOneMap_eq_of_one_eq _ (A ≫ B) ?_).trans (modulePresheafCechHOneMap_comp A B)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i j
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem modulePresheafCechHOneMap_natTrans_id :
    modulePresheafCechHOneMap (modulePresheafCechMap (𝟙 P) U) = LinearMap.id := by
  let A := 𝟙 (modulePresheafCechComplex P U)
  apply (modulePresheafCechHOneMap_eq_of_one_eq _ A ?_).trans modulePresheafCechHOneMap_id
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i j
  rfl

end

end Uniruledness.AbelianCover
