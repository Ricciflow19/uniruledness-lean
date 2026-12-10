import Uniruledness.AbelianCover.CotangentCechFamilyProjection

/-!
# Reassembling split character classes on Čech cohomology
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators

universe u

noncomputable section

variable {K : Type u} [CommRing K] {X : Scheme.{u}} {A : Type*} [Fintype A]
variable (P : X.Opensᵒᵖ ⥤ ModuleCat.{u} K)
variable (Q : A → X.Opensᵒᵖ ⥤ ModuleCat.{u} K) (j : ∀ a, Q a ⟶ P)
variable (h : ∀ U, Function.Bijective (modulePresheafFamilyAssembly P Q j U))
variable {I : Type} [DecidableEq I] (U : I → X.Opens)

/-- Inclusion of a presheaf summand into the cohomology of the whole family. -/
def modulePresheafCechHOneFamilyInclusion (a : A) :
    ModulePresheafCechHOne (Q a) U →ₗ[K] ModulePresheafCechHOne P U :=
  modulePresheafCechHOneMap (modulePresheafCechMap (j a) U)

/-- Projection to a presheaf summand on first Čech cohomology. -/
def modulePresheafCechHOneFamilyProjection (a : A) :
    ModulePresheafCechHOne P U →ₗ[K] ModulePresheafCechHOne (Q a) U :=
  modulePresheafCechHOneMap (modulePresheafCechMap (modulePresheafFamilyProjection P Q j h a) U)

set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every first Čech class is the sum of the images of its projected classes. -/
theorem modulePresheafCechHOneFamily_reassemble (x : ModulePresheafCechHOne P U) :
    (∑ a, modulePresheafCechHOneFamilyInclusion P Q j U a
      (modulePresheafCechHOneFamilyProjection P Q j h U a x)) = x := by
  let B := cechOneBoundaries (modulePresheafCechDifferentialZero P U)
    (modulePresheafCechDifferentialOne P U) (modulePresheafCech_square P U)
  obtain ⟨z, rfl⟩ := B.range.mkQ_surjective x
  let J (a : A) := modulePresheafCechMap (j a) U
  let R (a : A) := modulePresheafCechMap (modulePresheafFamilyProjection P Q j h a) U
  let x (a : A) := modulePresheafCechCyclesOneMap (J a) (modulePresheafCechCyclesOneMap (R a) z)
  have hmk (a : A) :
      modulePresheafCechHOneFamilyInclusion P Q j U a
        (modulePresheafCechHOneFamilyProjection P Q j h U a (Submodule.Quotient.mk z)) =
      B.range.mkQ (x a) := by
    change modulePresheafCechHOneMap (J a) (modulePresheafCechHOneMap (R a) (Submodule.Quotient.mk z)) =
      Submodule.Quotient.mk (x a)
    rw [modulePresheafCechHOneMap_apply_mk, modulePresheafCechHOneMap_apply_mk]
  have hz : (∑ a, x a) = z := by
    apply Subtype.ext
    funext i k
    let W := op (({i, k} : Finset I).inf U)
    let e : ModulePresheafCechOne P U →ₗ[K] P.obj W :=
      { toFun := fun t => t i k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let ι := (modulePresheafCechDifferentialOne P U).ker.subtype
    change e (ι (∑ a, x a)) = z.val i k
    rw [ι.map_sum, e.map_sum]
    exact modulePresheafFamilyProjection_reassemble P Q j h W (z.val i k)
  calc
    _ = ∑ a, B.range.mkQ (x a) := Finset.sum_congr rfl (fun a _ => hmk a)
    _ = B.range.mkQ (∑ a, x a) := (map_sum B.range.mkQ x Finset.univ).symm
    _ = _ := congrArg B.range.mkQ hz

end

end Uniruledness.AbelianCover
