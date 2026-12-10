import Uniruledness.AbelianCover.CotangentCechFamilyDecomposition

/-!
# Pointwise comparison on affine intersections gives a Čech isomorphism
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable {K : Type u} [CommRing K] {X : Scheme.{u}}
variable {Index : Type} [DecidableEq Index]
variable {P Q : X.Opensᵒᵖ ⥤ ModuleCat.{u} K} (α : P ⟶ Q) (U : Index → X.Opens)

set_option maxHeartbeats 4900000 in
set_option backward.isDefEq.respectTransparency false in
/-- A presheaf map that is bijective on the finite intersections of a
cover gives an isomorphism on its first Čech cohomology. -/
def modulePresheafCechHOneEquivOfSectionwiseBijective
    (h : ∀ J : Finset Index, J.Nonempty →
      Function.Bijective (α.app (op (J.inf U)))) :
    ModulePresheafCechHOne P U ≃ₗ[K] ModulePresheafCechHOne Q U := by
  let e (J : Finset Index) (hJ : J.Nonempty) :
      ModulePresheafCechSection P U J ≃ₗ[K] ModulePresheafCechSection Q U J :=
    LinearEquiv.ofBijective (α.app (op (J.inf U))).hom (h J hJ)
  let E₀ : ModulePresheafCechZero P U ≃ₗ[K] ModulePresheafCechZero Q U :=
    LinearEquiv.piCongrRight fun i => e {i} ⟨i, by simp⟩
  let E₁ : ModulePresheafCechOne P U ≃ₗ[K] ModulePresheafCechOne Q U :=
    LinearEquiv.piCongrRight fun i => LinearEquiv.piCongrRight fun j => e {i, j} ⟨i, by simp⟩
  let E₂ : ModulePresheafCechTwo P U ≃ₗ[K] ModulePresheafCechTwo Q U :=
    LinearEquiv.piCongrRight (fun i => LinearEquiv.piCongrRight (fun j =>
      LinearEquiv.piCongrRight (fun k => e {i, j, k} ⟨i, by simp⟩)))
  let m := modulePresheafCechMap α U
  exact cechHOneEquivOfChain
    (modulePresheafCechDifferentialZero P U) (modulePresheafCechDifferentialOne P U)
    (modulePresheafCechDifferentialZero Q U) (modulePresheafCechDifferentialOne Q U)
    (modulePresheafCech_square P U) (modulePresheafCech_square Q U) E₀ E₁ E₂
    (fun x => (ConcreteCategory.congr_hom m.comm₁₂ x).symm)
    (fun x => (ConcreteCategory.congr_hom m.comm₂₃ x).symm)

end

end Uniruledness.AbelianCover
