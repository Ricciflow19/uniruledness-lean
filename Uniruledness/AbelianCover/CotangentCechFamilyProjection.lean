import Uniruledness.AbelianCover.CotangentCechHOneMap

/-!
# Projections to split character presheaves and their Čech classes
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

private def sectionAssemblyEquiv (U : X.Opensᵒᵖ) : (∀ a, (Q a).obj U) ≃ₗ[K] P.obj U :=
  LinearEquiv.ofBijective (modulePresheafFamilyAssembly P Q j U) (h U)

set_option maxHeartbeats 4700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem sectionAssemblyEquiv_natural {U V : X.Opensᵒᵖ}
    (i : U ⟶ V) (x : ∀ a, (Q a).obj U) :
    sectionAssemblyEquiv P Q j h V (fun a => (Q a).map i (x a)) =
      P.map i (sectionAssemblyEquiv P Q j h U x) := by
  change modulePresheafFamilyAssembly P Q j V (fun a => (Q a).map i (x a)) =
    (P.map i).hom (modulePresheafFamilyAssembly P Q j U x)
  simp only [modulePresheafFamilyAssembly, linearFamilyAssembly_apply, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact ConcreteCategory.congr_hom ((j a).naturality i) (x a)

set_option maxHeartbeats 4300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The projection onto a direct summand is natural in the open. -/
def modulePresheafFamilyProjection (a : A) : P ⟶ Q a where
  app U := ModuleCat.ofHom ((LinearMap.proj a).comp (sectionAssemblyEquiv P Q j h U).symm.toLinearMap)
  naturality U V i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let E := sectionAssemblyEquiv P Q j h U
    let F := sectionAssemblyEquiv P Q j h V
    have he : F.symm (P.map i x) = fun a => (Q a).map i (E.symm x a) := by
      apply F.injective
      rw [LinearEquiv.apply_symm_apply]
      exact (congrArg (fun y => P.map i y) (E.apply_symm_apply x)).symm.trans
        (sectionAssemblyEquiv_natural P Q j h i (E.symm x)).symm
    exact congrFun he a

set_option maxHeartbeats 5400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Projection back to a summand is a left inverse to its inclusion. -/
theorem modulePresheafFamilyProjection_comp_inclusion (a : A) :
    j a ≫ modulePresheafFamilyProjection P Q j h a = 𝟙 (Q a) := by
  classical
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let z (b : A) : (Q b).obj U := if H : a = b then H ▸ x else 0
  let E := sectionAssemblyEquiv P Q j h U
  have hz : E z = (j a).app U x := by
    change modulePresheafFamilyAssembly P Q j U z = _
    simp only [modulePresheafFamilyAssembly, linearFamilyAssembly_apply]
    rw [Finset.sum_eq_single a]
    · simp [z]
    · intro b _ hb
      simp [z, Ne.symm hb]
    · simp
  change (E.symm ((j a).app U x)) a = x
  rw [← hz, E.symm_apply_apply]
  simp [z]

set_option maxHeartbeats 6600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Reassembling the projected sections gives the original section. -/
theorem modulePresheafFamilyProjection_reassemble (U : X.Opensᵒᵖ) (x : P.obj U) :
    (∑ a, (j a).app U ((modulePresheafFamilyProjection P Q j h a).app U x)) = x := by
  let E := sectionAssemblyEquiv P Q j h U
  change (∑ a, (j a).app U (E.symm x a)) = x
  have hE := E.apply_symm_apply x
  change modulePresheafFamilyAssembly P Q j U (E.symm x) = x at hE
  simpa only [modulePresheafFamilyAssembly, linearFamilyAssembly_apply] using hE

end

end Uniruledness.AbelianCover
