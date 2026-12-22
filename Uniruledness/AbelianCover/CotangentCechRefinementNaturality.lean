import Uniruledness.AbelianCover.CotangentCechCoverRefinement
import Uniruledness.AbelianCover.SchemeModuleCechGlobalSections

/-!
# Čech refinement commutes with coefficient maps and global sections
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable {K : Type u} [CommRing K] {I J : Type} [DecidableEq I] [DecidableEq J]

section Coefficients

variable {L : Type u} [CompleteLattice L]
variable (U : I → L) (V : J → L) (φ : J → I) (h : ∀ j, V j ≤ U (φ j))
variable {P Q : Lᵒᵖ ⥤ ModuleCat.{u} K} (η : P ⟶ Q)

set_option backward.isDefEq.respectTransparency false in
theorem modulePresheafCechRefinementRes_natural {S : Finset I} {T : Finset J}
    (e : S ⊆ T.image φ) (x : ModulePresheafCechSection P U S) :
    modulePresheafCechRefinementRes Q U V φ h e (η.app (op (S.inf U)) x) =
      η.app (op (T.inf V)) (modulePresheafCechRefinementRes P U V φ h e x) := by
  have d : T.inf V ≤ S.inf U := by
    apply Finset.le_inf
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (e hi)
    exact (Finset.inf_le hj).trans (h j)
  exact ConcreteCategory.congr_hom (η.naturality (homOfLE d).op).symm x

set_option backward.isDefEq.respectTransparency false in
theorem modulePresheafCechRefinement_natural_zero (x : ModulePresheafCechZero P U) :
    (modulePresheafCechRefinement Q U V φ h).τ₁ ((modulePresheafCechMap η U).τ₁ x) =
      (modulePresheafCechMap η V).τ₁ ((modulePresheafCechRefinement P U V φ h).τ₁ x) := by
  funext j
  exact modulePresheafCechRefinementRes_natural U V φ h η
    (S := {φ j}) (T := {j}) (by simp) (x (φ j))

set_option backward.isDefEq.respectTransparency false in
theorem modulePresheafCechRefinement_natural_one (x : ModulePresheafCechOne P U) :
    (modulePresheafCechRefinement Q U V φ h).τ₂ ((modulePresheafCechMap η U).τ₂ x) =
      (modulePresheafCechMap η V).τ₂ ((modulePresheafCechRefinement P U V φ h).τ₂ x) := by
  funext j k
  exact modulePresheafCechRefinementRes_natural U V φ h η
    (S := {φ j, φ k}) (T := {j, k}) (by simp) (x (φ j) (φ k))

end Coefficients

variable {X : Scheme.{u}}
variable (U : I → X.Opens) (V : J → X.Opens) (φ : J → I) (h : ∀ j, V j ≤ U (φ j))

set_option backward.isDefEq.respectTransparency false in
theorem schemeModuleCechGlobalSectionsEquiv_refinement (f : X ⟶ Spec (CommRingCat.of K))
    (M : X.Modules) (hU : iSup U = ⊤) (hV : iSup V = ⊤)
    (z : (schemeModuleGroundPresheaf K f M).obj (op ⊤)) :
    (modulePresheafCechRefinement (schemeModuleGroundPresheaf K f M) U V φ h).τ₁
      (schemeModuleCechGlobalSectionsEquiv K f M U hU z).val =
      (schemeModuleCechGlobalSectionsEquiv K f M V hV z).val := by
  funext j
  let P := schemeModuleGroundPresheaf K f M
  let S := ({φ j} : Finset I).inf U
  let T := ({j} : Finset J).inf V
  have d : T ≤ S := by simpa only [S, T, Finset.inf_singleton] using h j
  change P.map (homOfLE d).op (P.map (homOfLE (le_top : S ≤ ⊤)).op z) =
    P.map (homOfLE (le_top : T ≤ ⊤)).op z
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

end

end Uniruledness.AbelianCover
