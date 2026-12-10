import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.Sheafify
import Uniruledness.AppendixA.ModuleGlobalFrames

/-!
# Detecting an isomorphism after module sheafification on an open basis
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

noncomputable section

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9300000 in
set_option backward.isDefEq.respectTransparency false in
/-- A morphism of presheaves of scheme modules that is bijective on
a basis of opens becomes an isomorphism after sheafification. -/
theorem schemeModule_sheafification_isIso_of_basis {X : Scheme.{u}}
    {B : Set X.Opens} (hB : Opens.IsBasis B)
    {P Q : X.PresheafOfModules} (α : P ⟶ Q)
    (hα : ∀ U ∈ B, Function.Bijective (α.app (op U))) :
    IsIso ((PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).map α) := by
  let R := X.ringCatSheaf
  let J := Opens.grothendieckTopology (TopCat.of X)
  let β := (PresheafOfModules.toPresheaf R.obj).map α
  let G := CategoryTheory.presheafToSheaf J AddCommGrpCat.{u}
  let γ := G.map β
  have h (U : X.Opens) (hU : U ∈ B) : Function.Bijective (β.app (op U)) := hα U hU
  have hStalk (x : X) : Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map β) := by
    refine ⟨TopCat.Presheaf.stalkFunctor_map_injective_of_isBasis hB (fun U hU => (h U hU).injective) x, ?_⟩
    intro z
    obtain ⟨U, hxU, hU, b, rfl⟩ := TopCat.Presheaf.exists_mem_germ_eq_of_isBasis hB Q.presheaf x z
    obtain ⟨a, ha⟩ := (h U hU).surjective b
    refine ⟨TopCat.Presheaf.germ P.presheaf U x hxU a, ?_⟩
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU β a).trans
      (congrArg (fun y => TopCat.Presheaf.germ Q.presheaf U x hxU y) ha)
  letI (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map γ.1) := by
    let S := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
    letI : IsIso ((forget AddCommGrpCat.{u}).map (S.map β)) := (isIso_iff_bijective _).mpr (hStalk x)
    letI : IsIso (S.map β) := isIso_of_reflects_iso _ (forget AddCommGrpCat.{u})
    let ηP := CategoryTheory.toSheafify J P.presheaf
    let ηQ := CategoryTheory.toSheafify J Q.presheaf
    letI : IsIso (S.map ηP) := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ P.presheaf
    letI : IsIso (S.map ηQ) := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ Q.presheaf
    have hNat : β ≫ ηQ = ηP ≫ γ.1 := (CategoryTheory.sheafificationAdjunction J AddCommGrpCat.{u}).unit.naturality β
    have hs := congrArg (fun φ => S.map φ) hNat
    simp only [Functor.map_comp] at hs
    letI : IsIso (S.map ηP ≫ S.map γ.1) := hs ▸ inferInstanceAs (IsIso (S.map β ≫ S.map ηQ))
    exact IsIso.of_isIso_comp_left (S.map ηP) (S.map γ.1)
  letI : IsIso γ := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso γ
  let φ := (PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).map α
  letI : IsIso ((Scheme.Modules.toPresheaf X).map φ) := Functor.map_isIso (TopCat.Sheaf.forget _ _) γ
  exact isIso_of_reflects_iso φ (Scheme.Modules.toPresheaf X)

end

end Uniruledness.AbelianCover
