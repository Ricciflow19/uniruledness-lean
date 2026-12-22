import Uniruledness.AbelianCover.GlobalSectionFramePullbackCoefficients
import Uniruledness.AbelianCover.SchemeLineFrameRestrictChart
import Uniruledness.AbelianCover.AffineChartLocalOrder

/-!
# Affine coordinates of global line sections and their generic germs
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

noncomputable section

universe u

variable {X : Scheme.{u}} {A : CommRingCat.{u}} (q : Spec A ⟶ X)
    [IsOpenImmersion q] (M : X.Modules) (E : M.restrict q ≅ structureModule (Spec A))

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Reading a section in the section frame of an affine chart agrees
with reading its coordinate under the original module trivialization. -/
theorem affineLineFrameSectionCoefficient (s : Γ(M,⊤)) :
    (q.appIso ⊤).hom (X.presheaf.map (eqToHom q.image_top_eq_opensRange).op
      (lineFrameGlobalCoefficient (schemeLineFrameOfOpenImmersionTrivialization M q E) s)) =
    E.hom.app ⊤ (restrictSection q M s) := by
  let F := schemeLineFrameOfOpenImmersionTrivialization M q E
  let W := q ''ᵁ (⊤ : (Spec A).Opens)
  let j : op W ⟶ op q.opensRange := (eqToHom q.image_top_eq_opensRange.symm).op
  let k : op q.opensRange ⟶ op W := (eqToHom q.image_top_eq_opensRange).op
  let a := lineFrameGlobalCoefficient F s
  let b : Γ(X,W) := X.presheaf.map k a
  let e := E.inv.app ⊤ (1 : Γ(Spec A,⊤))
  let B := (M.restrictAppIso q ⊤).hom
  let t := B e
  have hBack (x : Γ(M,W)) : M.presheaf.map k (M.presheaf.map j x) = x := by
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,
      show j ≫ k = 𝟙 (op W) from Subsingleton.elim _ _,M.presheaf.map_id,ConcreteCategory.id_apply]
  have hA := lineFrameGlobalCoefficient_spec F s
  change a • M.presheaf.map j t = moduleSectionRestriction M le_top s at hA
  have hB := congrArg (fun x => M.presheaf.map k x) hA
  change M.val.map k (a • M.presheaf.map j t) =
    M.presheaf.map k (moduleSectionRestriction M le_top s) at hB
  rw [M.val.map_smul] at hB
  change b • M.presheaf.map k (M.presheaf.map j t) =
    M.presheaf.map k (M.presheaf.map (homOfLE (le_top : q.opensRange ≤ ⊤)).op s) at hB
  rw [hBack,← ConcreteCategory.comp_apply,← Functor.map_comp] at hB
  have hRes : b • t = B (restrictSection q M s) := by
    exact hB
  have hB' : (q.appIso ⊤).hom b • e = restrictSection q M s := by
    apply (ConcreteCategory.bijective_of_isIso B).injective
    exact (M.smul_restrictAppIso_hom_apply q ⊤ ((q.appIso ⊤).hom b) e).trans
      ((congrArg (· • t) ((q.appIso ⊤).hom_inv_id_apply b)).trans hRes)
  have hOne : E.hom.app ⊤ e = (1 : Γ(Spec A,⊤)) :=
    congrArg (fun m : structureModule (Spec A) ⟶ structureModule (Spec A) =>
      m.app ⊤ (1 : Γ(Spec A,⊤))) E.inv_hom_id
  have hC := congrArg (E.hom.app ⊤) hB'
  rw [Scheme.Modules.Hom.app_smul,hOne] at hC
  change (q.appIso ⊤).hom b * (1 : Γ(Spec A,⊤)) = _ at hC
  rw [mul_one] at hC
  exact hC

/-- The same coordinate formula using the trivialization on the
actual open range of the affine chart. -/
theorem affineLineFrameSectionCoordinate (s : Γ(M,⊤)) :
    (Scheme.ΓSpecIso A).hom
      (q.appLE q.opensRange ⊤ (by rw [← q.image_top_eq_opensRange,q.preimage_image_eq])
        (lineFrameGlobalCoefficient
          (schemeLineFrameOfTrivialization M q.opensRange
            (schemeLineTrivializationOfSubopen M q E q.opensRange le_rfl)) s)) =
      specSectionCoordinate E (restrictSection q M s) := by
  let F := schemeLineFrameOfOpenImmersionTrivialization M q E
  let G := schemeLineFrameOfTrivialization M q.opensRange
    (schemeLineTrivializationOfSubopen M q E q.opensRange le_rfl)
  have hV := schemeLineTrivializationOfSubopen_sectionValue M q E q.opensRange le_rfl
  have hFrame : G.sectionValue = F.sectionValue := by simpa [G,F,moduleSectionRestriction] using hV
  have hCoeff : lineFrameGlobalCoefficient G s = lineFrameGlobalCoefficient F s := by
    apply lineFrameGlobalCoefficient_eq
    rw [hFrame]
    exact lineFrameGlobalCoefficient_spec F s
  change (Scheme.ΓSpecIso A).hom (q.appLE q.opensRange ⊤ _ (lineFrameGlobalCoefficient G s)) = _
  rw [hCoeff]
  have hMap : X.presheaf.map (eqToHom q.image_top_eq_opensRange).op ≫ (q.appIso ⊤).hom =
      q.appLE q.opensRange ⊤ (by rw [← q.image_top_eq_opensRange,q.preimage_image_eq]) := by
    rw [Scheme.Hom.appIso_hom',Scheme.Hom.map_appLE]
  rw [← hMap,ConcreteCategory.comp_apply,affineLineFrameSectionCoefficient]
  rfl

end

end Uniruledness.AbelianCover
