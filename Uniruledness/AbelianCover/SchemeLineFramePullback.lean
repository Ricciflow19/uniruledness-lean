import Uniruledness.AbelianCover.CotangentCechLineFrames
import Uniruledness.AbelianCover.SchemeModuleSectionPullbackSquare

/-!
# Line trivializations and section generators on preimage opens
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable {X Y : Scheme.{u}}

theorem preimage_ι_self_eq_top (U : X.Opens) : U.ι ⁻¹ᵁ U = ⊤ := by
  exact (congrArg (fun W : X.Opens => U.ι ⁻¹ᵁ W) U.ι_image_top).symm.trans
    (U.ι.preimage_image_eq ⊤)

set_option maxHeartbeats 5200000 in
set_option backward.isDefEq.respectTransparency false in
theorem schemeModuleSectionRestrictOpen_top (M : X.Modules) (U : X.Opens) (s : Γ(M, U)) :
    schemeModuleSectionChangeOpen (M := M.restrict U.ι) (preimage_ι_self_eq_top U)
      (moduleRes M (U.ι.image_preimage_le U) s) =
      M.presheaf.map (eqToHom U.ι_image_top).op s := by
  let T := U.ι ⁻¹ᵁ U
  let a : op U ⟶ op (U.ι ''ᵁ T) := (homOfLE (U.ι.image_preimage_le U)).op
  let b : op (U.ι ''ᵁ T) ⟶ op (U.ι ''ᵁ (⊤ : U.toScheme.Opens)) :=
    eqToHom (congrArg (fun V : U.toScheme.Opens => op (U.ι ''ᵁ V)) (preimage_ι_self_eq_top U))
  have h :
      (M.restrict U.ι).presheaf.map (eqToHom (congrArg op (preimage_ι_self_eq_top U))) =
        M.presheaf.map b := by
    apply congrArg M.presheaf.map
    exact Subsingleton.elim _ _
  change (M.restrict U.ι).presheaf.map (eqToHom (congrArg op (preimage_ι_self_eq_top U)))
      (M.presheaf.map a s) = _
  rw [h]
  exact (ConcreteCategory.congr_hom (M.presheaf.map_comp a b) s).symm.trans
    (congrArg (fun j => M.presheaf.map j s) (Subsingleton.elim (a ≫ b) (eqToHom U.ι_image_top).op))

set_option backward.isDefEq.respectTransparency false in
theorem schemeLineFrameOfTrivialization_generator_top (M : X.Modules) (U : X.Opens)
    (E : M.restrict U.ι ≅ structureModule U.toScheme) :
    schemeModuleSectionChangeOpen (M := M.restrict U.ι) (preimage_ι_self_eq_top U)
      (moduleRes M (U.ι.image_preimage_le U) (schemeLineFrameOfTrivialization M U E).sectionValue) =
      E.inv.app ⊤ (1 : Γ(U.toScheme, ⊤)) := by
  rw [schemeModuleSectionRestrictOpen_top, schemeLineFrameOfTrivialization_sectionValue,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact ConcreteCategory.congr_hom (M.presheaf.map_id (op (U.ι ''ᵁ (⊤ : U.toScheme.Opens)))) _

variable (p : Y ⟶ X) (M : X.Modules)

/-- Pull a trivialization on an open back to the inverse-image open. -/
def schemeLineTrivializationPullback (U : X.Opens) (E : M.restrict U.ι ≅ structureModule U.toScheme) :
    ((Scheme.Modules.pullback p).obj M).restrict (p ⁻¹ᵁ U).ι ≅ structureModule (p ⁻¹ᵁ U).toScheme :=
  schemeModulePullbackRestrictSquareIso p (p ∣_ U) U.ι (p ⁻¹ᵁ U).ι
    (by rw [morphismRestrict_ι]) M ≪≫ pullbackFrame (p ∣_ U) E

/-- Section frames of the pullback line module over the preimage opens. -/
def schemeLineFramePullback (U : X.Opens) (E : M.restrict U.ι ≅ structureModule U.toScheme) :
    SchemeLineFrame ((Scheme.Modules.pullback p).obj M) (p ⁻¹ᵁ U) :=
  schemeLineFrameOfTrivialization _ (p ⁻¹ᵁ U) (schemeLineTrivializationPullback p M U E)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The generator attached to the pulled-back trivialization is
the pullback of the original generator as a section. -/
theorem schemeLineFramePullback_sectionValue (U : X.Opens)
    (E : M.restrict U.ι ≅ structureModule U.toScheme) :
    schemeModuleSectionPullback p M (schemeLineFrameOfTrivialization M U E).sectionValue =
      (schemeLineFramePullback p M U E).sectionValue := by
  let V := p ⁻¹ᵁ U
  let i := U.ι
  let j := V.ι
  let q := p ∣_ U
  let P := (Scheme.Modules.pullback p).obj M
  let h : j ≫ p = q ≫ i := by
    change V.ι ≫ p = (p ∣_ U) ≫ U.ι
    rw [morphismRestrict_ι]
  let G := schemeModulePullbackRestrictSquareIso p q i j h M
  let F := pullbackFrame q E
  let E' := G ≪≫ F
  let s := (schemeLineFrameOfTrivialization M U E).sectionValue
  let t := schemeModuleSectionPullback p M s
  let t' := (schemeLineFramePullback p M U E).sectionValue
  let hU := preimage_ι_self_eq_top U
  let hV := preimage_ι_self_eq_top V
  let hQ : q ⁻¹ᵁ (⊤ : U.toScheme.Opens) = ⊤ := by simp
  let hT : (q ≫ i) ⁻¹ᵁ U = ⊤ := (congrArg (fun W : U.toScheme.Opens => q ⁻¹ᵁ W) hU).trans hQ
  let a := moduleRes M (i.image_preimage_le U) s
  let b := moduleRes P (j.image_preimage_le V) t
  have ha : schemeModuleSectionChangeOpen hU a = E.inv.app ⊤ (1 : Γ(U.toScheme, ⊤)) :=
    schemeLineFrameOfTrivialization_generator_top M U E
  have hA : schemeModuleSectionChangeOpen hT (schemeModuleSectionPullback q (M.restrict i) a) =
      F.inv.app ⊤ (1 : Γ(V.toScheme, ⊤)) := by
    rw [show schemeModuleSectionChangeOpen hT (schemeModuleSectionPullback q (M.restrict i) a) =
      schemeModuleSectionChangeOpen hQ
        (schemeModuleSectionChangeOpen (congrArg (fun W : U.toScheme.Opens => q ⁻¹ᵁ W) hU)
          (schemeModuleSectionPullback q (M.restrict i) a)) from
      (schemeModuleSectionChangeOpen_trans _ _ _).symm,
      schemeModuleSectionPullback_changeOpen q (M.restrict i) hU a, ha, schemeModuleSectionPullback_trivialization,
      schemeModuleSectionChangeOpen_natural, schemeModuleSectionChangeOpen_one]
  have hs := schemeModuleSectionPullback_restrictSquare p q i j h M s
  have hsTop := congrArg (schemeModuleSectionChangeOpen hT) hs
  change schemeModuleSectionChangeOpen hT
      (schemeModuleSectionChangeOpen (congrArg (fun a : V.toScheme ⟶ X => a ⁻¹ᵁ U) h)
        (G.hom.app ((j ≫ p) ⁻¹ᵁ U) b)) =
    schemeModuleSectionChangeOpen hT (schemeModuleSectionPullback q (M.restrict i) a) at hsTop
  rw [schemeModuleSectionChangeOpen_trans, schemeModuleSectionChangeOpen_natural, hA] at hsTop
  have hB : schemeModuleSectionChangeOpen hV b = E'.inv.app ⊤ (1 : Γ(V.toScheme, ⊤)) := by
    apply (ConcreteCategory.bijective_of_isIso (G.hom.app ⊤)).injective
    have hInv : E'.inv ≫ G.hom = F.inv := by simp [E']
    exact hsTop.trans (congrArg (fun φ => φ.app ⊤ (1 : Γ(V.toScheme, ⊤))) hInv).symm
  have hTarget : schemeModuleSectionChangeOpen hV (moduleRes P (j.image_preimage_le V) t') =
      E'.inv.app ⊤ (1 : Γ(V.toScheme, ⊤)) :=
    schemeLineFrameOfTrivialization_generator_top P V E'
  let r := P.presheaf.map (eqToHom V.ι_image_top).op
  apply (ConcreteCategory.bijective_of_isIso r).injective
  exact (schemeModuleSectionRestrictOpen_top P V t).symm.trans
    (hB.trans (hTarget.symm.trans (schemeModuleSectionRestrictOpen_top P V t')))

end

end Uniruledness.AbelianCover
