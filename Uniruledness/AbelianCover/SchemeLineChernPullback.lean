import Uniruledness.AbelianCover.AffineCoverCotangentDerivedPullback
import Uniruledness.AbelianCover.SchemeLineDerivedChernClass
import Uniruledness.AbelianCover.SchemeLineFramePullback

/-!
# Pullback of first Chern classes of actual framed line modules
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] {X Y : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of K)) (p : Y ⟶ X)
variable {I : Type} [DecidableEq I] (U : I → X.Opens)
variable (M : X.Modules) (E : ∀ i, M.restrict (U i).ι ≅ structureModule (U i).toScheme)

private abbrev V := fun i => p ⁻¹ᵁ U i
private abbrev R := schemeSectionsOver K f
private abbrev S := schemeSectionsOver K (p ≫ f)
private abbrev N := (Scheme.Modules.pullback p).obj M
private abbrev B (i : I) := schemeLineFrameOfTrivialization M (U i) (E i)
private abbrev D (i : I) := schemeLineFramePullback p M (U i) (E i)

private def cechPairSectionPullback (T : Finset I) :
    (R K f).obj (op (T.inf U)) →ₐ[K] (S K f p).obj (op (T.inf (V p U))) :=
  let e := eqToHom (congrArg op (schemePreimage_cechInf p U T))
  ((S K f p).map e).hom.comp ((schemeSectionsOverPullback K f p).app (op (T.inf U))).hom

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem schemeLineFrameTransitions_pullback_unit (i j : I) :
    (schemeLineFrameTransitions (N p M) (V p U) (D p U M E) K (p ≫ f)).unit i j =
      Units.map (cechPairSectionPullback K f p U {i, j}).toMonoidHom
        ((schemeLineFrameTransitions M U (B U M E) K f).unit i j) := by
  let T : Finset I := {i, j}
  let W := T.inf U
  let W' := T.inf (V p U)
  let hW : p ⁻¹ᵁ W = W' := schemePreimage_cechInf p U T
  let e := eqToHom (congrArg op hW)
  have hi : W ≤ U i := Finset.inf_le (by simp [T])
  have hj : W ≤ U j := Finset.inf_le (by simp [T])
  have hi' : W' ≤ p ⁻¹ᵁ U i := Finset.inf_le (by simp [T])
  have hj' : W' ≤ p ⁻¹ᵁ U j := Finset.inf_le (by simp [T])
  let a : Γ(X, W) := ((schemeLineFrameTransitions M U (B U M E) K f).unit i j).val
  let b : Γ(Y, W') := ((schemeLineFrameTransitions (N p M) (V p U) (D p U M E) K (p ≫ f)).unit i j).val
  have hOld : a • moduleSectionRestriction M hi (B U M E i).sectionValue =
      moduleSectionRestriction M hj (B U M E j).sectionValue :=
    schemeLineFrameTransitions_unit_smul M U (B U M E) K f i j
  have hPull := congrArg (schemeModuleSectionPullback p M) hOld
  change schemeModuleSectionPullback p M (a • moduleRes M hi (B U M E i).sectionValue) =
    schemeModuleSectionPullback p M (moduleRes M hj (B U M E j).sectionValue) at hPull
  rw [schemeModuleSectionPullback_smul, schemeModuleSectionPullback_restrict,
    schemeModuleSectionPullback_restrict, schemeLineFramePullback_sectionValue,
    schemeLineFramePullback_sectionValue] at hPull
  have hRes (k : I) (hk : W ≤ U k) (hk' : W' ≤ p ⁻¹ᵁ U k) :
      schemeModuleSectionChangeOpen hW
        (moduleRes (N p M) (p.preimage_mono hk) (D p U M E k).sectionValue) =
      moduleSectionRestriction (N p M) hk' (D p U M E k).sectionValue := by
    let P := (N p M).presheaf
    let t := (D p U M E k).sectionValue
    let i₀ : op (p ⁻¹ᵁ U k) ⟶ op (p ⁻¹ᵁ W) := (homOfLE (p.preimage_mono hk)).op
    let i₁ : op (p ⁻¹ᵁ U k) ⟶ op W' := (homOfLE hk').op
    change P.map e (P.map i₀ t) = P.map i₁ t
    exact (ConcreteCategory.congr_hom (P.map_comp i₀ e) t).symm.trans
      (congrArg (fun j => P.map j t) (Subsingleton.elim (i₀ ≫ e) i₁))
  have hMap := congrArg (schemeModuleSectionChangeOpen (M := N p M) hW) hPull
  change (N p M).val.map e (p.app W a • moduleRes (N p M) (p.preimage_mono hi)
      (D p U M E i).sectionValue) = _ at hMap
  rw [(N p M).val.map_smul] at hMap
  change Y.presheaf.map e (p.app W a) •
      schemeModuleSectionChangeOpen hW (moduleRes (N p M) (p.preimage_mono hi) (D p U M E i).sectionValue) =
    schemeModuleSectionChangeOpen hW (moduleRes (N p M) (p.preimage_mono hj) (D p U M E j).sectionValue) at hMap
  rw [hRes i hi hi', hRes j hj hj'] at hMap
  have hNew : b • moduleSectionRestriction (N p M) hi' (D p U M E i).sectionValue =
      moduleSectionRestriction (N p M) hj' (D p U M E j).sectionValue :=
    schemeLineFrameTransitions_unit_smul (N p M) (V p U) (D p U M E) K (p ≫ f) i j
  have hab : cechPairSectionPullback K f p U T a = Y.presheaf.map e (p.app W a) := by
    change Y.presheaf.map e (p.appLE W (p ⁻¹ᵁ W) le_rfl a) = _
    rw [Scheme.Hom.appLE_eq_app]
  apply Units.ext
  change b = cechPairSectionPullback K f p U T a
  rw [hab]
  exact ((D p U M E i).isGenerator W' hi').injective (hNew.trans hMap.symm)

set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback of a logarithmic transition class is the transition
class of the pullback line module, computed on the preimage cover. -/
theorem schemeLineFrameChernClass_pullback :
    schemeCotangentCechHOnePullback (K := K) (p := p) (U := U) (f := f)
      (schemeLineFrameChernClass M K f U (B U M E)) =
    schemeLineFrameChernClass (N p M) K (p ≫ f) (V p U) (D p U M E) := by
  unfold schemeCotangentCechHOnePullback schemeLineFrameChernClass cotangentCechUnitClass
  rw [modulePresheafCechHOneMap_apply_mk]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  funext i j
  let T : Finset I := {i, j}
  let A := (R K f).obj (op (T.inf U))
  let C := (S K f p).obj (op (p ⁻¹ᵁ T.inf U))
  let D₀ := (S K f p).obj (op (T.inf (V p U)))
  let q : A →ₐ[K] C := ((schemeSectionsOverPullback K f p).app (op (T.inf U))).hom
  let r : C →ₐ[K] D₀ := ((S K f p).map (eqToHom (congrArg op (schemePreimage_cechInf p U T)))).hom
  let a := (schemeLineFrameTransitions M U (B U M E) K f).unit i j
  let b := (schemeLineFrameTransitions (N p M) (V p U) (D p U M E) K (p ≫ f)).unit i j
  change cotangentOfAlgHom r (cotangentOfAlgHom q (unitDLog K a)) = unitDLog K b
  calc
    _ = cotangentOfAlgHom (r.comp q) (unitDLog K a) :=
      (DFunLike.congr_fun (cotangentOfAlgHom_comp q r) (unitDLog K a)).symm
    _ = unitDLog K (Units.map (r.comp q).toMonoidHom a) := cotangentOfAlgHom_unitDLog K (r.comp q) a
    _ = _ := congrArg (unitDLog K) (schemeLineFrameTransitions_pullback_unit K f p U M E i j).symm

local instance lineChernPullbackHasExt (Z : Scheme.{u}) : HasExt.{u} Z.Modules :=
  hasExt_of_enoughInjectives Z.Modules

set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback of a framed line's first derived cotangent Chern class
is computed by the pulled-back geometric frames. -/
theorem schemeLineFrameDerivedChernClass_pullback [Fintype I] [IsAffineHom p]
    (hAU : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf U))
    (hAV : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf (V p U)))
    (hU : iSup U = ⊤) (hV : iSup (V p U) = ⊤) :
    letI := schemeModuleGroundLinear K f
    letI := schemeModuleGroundLinear K (p ≫ f)
    affineCoverCotangentDerivedHOnePullback K f p U hAU hU
      (schemeLineFrameDerivedChernClass K f M U hAU hU (B U M E)) =
    schemeLineFrameDerivedChernClass K (p ≫ f) (N p M) (V p U) hAV hV (D p U M E) := by
  letI := schemeModuleGroundLinear K f
  letI := schemeModuleGroundLinear K (p ≫ f)
  let C := affineCoverCotangentCechDerivedHOneEquiv K f U hAU hU
  let C' := affineCoverCotangentCechDerivedHOneEquiv K (p ≫ f) (V p U) hAV hV
  let L := schemeCotangentCechHOnePullback (K := K) (p := p) (U := U) (f := f)
  let x := schemeLineFrameChernClass M K f U (B U M E)
  let y := schemeLineFrameChernClass (N p M) K (p ≫ f) (V p U) (D p U M E)
  change C' (L (C.symm (C x))) = C' y
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg C' (schemeLineFrameChernClass_pullback K f p U M E)

end

end Uniruledness.AbelianCover
