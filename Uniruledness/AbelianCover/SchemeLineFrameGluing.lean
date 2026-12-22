import Uniruledness.AbelianCover.SchemeModuleLocalMapGluing

/-!
# Isomorphisms from compatible geometric line frames
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u v

noncomputable section

variable {X : Scheme.{u}} {M N : X.Modules}

/-- Coordinates of sections in a line frame on any smaller open. -/
def SchemeLineFrame.sectionEquiv {U : X.Opens} (E : SchemeLineFrame M U) (V : X.Opens) (h : V ≤ U) :
    Γ(X, V) ≃ₗ[Γ(X, V)] Γ(M, V) :=
  LinearEquiv.ofBijective
    { toFun := fun a => a • moduleSectionRestriction M h E.sectionValue
      map_add' := fun _ _ => add_smul _ _ _
      map_smul' := fun a b => by
        change (a * b) • moduleSectionRestriction M h E.sectionValue =
          a • b • moduleSectionRestriction M h E.sectionValue
        exact mul_smul a b _ }
    (E.isGenerator V h)

theorem SchemeLineFrame.sectionEquiv_apply {U : X.Opens} (E : SchemeLineFrame M U) (V : X.Opens)
    (h : V ≤ U) (a : Γ(X, V)) : E.sectionEquiv V h a = a • moduleSectionRestriction M h E.sectionValue := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem schemeLineFrame_sectionEquiv_restrict {U V W : X.Opens} (E : SchemeLineFrame M U)
    (hV : V ≤ U) (h : W ≤ V) (a : Γ(X, V)) :
    moduleSectionRestriction M h (E.sectionEquiv V hV a) =
      E.sectionEquiv W (h.trans hV) (X.presheaf.map (homOfLE h).op a) := by
  rw [E.sectionEquiv_apply, E.sectionEquiv_apply]
  change M.val.map (homOfLE h).op (a • moduleSectionRestriction M hV E.sectionValue) = _
  rw [M.val.map_smul]
  exact congrArg (fun x : Γ(M, W) => X.presheaf.map (homOfLE h).op a • x)
    (moduleSectionRestriction_comp M hV h E.sectionValue)

set_option backward.isDefEq.respectTransparency false in
private def schemeLineFrameLocalMap {U : X.Opens} (E : SchemeLineFrame M U) (F : SchemeLineFrame N U) :
    SchemeModuleLocalMap M N U where
  app V h := ((E.sectionEquiv V h).symm.trans (F.sectionEquiv V h)).toLinearMap
  naturality hV h x := by
    obtain ⟨a, rfl⟩ := (E.sectionEquiv _ hV).surjective x
    change moduleSectionRestriction N h (F.sectionEquiv _ hV ((E.sectionEquiv _ hV).symm (E.sectionEquiv _ hV a))) =
      F.sectionEquiv _ (h.trans hV) ((E.sectionEquiv _ (h.trans hV)).symm
        (moduleSectionRestriction M h (E.sectionEquiv _ hV a)))
    rw [LinearEquiv.symm_apply_apply, schemeLineFrame_sectionEquiv_restrict F,
      schemeLineFrame_sectionEquiv_restrict E, LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 7600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem schemeLineFrameLocalMap_compatible {U V W : X.Opens}
    (E : SchemeLineFrame M U) (E' : SchemeLineFrame M V) (F : SchemeLineFrame N U) (F' : SchemeLineFrame N V)
    (hU : W ≤ U) (hV : W ≤ V) (a : Γ(X, W))
    (hE : moduleSectionRestriction M hV E'.sectionValue = a • moduleSectionRestriction M hU E.sectionValue)
    (hF : moduleSectionRestriction N hV F'.sectionValue = a • moduleSectionRestriction N hU F.sectionValue)
    (x : Γ(M, W)) : (schemeLineFrameLocalMap E F).app W hU x = (schemeLineFrameLocalMap E' F').app W hV x := by
  obtain ⟨b, rfl⟩ := (E'.sectionEquiv W hV).surjective x
  have hx : E'.sectionEquiv W hV b = E.sectionEquiv W hU (b * a) := by
    rw [E'.sectionEquiv_apply, E.sectionEquiv_apply, hE, mul_smul]
  change F.sectionEquiv W hU ((E.sectionEquiv W hU).symm (E'.sectionEquiv W hV b)) =
    F'.sectionEquiv W hV ((E'.sectionEquiv W hV).symm (E'.sectionEquiv W hV b))
  rw [LinearEquiv.symm_apply_apply, hx, LinearEquiv.symm_apply_apply,
    F.sectionEquiv_apply, F'.sectionEquiv_apply, hF, mul_smul]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 8400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Line modules with the same frame transitions are isomorphic. -/
def schemeLineModuleIsoOfMatchedFrames {ι : Type v} (C : ι → X.Opens) (hC : iSup C = ⊤)
    (E : ∀ i, SchemeLineFrame M (C i)) (F : ∀ i, SchemeLineFrame N (C i))
    (h : ∀ i j W (hi : W ≤ C i) (hj : W ≤ C j), ∃ a : Γ(X, W),
      moduleSectionRestriction M hj (E j).sectionValue = a • moduleSectionRestriction M hi (E i).sectionValue ∧
      moduleSectionRestriction N hj (F j).sectionValue = a • moduleSectionRestriction N hi (F i).sectionValue) : M ≅ N := by
  refine schemeModuleIsoOfCompatibleLocalMaps M N C hC
    (fun i => schemeLineFrameLocalMap (E i) (F i)) (fun i => schemeLineFrameLocalMap (F i) (E i)) ?_ ?_ ?_ ?_
  · intro i j W hi hj x
    obtain ⟨a, hE, hF⟩ := h i j W hi hj
    exact schemeLineFrameLocalMap_compatible (E i) (E j) (F i) (F j) hi hj a hE hF x
  · intro i j W hi hj x
    obtain ⟨a, hE, hF⟩ := h i j W hi hj
    exact schemeLineFrameLocalMap_compatible (F i) (F j) (E i) (E j) hi hj a hF hE x
  · intro i W hi x
    let A := (E i).sectionEquiv W hi
    let B := (F i).sectionEquiv W hi
    change A (B.symm (B (A.symm x))) = x
    exact (congrArg A (B.symm_apply_apply _)).trans (A.apply_symm_apply x)
  · intro i W hi x
    let A := (E i).sectionEquiv W hi
    let B := (F i).sectionEquiv W hi
    change B (A.symm (A (B.symm x))) = x
    exact (congrArg B (A.symm_apply_apply _)).trans (B.apply_symm_apply x)

end

end Uniruledness.AbelianCover
