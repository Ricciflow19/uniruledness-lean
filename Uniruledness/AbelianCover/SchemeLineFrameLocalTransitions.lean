import Uniruledness.AbelianCover.SchemeLineFrameGluing

/-!
# Pointwise open refinements suffice to compare transition sections
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u v

noncomputable section

variable {X : Scheme.{u}} {M N : X.Modules}

set_option backward.isDefEq.respectTransparency false in
private theorem restrictFrameMultiple (L : X.Modules) {U V W : X.Opens} (h : W ≤ V) (k : V ≤ U)
    (a : Γ(X, V)) (s : Γ(L, U)) :
    moduleSectionRestriction L h (a • moduleSectionRestriction L k s) =
      X.presheaf.map (homOfLE h).op a • moduleSectionRestriction L (h.trans k) s := by
  change L.val.map (homOfLE h).op (a • moduleSectionRestriction L k s) = _
  rw [L.val.map_smul]
  exact congrArg (fun t : Γ(L, W) => X.presheaf.map (homOfLE h).op a • t)
    (moduleSectionRestriction_comp L k h s)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- To glue line frames it suffices to match their transition functions
on a neighbourhood of each point of a pairwise overlap. -/
def schemeLineModuleIsoOfLocallyMatchedFrames {ι : Type v} (C : ι → X.Opens) (hC : iSup C = ⊤)
    (E : ∀ i, SchemeLineFrame M (C i)) (F : ∀ i, SchemeLineFrame N (C i))
    (h : ∀ i j (x : X), x ∈ C i → x ∈ C j →
      ∃ W : X.Opens, x ∈ W ∧ ∃ (hi : W ≤ C i) (hj : W ≤ C j) (a : Γ(X, W)),
        moduleSectionRestriction M hj (E j).sectionValue = a • moduleSectionRestriction M hi (E i).sectionValue ∧
        moduleSectionRestriction N hj (F j).sectionValue = a • moduleSectionRestriction N hi (F i).sectionValue) :
    M ≅ N := by
  refine schemeLineModuleIsoOfMatchedFrames C hC E F ?_
  intro i j W hi hj
  obtain ⟨a, ha⟩ := ((F i).isGenerator W hi).surjective (moduleSectionRestriction N hj (F j).sectionValue)
  refine ⟨a, ?_, ha.symm⟩
  let S : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨M.presheaf, M.isSheaf⟩
  change (moduleSectionRestriction M hj (E j).sectionValue : S.presheaf.obj (op W)) = _
  apply TopCat.Presheaf.section_ext S W
  intro x hx
  obtain ⟨V, hxV, ki, kj, b, he, hf⟩ := h i j x (hi hx) (hj hx)
  let T := W ⊓ V
  let tW : T ≤ W := inf_le_left
  let tV : T ≤ V := inf_le_right
  have hxT : x ∈ T := ⟨hx, hxV⟩
  have hA := congrArg (moduleSectionRestriction N tW) ha
  have hB := congrArg (moduleSectionRestriction N tV) hf
  rw [restrictFrameMultiple, moduleSectionRestriction_comp] at hA
  rw [moduleSectionRestriction_comp, restrictFrameMultiple] at hB
  have hab : X.presheaf.map (homOfLE tW).op a = X.presheaf.map (homOfLE tV).op b :=
    ((F i).isGenerator T (tW.trans hi)).injective (hA.trans hB)
  have hE := congrArg (moduleSectionRestriction M tV) he
  rw [moduleSectionRestriction_comp, restrictFrameMultiple, ← hab] at hE
  have hEq : moduleSectionRestriction M tW (moduleSectionRestriction M hj (E j).sectionValue) =
      moduleSectionRestriction M tW (a • moduleSectionRestriction M hi (E i).sectionValue) := by
    rw [moduleSectionRestriction_comp, restrictFrameMultiple]
    exact hE
  exact ((S.presheaf.germ_res_apply (homOfLE tW) x hxT _).symm.trans
    (congrArg (S.presheaf.germ T x hxT) hEq)).trans (S.presheaf.germ_res_apply (homOfLE tW) x hxT _)

end

end Uniruledness.AbelianCover
