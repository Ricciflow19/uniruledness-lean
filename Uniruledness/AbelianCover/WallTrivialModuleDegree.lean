import Uniruledness.AppendixA.WallLineBundleDegree

/-!
# The degree of a trivial module on a wall curve
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory LaurentPolynomial Uniruledness.AppendixA

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackFactorization_unit_frame {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k) :
    pullbackFactorization f g k h (structureModule Z) ≪≫
      pullbackFrame f (pullbackStructureModuleIso g) = pullbackStructureModuleIso k := by
  subst k
  change (Iso.refl _ ≪≫ (Scheme.Modules.pullbackComp f g).symm.app (structureModule Z)) ≪≫
    ((Scheme.Modules.pullback f).mapIso (pullbackStructureModuleIso g) ≪≫
      pullbackStructureModuleIso f) = pullbackStructureModuleIso (f ≫ g)
  rw [Iso.refl_trans, ← pullbackStructureModuleIso_comp, ← Iso.trans_assoc]
  let e := (Scheme.Modules.pullbackComp f g).app (structureModule Z)
  change (e.symm ≪≫ e) ≪≫ pullbackStructureModuleIso (f ≫ g) = pullbackStructureModuleIso (f ≫ g)
  rw [Iso.symm_self_id, Iso.refl_trans]

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
/-- A globally trivial wall module has degree zero for any affine frames. -/
theorem wallLineBundleDegree_eq_zero_of_isoUnit (K : Type u) [Field K] {w : WallIndex}
    {M : (wallCurve K w).Modules} (e : M ≅ structureModule (wallCurve K w))
    (E : WallAffineFrames K M) : wallLineBundleDegree K E = 0 := by
  let F : WallAffineFrames K (structureModule (wallCurve K w)) :=
    fun i => pullbackStructureModuleIso (wallAffineChart K w i)
  have hFrame (i : Fin 2) : wallFrameOnLaurent K i (F i) =
      pullbackStructureModuleIso (wallLaurentCurveMap K w) :=
    pullbackFactorization_unit_frame (wallLaurentProjection K i) (wallAffineChart K w i)
      (wallLaurentCurveMap K w) (wallLaurentProjection_comp_affineChart K w i)
  rw [wallLineBundleDegree_of_iso K e E F]
  unfold wallLineBundleDegree
  rw [hFrame, hFrame, Iso.symm_self_id]
  have hOne :
      (specStructureModuleIsoUnit (Iso.refl (structureModule
        (Spec (CommRingCat.of (LaurentPolynomial K))))) : LaurentPolynomial K) = 1 := by
    change (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial K))).hom
      (structureModuleHomScalar _ (𝟙 _)) = 1
    rw [structureModuleHomScalar_id, map_one]
  rw [hOne, ← T_zero, orderAtChartOrigin_T]

end

end Uniruledness.AbelianCover
