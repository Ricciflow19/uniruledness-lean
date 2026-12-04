import Uniruledness.AppendixA.OpenFramePullback
import Uniruledness.AppendixA.ToricDescendedLineBundles
import Uniruledness.AppendixA.WallGeometricOverlap

/-!
# Transition units on the geometric wall overlap

Restrict a descended toric line bundle's two frames to the common toric
face, then pull them back to the Laurent chart of the geometric curve.
Their transition is the image of the ambient Cartier unit.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory LaurentPolynomial

universe u

variable (K : Type u) [Field K]

private abbrev wallFace (w : WallIndex) : FanFace :=
  ⟨wallRays w, wallChart w 0, wallRays_subset_chart w 0⟩

local instance wallFrameFaceInclusion_isOpenImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s

/-- A descended chart frame restricted to the common face and pulled back to the Laurent chart. -/
noncomputable def divisorFrameOnWallOverlap (d : InvariantDivisor) (w : WallIndex) (e : Fin 2) :
    (Scheme.Modules.pullback (wallLaurentToFace K w)).obj
      ((Scheme.Modules.pullback (toricFaceInclusion K (wallFace w))).obj
        (cocycleGluedModule K (divisorUnitCocycle K d))) ≅
      structureModule (Spec (CommRingCat.of (LaurentPolynomial K))) :=
  let c := divisorUnitCocycle K d
  let frames := cocycleGluedModuleChartFrames K c
  let s := wallFace w
  pullbackFrame (wallLaurentToFace K w)
    (openFramePullback (toricFaceInclusion K s)
      (restrictChartFrame K frames (wallChart w e) s (wallRays_subset_chart w e)))

set_option backward.isDefEq.respectTransparency false in
private theorem specPullbackFrame_change_unit {A B : CommRingCat.{u}} (r : A ⟶ B)
    {M : (Spec A).Modules} (e d : M ≅ structureModule (Spec A)) :
    specStructureModuleIsoUnit ((pullbackFrame (Spec.map r) e).symm ≪≫ pullbackFrame (Spec.map r) d) =
      Units.map r.hom.toMonoidHom (specStructureModuleIsoUnit (e.symm ≪≫ d)) := by
  rw [specStructureModuleIsoUnit, pullbackFrame_change_unit]
  apply Units.ext
  exact congrArg (fun h : Γ(Spec A, ⊤) ⟶ B => h (structureModuleHomScalar (Spec A) (e.symm ≪≫ d).hom))
    (Scheme.ΓSpecIso_naturality r)

set_option backward.isDefEq.respectTransparency false in
/-- The Laurent transition of the geometric boundary line bundle is the wall-relation unit. -/
theorem divisorFrameOnWallOverlap_boundary_unit (w : WallIndex) (a : Fin 6) :
    specStructureModuleIsoUnit ((divisorFrameOnWallOverlap K (boundaryDivisor a) w 1).symm ≪≫
      divisorFrameOnWallOverlap K (boundaryDivisor a) w 0) = wallRestrictedTransition K w a := by
  let d := boundaryDivisor a
  let c := divisorUnitCocycle K d
  let frames := cocycleGluedModuleChartFrames K c
  let i := wallChart w 0
  let j := wallChart w 1
  let s := wallFace w
  let t := overlapFace i j
  let hi := wallRays_subset_chart w 0
  let hj := wallRays_subset_chart w 1
  let hst : s.val ⊆ t.val := Finset.subset_inter hi hj
  let f := toricFaceInclusion K s
  let e := restrictChartFrame K frames i s hi
  let e' := restrictChartFrame K frames j s hj
  let r : CommRingCat.of (ChartRing K (wallRays w)) ⟶ CommRingCat.of (LaurentPolynomial K) :=
    CommRingCat.ofHom (wallOverlapEvaluation K w).toRingHom
  have h := chartFrameTransition_restrict K frames j i s t hst Finset.inter_subset_right Finset.inter_subset_left
  change specStructureModuleIsoUnit (e'.symm ≪≫ e) =
    Units.map (restrictChartRing K hst).toMonoidHom (specStructureModuleIsoUnit
      ((restrictChartFrame K frames j t Finset.inter_subset_right).symm ≪≫
        restrictChartFrame K frames i t Finset.inter_subset_left)) at h
  rw [← maximalChartFramesCocycle_unit_eq_changeFrame K frames i j, cocycleGluedModuleChartFrames_cocycle] at h
  change specStructureModuleIsoUnit (e'.symm ≪≫ e) = restrictOverlapUnit K hi hj (c.unit i j) at h
  have hd : specStructureModuleIsoUnit (e'.symm ≪≫ e) = wallRayTransitionUnit K w a := by
    rw [h]
    change restrictOverlapUnit K hi hj
      (divisorTransition K d Finset.inter_subset_left Finset.inter_subset_right) = _
    rw [restrictOverlapUnit, divisorTransition_restrict]
    exact divisorTransition_eq_wallRayTransition K w a
  change specStructureModuleIsoUnit ((pullbackFrame (Spec.map r) (openFramePullback f e')).symm ≪≫
    pullbackFrame (Spec.map r) (openFramePullback f e)) = _
  rw [specPullbackFrame_change_unit]
  have he : (openFramePullback f e').symm ≪≫ openFramePullback f e = e'.symm ≪≫ e := by
    apply Iso.ext
    simp [openFramePullback]
  rw [he, hd]
  rfl

theorem divisorFrameOnWallOverlap_boundary_value (w : WallIndex) (a : Fin 6) :
    (specStructureModuleIsoUnit ((divisorFrameOnWallOverlap K (boundaryDivisor a) w 1).symm ≪≫
      divisorFrameOnWallOverlap K (boundaryDivisor a) w 0) : LaurentPolynomial K) =
      T ((indexedWallRelation w).coefficient a) := by
  rw [divisorFrameOnWallOverlap_boundary_unit, wallRestrictedTransition_eq_T]

end Uniruledness.AppendixA
