import Uniruledness.AppendixA.OpenFramePullback
import Uniruledness.AppendixA.PullbackFactorizations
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
open scoped BigOperators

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
/-- On affine spectra, the unit of a pulled-back frame change is the image of the original unit. -/
theorem specPullbackFrame_change_unit {A B : CommRingCat.{u}} (r : A ⟶ B)
    {M : (Spec A).Modules} (e d : M ≅ structureModule (Spec A)) :
    specStructureModuleIsoUnit ((pullbackFrame (Spec.map r) e).symm ≪≫ pullbackFrame (Spec.map r) d) =
      Units.map r.hom.toMonoidHom (specStructureModuleIsoUnit (e.symm ≪≫ d)) := by
  rw [specStructureModuleIsoUnit, pullbackFrame_change_unit]
  apply Units.ext
  exact congrArg (fun h : Γ(Spec A, ⊤) ⟶ B => h (structureModuleHomScalar (Spec A) (e.symm ≪≫ d).hom))
    (Scheme.ΓSpecIso_naturality r)

set_option backward.isDefEq.respectTransparency false in
/-- The geometric transition from the two face frames is the Laurent image of the Cartier unit. -/
theorem divisorFrameOnWallOverlap_unit (d : InvariantDivisor) (w : WallIndex) :
    specStructureModuleIsoUnit ((divisorFrameOnWallOverlap K d w 1).symm ≪≫
      divisorFrameOnWallOverlap K d w 0) = wallDivisorTransition K d w := by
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
  have hd : specStructureModuleIsoUnit (e'.symm ≪≫ e) = divisorTransition K d hi hj := by
    rw [h]
    change restrictOverlapUnit K hi hj
      (divisorTransition K d Finset.inter_subset_left Finset.inter_subset_right) = _
    rw [restrictOverlapUnit, divisorTransition_restrict]
  change specStructureModuleIsoUnit ((pullbackFrame (Spec.map r) (openFramePullback f e')).symm ≪≫
    pullbackFrame (Spec.map r) (openFramePullback f e)) = _
  rw [specPullbackFrame_change_unit]
  have he : (openFramePullback f e').symm ≪≫ openFramePullback f e = e'.symm ≪≫ e := by
    apply Iso.ext
    simp [openFramePullback]
  rw [he, hd]
  rfl

/-- For a boundary divisor, the geometric transition is the wall-relation unit. -/
theorem divisorFrameOnWallOverlap_boundary_unit (w : WallIndex) (a : Fin 6) :
    specStructureModuleIsoUnit ((divisorFrameOnWallOverlap K (boundaryDivisor a) w 1).symm ≪≫
      divisorFrameOnWallOverlap K (boundaryDivisor a) w 0) = wallRestrictedTransition K w a := by
  rw [divisorFrameOnWallOverlap_unit, wallDivisorTransition_boundary]

theorem divisorFrameOnWallOverlap_boundary_value (w : WallIndex) (a : Fin 6) :
    (specStructureModuleIsoUnit ((divisorFrameOnWallOverlap K (boundaryDivisor a) w 1).symm ≪≫
      divisorFrameOnWallOverlap K (boundaryDivisor a) w 0) : LaurentPolynomial K) =
      T ((indexedWallRelation w).coefficient a) := by
  rw [divisorFrameOnWallOverlap_boundary_unit, wallRestrictedTransition_eq_T]

set_option backward.isDefEq.respectTransparency false in
private theorem wallLaurentToFace_comp_inclusion (w : WallIndex) :
    wallLaurentToFace K w ≫ toricFaceInclusion K (wallFace w) =
      wallLaurentCurveMap K w ≫ wallCurveInclusion K w := by
  rw [← faceMap_comp_maximalChartInclusion K (wallFace w) (wallChart w 0) (wallRays_subset_chart w 0)]
  rw [← Category.assoc, ← wallLaurentProjection_comp_chartMap K w 0, Category.assoc]
  rw [← wallAffineChart_comp, ← Category.assoc, wallLaurentProjection_comp_affineChart]

/-- The ambient divisor module pulled back to the geometric wall curve. -/
noncomputable def divisorModuleOnWall (d : InvariantDivisor) (w : WallIndex) : (wallCurve K w).Modules :=
  (Scheme.Modules.pullback (wallCurveInclusion K w)).obj (cocycleGluedModule K (divisorUnitCocycle K d))

/-- Pull an ambient maximal-chart frame back to one affine chart of a wall curve. -/
noncomputable def wallModuleAffineFrame {M : (toricScheme K).Modules}
    (E : MaximalChartFrames K M) (w : WallIndex) (e : Fin 2) :
    (Scheme.Modules.pullback (wallAffineChart K w e)).obj
      ((Scheme.Modules.pullback (wallCurveInclusion K w)).obj M) ≅
        structureModule (Spec (CommRingCat.of (Polynomial K))) := by
  let p := wallAffineChart K w e
  let g := wallCurveInclusion K w
  let v := wallChartMap K w e
  let i := maximalChartInclusion K (wallChart w e)
  letI : IsOpenImmersion i := maximalChartInclusion_isOpenImmersion K (wallChart w e)
  let F := openFramePullback i (E (wallChart w e))
  exact (pullbackFactorization p g (p ≫ g) rfl M).symm ≪≫
    pullbackFactorization v i (p ≫ g) (wallAffineChart_comp K w e).symm M ≪≫ pullbackFrame v F

/-- The frame of the pulled-back divisor module on either affine chart of the wall. -/
noncomputable def divisorWallAffineFrame (d : InvariantDivisor) (w : WallIndex) (e : Fin 2) :
    (Scheme.Modules.pullback (wallAffineChart K w e)).obj (divisorModuleOnWall K d w) ≅
      structureModule (Spec (CommRingCat.of (Polynomial K))) :=
  wallModuleAffineFrame K (cocycleGluedModuleChartFrames K (divisorUnitCocycle K d)) w e

/-- A frame of a wall module pulled back to the Laurent chart through an affine chart. -/
noncomputable def wallFrameOnLaurent {w : WallIndex} {M : (wallCurve K w).Modules} (e : Fin 2)
    (E : (Scheme.Modules.pullback (wallAffineChart K w e)).obj M ≅
      structureModule (Spec (CommRingCat.of (Polynomial K)))) :
    (Scheme.Modules.pullback (wallLaurentCurveMap K w)).obj M ≅
      structureModule (Spec (CommRingCat.of (LaurentPolynomial K))) :=
  pullbackFactorization (wallLaurentProjection K e) (wallAffineChart K w e) (wallLaurentCurveMap K w)
      (wallLaurentProjection_comp_affineChart K w e) M ≪≫ pullbackFrame (wallLaurentProjection K e) E

/-- The frame on the common open induced from an affine chart of the wall. -/
noncomputable def divisorWallLaurentFrame (d : InvariantDivisor) (w : WallIndex) (e : Fin 2) :
    (Scheme.Modules.pullback (wallLaurentCurveMap K w)).obj (divisorModuleOnWall K d w) ≅
      structureModule (Spec (CommRingCat.of (LaurentPolynomial K))) :=
  wallFrameOnLaurent K e (divisorWallAffineFrame K d w e)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem divisorWallLaurentFrame_compare (d : InvariantDivisor) (w : WallIndex) (e : Fin 2) :
    pullbackFactorization (wallLaurentCurveMap K w) (wallCurveInclusion K w)
        (wallLaurentCurveMap K w ≫ wallCurveInclusion K w) rfl (cocycleGluedModule K (divisorUnitCocycle K d)) ≪≫
      divisorWallLaurentFrame K d w e =
    pullbackFactorization (wallLaurentToFace K w) (toricFaceInclusion K (wallFace w))
        (wallLaurentCurveMap K w ≫ wallCurveInclusion K w) (wallLaurentToFace_comp_inclusion K w)
        (cocycleGluedModule K (divisorUnitCocycle K d)) ≪≫ divisorFrameOnWallOverlap K d w e := by
  let c := divisorUnitCocycle K d
  let M := cocycleGluedModule K c
  let p := wallAffineChart K w e
  let g := wallCurveInclusion K w
  let v := wallChartMap K w e
  let i := maximalChartInclusion K (wallChart w e)
  let s := wallFace w
  let j := faceMap K (wallRays_subset_chart w e)
  let u := toricFaceInclusion K s
  let q := wallLaurentToFace K w
  let l := wallLaurentProjection K e
  let t := wallLaurentCurveMap K w
  let k := t ≫ g
  let Fl := Scheme.Modules.pullback l
  let _ : IsOpenImmersion i := maximalChartInclusion_isOpenImmersion K (wallChart w e)
  let _ : IsOpenImmersion j := faceMap_isOpenImmersion K (Finset.Subset.rfl : chartFacets (wallChart w e) ⊆ _)
    (wallRays_subset_chart w e)
  let E := cocycleGluedModuleChartFrames K c (wallChart w e)
  let F := openFramePullback i E
  have hW : l ≫ p = t := wallLaurentProjection_comp_affineChart K w e
  have hA : v ≫ i = p ≫ g := (wallAffineChart_comp K w e).symm
  have hL : l ≫ v = q ≫ j := wallLaurentProjection_comp_chartMap K w e
  have hJ : j ≫ i = u := faceMap_comp_maximalChartInclusion K s (wallChart w e) (wallRays_subset_chart w e)
  have hQ : q ≫ u = k := wallLaurentToFace_comp_inclusion K w
  have hT : l ≫ (p ≫ g) = k := by rw [← Category.assoc, hW]
  have hI : (q ≫ j) ≫ i = k := by rw [Category.assoc, hJ, hQ]
  let θ := pullbackFactorization p g (p ≫ g) rfl M
  let φ := pullbackFactorization v i (p ≫ g) hA M
  let ρ := pullbackFactorization t g k rfl M
  let ν := pullbackFactorization l p t hW ((Scheme.Modules.pullback g).obj M)
  let throughAffine := pullbackFactorization l (p ≫ g) k hT M
  let σ := pullbackFactorization q u k hQ M
  have hAssoc : throughAffine ≪≫ Fl.mapIso θ = ρ ≪≫ ν :=
    pullbackFactorization_assoc l p g t (p ≫ g) k hW rfl hT rfl M
  have hCancel : Fl.mapIso θ ≪≫ pullbackFrame l (θ.symm ≪≫ φ ≪≫ pullbackFrame v F) =
      pullbackFrame l (φ ≪≫ pullbackFrame v F) := by
    rw [pullbackFrame_precomp]
    change Fl.mapIso θ ≪≫ (Fl.mapIso θ).symm ≪≫ pullbackFrame l (φ ≪≫ pullbackFrame v F) = _
    rw [Iso.self_symm_id_assoc]
  change ρ ≪≫ divisorWallLaurentFrame K d w e = σ ≪≫ divisorFrameOnWallOverlap K d w e
  calc
    _ = throughAffine ≪≫ pullbackFrame l (φ ≪≫ pullbackFrame v F) := by
      change ρ ≪≫ ν ≪≫ pullbackFrame l (θ.symm ≪≫ φ ≪≫ pullbackFrame v F) = _
      rw [← Iso.trans_assoc ρ ν, ← hAssoc, Iso.trans_assoc, hCancel]
    _ = pullbackFactorization (q ≫ j) i k hI M ≪≫ pullbackFrame (q ≫ j) F :=
      pullbackFrame_factorization_assoc l v i (q ≫ j) (p ≫ g) k hL hA hT hI F
    _ = _ := by
      symm
      let faceFactor := pullbackFactorization j i u hJ M
      have hFrame := openFramePullback_onFactorization j i u hJ (M := M) E
      rw [← Iso.trans_assoc ((Scheme.Modules.pullbackCongr hJ.symm).app M)
        ((Scheme.Modules.pullbackComp j i).symm.app M) (pullbackFrame j F)] at hFrame
      change openFramePullback u (restrictionFactorization j i u hJ M ≪≫ restrictFrame j E) =
        faceFactor ≪≫ pullbackFrame j F at hFrame
      have hFace : σ ≪≫ pullbackFrame q (faceFactor ≪≫ pullbackFrame j F) =
          pullbackFactorization (q ≫ j) i k hI M ≪≫ pullbackFrame (q ≫ j) F :=
        pullbackFrame_factorization_assoc q j i (q ≫ j) u k rfl hJ hQ hI (M := M) F
      exact (congrArg (fun frame => σ ≪≫ pullbackFrame q frame) hFrame).trans hFace

set_option backward.isDefEq.respectTransparency false in
/-- The frames on the actual restriction have the Laurent image of the Cartier transition. -/
theorem divisorWallLaurentFrame_unit (d : InvariantDivisor) (w : WallIndex) :
    specStructureModuleIsoUnit ((divisorWallLaurentFrame K d w 1).symm ≪≫
      divisorWallLaurentFrame K d w 0) = wallDivisorTransition K d w := by
  let M := cocycleGluedModule K (divisorUnitCocycle K d)
  let g := wallCurveInclusion K w
  let t := wallLaurentCurveMap K w
  let ρ := pullbackFactorization t g (t ≫ g) rfl M
  let σ := pullbackFactorization (wallLaurentToFace K w) (toricFaceInclusion K (wallFace w))
    (t ≫ g) (wallLaurentToFace_comp_inclusion K w) M
  have cancel {X Y Z : (Spec (CommRingCat.of (LaurentPolynomial K))).Modules}
      (f : X ≅ Y) (e e' : Y ≅ Z) :
      (f ≪≫ e).symm ≪≫ (f ≪≫ e') = e.symm ≪≫ e' := by
    apply Iso.ext
    simp
  have h (e : Fin 2) : ρ ≪≫ divisorWallLaurentFrame K d w e = σ ≪≫ divisorFrameOnWallOverlap K d w e :=
    divisorWallLaurentFrame_compare K d w e
  rw [← cancel ρ (divisorWallLaurentFrame K d w 1) (divisorWallLaurentFrame K d w 0), h 1, h 0, cancel]
  exact divisorFrameOnWallOverlap_unit K d w

/-- The frame change of an invariant divisor on the actual wall curve is a Laurent monomial. -/
theorem divisorWallLaurentFrame_eq_T (d : InvariantDivisor) (w : WallIndex) :
    (specStructureModuleIsoUnit ((divisorWallLaurentFrame K d w 1).symm ≪≫
      divisorWallLaurentFrame K d w 0) : LaurentPolynomial K) =
      T (∑ a, d a * (indexedWallRelation w).coefficient a) := by
  rw [divisorWallLaurentFrame_unit, wallDivisorTransition_eq_T]

theorem divisorWallLaurentFrame_boundary_value (w : WallIndex) (a : Fin 6) :
    (specStructureModuleIsoUnit ((divisorWallLaurentFrame K (boundaryDivisor a) w 1).symm ≪≫
      divisorWallLaurentFrame K (boundaryDivisor a) w 0) : LaurentPolynomial K) =
      T ((indexedWallRelation w).coefficient a) := by
  rw [divisorWallLaurentFrame_unit, wallDivisorTransition_boundary, wallRestrictedTransition_eq_T]

end Uniruledness.AppendixA
