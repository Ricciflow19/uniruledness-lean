import Uniruledness.AbelianCover.OpenFrameCoordinates
import Uniruledness.AppendixA.ToricCocycleDescent
import Uniruledness.AppendixA.ToricFaceIntersections

/-!
# Section coordinates on common faces of the toric cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

variable (R : Type u) [CommRing R]

local instance (s : FanFace) : IsOpenImmersion (toricFaceInclusion R s) :=
  toricFaceInclusion_isOpenImmersion R s

/-- The open subset of the toric scheme presented by an affine face. -/
noncomputable abbrev toricFaceOpen (s : FanFace) : (toricScheme R).Opens :=
  toricFaceInclusion R s ''ᵁ (⊤ : (faceScheme R s.val).Opens)

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Coordinates in a chosen chart frame restricted to a common face. -/
noncomputable def toricFaceSectionCoordinate {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (i : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i) :
    Γ(M, toricFaceOpen R s) ≃+ ChartRing R s.val :=
  specSectionCoordinateAddEquiv (restrictChartFrame R frames i s hi)

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricFaceSectionCoordinate_restrict {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (i : MaximalChart) (s t : FanFace)
    (hst : s.val ⊆ t.val) (ht : t.val ⊆ chartFacets i) (hOpen : toricFaceOpen R s ≤ toricFaceOpen R t)
    (x : Γ(M, toricFaceOpen R t)) :
    toricFaceSectionCoordinate R frames i s (hst.trans ht) (M.presheaf.map (homOfLE hOpen).op x) =
      restrictChartRing R hst (toricFaceSectionCoordinate R frames i t ht x) := by
  let p := CommRingCat.ofHom (restrictChartRing R hst).toRingHom
  letI : IsOpenImmersion (Spec.map p) := faceMap_isOpenImmersion R ht hst
  let h : Spec.map p ≫ toricFaceInclusion R t = toricFaceInclusion R s :=
    fanFaceMap_comp_toricFaceInclusion R (show s ≤ t from hst)
  simp only [toricFaceSectionCoordinate, specSectionCoordinateAddEquiv_apply]
  rw [← restrictChartFrame_comp R frames i s t hst ht]
  exact @specSectionCoordinate_restrict_onImage _ _ _ p _ _ _ _ _ h _
    (restrictChartFrame R frames i t ht) hOpen x

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricFaceSectionCoordinate_cartierTransition (d : InvariantDivisor) (s : FanFace)
    (i j : MaximalChart) (hi : s.val ⊆ chartFacets i) (hj : s.val ⊆ chartFacets j)
    (x : Γ(cocycleGluedModule R (divisorUnitCocycle R d), toricFaceOpen R s)) :
    let c := divisorUnitCocycle R d
    let F := cocycleGluedModuleChartFrames R c
    toricFaceSectionCoordinate R F i s hi x =
      (divisorTransition R d hi hj : ChartRing R s.val) * toricFaceSectionCoordinate R F j s hj x := by
  let c := divisorUnitCocycle R d
  let F := cocycleGluedModuleChartFrames R c
  let t := overlapFace i j
  let h : s.val ⊆ t.val := Finset.subset_inter hi hj
  have hCocycle : chartFrameTransition R F j i t Finset.inter_subset_right Finset.inter_subset_left =
      divisorTransition R d (Finset.inter_subset_left : t.val ⊆ chartFacets i) Finset.inter_subset_right := by
    change specStructureModuleIsoUnit ((restrictChartFrame R F j t Finset.inter_subset_right).symm ≪≫
      restrictChartFrame R F i t Finset.inter_subset_left) = c.unit i j
    rw [← maximalChartFramesCocycle_unit_eq_changeFrame, cocycleGluedModuleChartFrames_cocycle]
  have hFrame : chartFrameTransition R F j i s hj hi = divisorTransition R d hi hj := by
    rw [show chartFrameTransition R F j i s hj hi =
      Units.map (restrictChartRing R h).toMonoidHom
        (chartFrameTransition R F j i t Finset.inter_subset_right Finset.inter_subset_left) from
      chartFrameTransition_restrict R F j i s t h Finset.inter_subset_right Finset.inter_subset_left,
      hCocycle, divisorTransition_restrict]
  change specSectionCoordinate (restrictChartFrame R F i s hi) x =
    (divisorTransition R d hi hj : ChartRing R s.val) *
      specSectionCoordinate (restrictChartFrame R F j s hj) x
  rw [← hFrame]
  exact specSectionCoordinate_changeFrame (restrictChartFrame R F j s hj)
    (restrictChartFrame R F i s hi) x

end Uniruledness.AbelianCover
