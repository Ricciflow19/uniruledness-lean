import Uniruledness.AbelianCover.ComplexQuadraticResolutionLocalOverlap
import Uniruledness.AbelianCover.ToricRealCylinderPuncturedOrbitManifold
import Uniruledness.AbelianCover.ComplexQuadraticResolutionHalfSpaceAtlas

/-!
# Smooth compatibility of the isolated quadratic resolution with the punctured toric orbit
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology TopologicalSpace Uniruledness.AppendixA
open scoped ContDiff Manifold Topology LinearAlgebra.Projectivization

noncomputable section

private abbrev X := ToricRealCylinder
private abbrev Q := ToricRealCylinderOrbit
private abbrev L := ↥toricRealCylinderPuncturedOrbit
private abbrev N := ↥(toricRealCylinderResolutionOpen (1 / 4 : ℝ))
private abbrev Z := ℂ × ℂ
private abbrev U := Fin 3 → ℝ
private abbrev V := ℝ × U
private abbrev H := EuclideanHalfSpace 4
private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev I := 𝓡∂ 4
private abbrev J := 𝓘(ℝ, V)
private abbrev K := 𝓘(ℝ, Z)

local instance toricRealCylinderResolutionOverlapSmoothLocalInstance1 : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) := complexProjectivization_t2Space ToricHomogeneousIndex
local instance toricRealCylinderResolutionOverlapSmoothLocalInstance2 : T2Space Q := toricRealCylinderOrbit_t2Space
local instance toricRealCylinderResolutionOverlapSmoothLocalInstance3 : ChartedSpace H X := toricRealCylinderChartedSpace
local instance toricRealCylinderResolutionOverlapSmoothLocalInstance4 : IsManifold I ∞ X := toricRealCylinder_isManifold
local instance toricRealCylinderResolutionOverlapSmoothLocalInstance5 : ChartedSpace H L := toricRealCylinderPuncturedOrbitChartedSpace
local instance toricRealCylinderResolutionOverlapSmoothLocalInstance6 : IsManifold I ∞ L := toricRealCylinderPuncturedOrbit_isManifold
local instance toricRealCylinderResolutionOverlapSmoothLocalInstance7 : ChartedSpace H N := complexQuadraticResolutionOpenChartedSpace
local instance toricRealCylinderResolutionOverlapSmoothLocalInstance8 : IsManifold I ∞ N := complexQuadraticResolutionOpen_isManifold

private theorem isolatedBall_free (s : ℝ) (x : toricRealCylinderIsolatedPuncturedBall s) :
    toricRealCylinderSign x.val ≠ x.val := by
  intro h
  have hY : toricRealSignInvolution x.val.1 = x.val.1 := congrArg Prod.fst h
  have hTime : -x.val.2.val = x.val.2.val := congrArg (fun p : X => p.2.val) h
  let z := toricRealVertexChart 7 x.val.1
  have hBack : toricRealVertexMap 7 z = x.val.1 :=
    (toricRealVertexChart 7).left_inv (toricRealCylinderIsolatedPuncturedBall_vertex_mem s x)
  have h' : toricRealSignInvolution (toricRealVertexMap 7 z) = toricRealVertexMap 7 z := by
    rw [hBack]
    exact hY
  have hZ := (toricRealSignInvolution_fixed_last_chart z).mp h'
  have hT : x.val.2.val = 0 := by linarith
  have hE : x.val = toricRealCylinderIsolatedPoint := by
    apply Prod.ext
    · change x.val.1 = toricRealVertexMap 7 0
      rw [← hBack, hZ]
    · exact Subtype.ext hT
  exact x.property.2 hE

private theorem freeChart_source_of_representative (A : ToricRealCylinderFreeSheet) (p : L)
    (x : X) (hx : x ∈ A.domain) (he : p.val = toricRealCylinderOrbitProjection x) :
    p ∈ (toricRealCylinderPuncturedFreeChart A).source :=
  (toricRealCylinderPuncturedFreeChart_source_iff A p).mpr ⟨x, hx, he.symm⟩

set_option maxHeartbeats 20000000 in
/-- The open gluing map from the actual punctured toric orbit to the
isolated quadratic resolution is smooth in the respective four-manifold atlases. -/
theorem toricRealCylinderResolutionOverlap_contMDiffOn :
    ContMDiffOn I I ∞ toricRealCylinderResolutionOverlap toricRealCylinderResolutionOverlap.source := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  let f := toricRealCylinderResolutionOverlap
  obtain ⟨x, hx⟩ := toricRealCylinderResolutionOverlap_exists_representative p hp
  obtain ⟨A, hA⟩ := involutionLocalFreeSheet_exists I toricRealCylinderSign toricRealCylinderSign_continuous
    x.val (isolatedBall_free (1 / 4) x)
  let c := toricRealCylinderPuncturedFreeChart A
  let e := A.ambientChart
  have hxSheet : x.val ∈ A.domain := hA ▸ A.center.property
  have hc : p ∈ c.source := freeChart_source_of_representative A p x.val hxSheet hx
  have hxChart : x.val ∈ e.source := A.subset_chart hxSheet
  let u := toricRealCylinderIsolatedPuncturedCoordinates (1 / 4) x
  obtain ⟨d, hd⟩ := quadraticPairPivot_exists u
  let b := complexQuadraticResolutionOpenHalfChart d
  have hLift : (f p).val = complexQuadraticResolutionLift u := toricRealCylinderResolutionOverlap_apply p x hx
  have hB : f p ∈ b.source := by
    apply (complexQuadraticResolutionOpenHalfChart_source_iff d (f p)).mpr
    rw [hLift, quadraticPairResolutionLift_eq d u hd]
    exact (complexQuadraticResolutionChart d).map_target (by simp)
  have hca : c ∈ IsManifold.maximalAtlas I ∞ L :=
    (contDiffGroupoid ∞ I).subset_maximalAtlas (toricRealCylinderPuncturedFreeChart_mem_atlas A)
  have hba : b ∈ IsManifold.maximalAtlas I ∞ N :=
    (contDiffGroupoid ∞ I).subset_maximalAtlas (complexQuadraticResolutionOpenHalfChart_mem_atlas d)
  apply (contMDiffAt_iff_of_mem_maximalAtlas hca hba hc hB).mpr
  refine ⟨f.continuousOn.continuousAt (f.open_source.mem_nhds hp), ?_⟩
  let w := I (c p)
  have hw : w ∈ range I := mem_range_self _
  have hwC : I.symm w ∈ c.target := by rw [I.left_inv]; exact c.map_source hc
  have hCoord : e x.val = c p := (toricRealCylinderPuncturedFreeChart_apply A p x.val hxSheet hx).symm
  have hE : e.extend I x.val = w := by
    change I (e x.val) = w
    rw [hCoord]
  have hBack : e.symm (I.symm w) = x.val := by
    rw [I.left_inv]
    change e.symm (c p) = x.val
    rw [← hCoord, e.left_inv hxChart]
  let G (v : E) := toricRealCylinderAffineCoordinates 7 (e.symm (I.symm v))
  have hG0 := toricRealCylinderAffineCoordinates_contMDiffAt 7 x.val
    (toricRealCylinderIsolatedPuncturedBall_vertex_mem (1 / 4) x)
  have hAtlas : chartAt V (toricRealCylinderAffineCoordinates 7 x.val) ∈ IsManifold.maximalAtlas J ∞ V :=
    IsManifold.chart_mem_maximalAtlas _
  have hG := ((contMDiffAt_iff_of_mem_maximalAtlas A.maximalAtlas hAtlas hxChart
    (mem_chart_source _ _)).mp hG0).2
  rw [hE] at hG
  have hGS : ContDiffWithinAt ℝ ∞ G (range I) w := hG
  let P (v : E) := toricRealCylinderIsolatedAffinePair (G v)
  have hP : ContDiffWithinAt ℝ ∞ P (range I) w :=
    toricRealCylinderIsolatedAffinePair_contDiff.comp_contDiffWithinAt hGS
  have hPw : P w = u.val := by
    change toricRealCylinderIsolatedAffinePair (toricRealCylinderAffineCoordinates 7 (e.symm (I.symm w))) = _
    rw [hBack, toricRealCylinderIsolatedPuncturedCoordinates_affine]
  have hPivot : quadraticPairPivot d (P w) ≠ 0 := by rw [hPw]; exact hd
  have hSmooth := (quadraticPairResolutionCoordinates_contDiffAt d (P w) hPivot).comp_contDiffWithinAt w hP
  let F : E → E := fourInteriorAmbient ∘ complexQuadraticHalfModelLinearEquiv ∘
    quadraticPairResolutionCoordinates d ∘ P
  have hF : ContDiffWithinAt ℝ ∞ F (range I) w :=
    (fourInteriorAmbient_contDiff.comp complexQuadraticHalfModelLinearEquiv.contDiff).comp_contDiffWithinAt hSmooth
  have hNearT : ∀ᶠ v in 𝓝[range I] w, I.symm v ∈ c.target :=
    (I.continuous_symm.continuousAt.eventually (c.open_target.eventually_mem hwC)).filter_mono nhdsWithin_le_nhds
  have hNearBall : ∀ᶠ v in 𝓝[range I] w, e.symm (I.symm v) ∈ toricRealCylinderIsolatedPuncturedBall (1 / 4) := by
    have hT : I.symm w ∈ e.target := by
      rw [I.left_inv, ← hCoord]
      exact e.map_source hxChart
    have hC : ContinuousAt (fun v : E => e.symm (I.symm v)) w :=
      ContinuousAt.comp (f := (I.symm : E → H)) (x := w) (e.symm.continuousAt hT) I.continuous_symm.continuousAt
    have hHere : e.symm (I.symm w) ∈ toricRealCylinderIsolatedPuncturedBall (1 / 4) := by rw [hBack]; exact x.property
    have hNear : ∀ᶠ v in 𝓝 w, e.symm (I.symm v) ∈ toricRealCylinderIsolatedPuncturedBall (1 / 4) :=
      hC.eventually ((toricRealCylinderIsolatedPuncturedBall (1 / 4)).isOpen.eventually_mem hHere)
    exact hNear.filter_mono nhdsWithin_le_nhds
  have hNearPivot : ∀ᶠ v in 𝓝[range I] w, quadraticPairPivot d (P v) ≠ 0 := by
    have hC : Continuous (quadraticPairPivot d) := by fin_cases d <;> first | exact continuous_fst | exact continuous_snd
    exact (hC.continuousAt.comp_continuousWithinAt hP.continuousWithinAt).eventually
      (isOpen_compl_singleton.eventually_mem hPivot)
  have hEq (v : E) (hR : v ∈ range I) (hT : I.symm v ∈ c.target)
      (hBall : e.symm (I.symm v) ∈ toricRealCylinderIsolatedPuncturedBall (1 / 4))
      (hPt : quadraticPairPivot d (P v) ≠ 0) :
      (↑(b.extend I) ∘ f ∘ ↑(c.extend I).symm) v = F v := by
    let y : toricRealCylinderIsolatedPuncturedBall (1 / 4) := ⟨e.symm (I.symm v), hBall⟩
    let p' := c.symm (I.symm v)
    have hP' : p'.val = toricRealCylinderOrbitProjection y.val :=
      (toricRealCylinderPuncturedFreeChart_inverse A (I.symm v) hT).2.2
    have hApply := toricRealCylinderResolutionOverlap_apply p' y hP'
    have hU : (toricRealCylinderIsolatedPuncturedCoordinates (1 / 4) y).val = P v :=
      toricRealCylinderIsolatedPuncturedCoordinates_affine (1 / 4) y
    have hLift' : (f p').val = complexQuadraticResolutionLift (toricRealCylinderIsolatedPuncturedCoordinates (1 / 4) y) := hApply
    have hC := quadraticPairResolutionChart_apply d (toricRealCylinderIsolatedPuncturedCoordinates (1 / 4) y)
      (hU.symm ▸ hPt)
    change I (b (f p')) = F v
    rw [complexQuadraticResolutionOpenHalfChart_model_apply, hLift', hC, hU]
    rfl
  have hGerm : (↑(b.extend I) ∘ f ∘ ↑(c.extend I).symm) =ᶠ[𝓝[range I] w] F := by
    filter_upwards [self_mem_nhdsWithin, hNearT, hNearBall, hNearPivot] with v hv hT hBall hPt
    exact hEq v hv hT hBall hPt
  exact hF.congr_of_eventuallyEq hGerm (hEq w hw hwC (hBack.symm ▸ x.property) hPivot)

end

end Uniruledness.AbelianCover
