import Uniruledness.AbelianCover.ComplexQuadraticResolutionLocalOverlap
import Uniruledness.AbelianCover.ToricRealCylinderPuncturedOrbitManifold
import Uniruledness.AbelianCover.ComplexQuadraticResolutionHalfSpaceAtlas
import Uniruledness.AbelianCover.OpenOverlapManifold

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


set_option maxHeartbeats 20000000 in
/-- The inverse of the open resolution overlap is smooth. A local branch of
the square root selects a representative on a free sheet of the original orbit. -/
theorem toricRealCylinderResolutionOverlap_symm_contMDiffOn :
    ContMDiffOn I I ∞ toricRealCylinderResolutionOverlap.symm toricRealCylinderResolutionOverlap.target := by
  intro y hy
  apply ContMDiffAt.contMDiffWithinAt
  let f := toricRealCylinderResolutionOverlap
  let p := f.symm y
  have hp : p ∈ f.source := f.map_target hy
  have hpy : f p = y := f.right_inv hy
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
  let k0 := quadraticPairResolutionCoordinates d u.val
  have hLift : y.val = complexQuadraticResolutionLift u := by
    rw [← hpy]
    exact toricRealCylinderResolutionOverlap_apply p x hx
  have hB : y ∈ b.source := by
    apply (complexQuadraticResolutionOpenHalfChart_source_iff d y).mpr
    rw [hLift, quadraticPairResolutionLift_eq d u hd]
    exact (complexQuadraticResolutionChart d).map_target (by simp)
  have hca : c ∈ IsManifold.maximalAtlas I ∞ L :=
    (contDiffGroupoid ∞ I).subset_maximalAtlas (toricRealCylinderPuncturedFreeChart_mem_atlas A)
  have hba : b ∈ IsManifold.maximalAtlas I ∞ N :=
    (contDiffGroupoid ∞ I).subset_maximalAtlas (complexQuadraticResolutionOpenHalfChart_mem_atlas d)
  apply (contMDiffAt_iff_of_mem_maximalAtlas hba hca hB hc).mpr
  refine ⟨f.symm.continuousOn.continuousAt (f.open_target.mem_nhds hy), ?_⟩
  let w := I (b y)
  let k (v : E) := complexQuadraticHalfModelLinearEquiv.symm (fourInteriorAmbientInverse v)
  have hw : w ∈ range I := mem_range_self _
  have hwB : I.symm w ∈ b.target := by rw [I.left_inv]; exact b.map_source hB
  have hCoord : w = fourInteriorAmbient (complexQuadraticHalfModelLinearEquiv k0) := by
    rw [show w = I (b y) from rfl, complexQuadraticResolutionOpenHalfChart_model_apply,
      hLift, quadraticPairResolutionChart_apply d u hd]
  have hwPos : 0 < w 0 := by rw [hCoord, fourInteriorAmbient_first]; exact Real.exp_pos _
  have hK0 : k w = k0 := by
    rw [show k w = complexQuadraticHalfModelChart.symm (I.symm w) from
      (complexQuadraticHalfModelChart_inverse_ambient w hw).symm]
    have hE : w = I (complexQuadraticHalfModelChart k0) :=
      hCoord.trans (complexQuadraticHalfModelChart_model_apply k0).symm
    rw [hE, I.left_inv]
    exact complexQuadraticHalfModelChart.left_inv (by rw [complexQuadraticHalfModelChart_source]; trivial)
  have hK : ContDiffAt ℝ ∞ k w :=
    complexQuadraticHalfModelLinearEquiv.symm.contDiff.comp_contDiffAt w
      (fourInteriorAmbientInverse_contDiffAt w hwPos)
  obtain ⟨F, hF, hF0, hFnear⟩ := quadraticPairResolutionCoordinates_exists_localInverse d u.val hd
  have hUtime : u.val.1.re ∈ Ioo (-1 : ℝ) 1 := toricRealCylinderIsolatedPuncturedBall_time_mem (1 / 4) x
  let point (z : Z) := toricRealCylinderIsolatedPointOfPair (F z)
  have hPoint0 : point k0 = x.val := by
    change toricRealCylinderIsolatedPointOfPair (F k0) = _
    rw [hF0]
    exact toricRealCylinderIsolatedPointOfPair_left_inv (1 / 4) x
  have hFtime : (F k0).1.re ∈ Ioo (-1 : ℝ) 1 := by rw [hF0]; exact hUtime
  have hPoint : ContMDiffAt K I ∞ point k0 :=
    (toricRealCylinderIsolatedPointOfPair_contMDiffAt (F k0) hFtime).comp k0 hF.contMDiffAt
  have hAtlas : chartAt Z k0 ∈ IsManifold.maximalAtlas K ∞ Z := IsManifold.chart_mem_maximalAtlas _
  have hE := ((contMDiffAt_iff_of_mem_maximalAtlas hAtlas A.maximalAtlas
    (mem_chart_source Z k0) (hPoint0.symm ▸ hxChart)).mp hPoint).2
  have hChart : ContDiffAt ℝ ∞ (fun z : Z => I (e (point z))) k0 := by
    change ContDiffWithinAt ℝ ∞ (fun z : Z => I (e (point z))) (range K) k0 at hE
    rwa [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at hE
  let G (v : E) := I (e (point (k v)))
  have hG : ContDiffAt ℝ ∞ G w := by
    have hC : ContDiffAt ℝ ∞ (fun z : Z => I (e (point z))) (k w) := hK0.symm ▸ hChart
    exact hC.comp w hK
  have hKnear : ∀ᶠ v in 𝓝 w,
      quadraticPairPivot d (F (k v)) ≠ 0 ∧ quadraticPairResolutionCoordinates d (F (k v)) = k v := by
    have hNear : ∀ᶠ z in 𝓝 (k w), quadraticPairPivot d (F z) ≠ 0 ∧
        quadraticPairResolutionCoordinates d (F z) = z := by
      rw [hK0]
      exact hFnear
    exact hK.continuousAt.eventually hNear
  have hPointNear : ∀ᶠ v in 𝓝 w, point (k v) ∈ A.domain ∧
      point (k v) ∈ toricRealCylinderIsolatedPuncturedBall (1 / 4) := by
    have hP0 : point (k w) = x.val := by rw [hK0, hPoint0]
    have hC : ContinuousAt point (k w) := hK0.symm ▸ hPoint.continuousAt
    have hMem : point (k w) ∈ (A.domain : Set X) ∩ (toricRealCylinderIsolatedPuncturedBall (1 / 4) : Set X) := by
      rw [hP0]
      exact ⟨hxSheet, x.property⟩
    have hNear := (A.domain.isOpen.inter (toricRealCylinderIsolatedPuncturedBall (1 / 4)).isOpen).eventually_mem hMem
    exact (hC.comp hK.continuousAt).eventually hNear
  have hTimeNear : ∀ᶠ v in 𝓝 w, (F (k v)).1.re ∈ Ioo (-1 : ℝ) 1 := by
    have hC : ContinuousAt F (k w) := hK0.symm ▸ hF.continuousAt
    have hT : (F (k w)).1.re ∈ Ioo (-1 : ℝ) 1 := by rw [hK0]; exact hFtime
    exact ((Complex.continuous_re.continuousAt.comp (continuous_fst.continuousAt.comp hC)).comp
      hK.continuousAt).eventually (isOpen_Ioo.eventually_mem hT)
  have hNearT : ∀ᶠ v in 𝓝 w, I.symm v ∈ b.target :=
    I.continuous_symm.continuousAt.eventually (b.open_target.eventually_mem hwB)
  have hEq (v : E) (hR : v ∈ range I) (hT : I.symm v ∈ b.target)
      (hS : point (k v) ∈ A.domain) (hBall : point (k v) ∈ toricRealCylinderIsolatedPuncturedBall (1 / 4))
      (hTime : (F (k v)).1.re ∈ Ioo (-1 : ℝ) 1)
      (hPivot : quadraticPairPivot d (F (k v)) ≠ 0)
      (hCoords : quadraticPairResolutionCoordinates d (F (k v)) = k v) :
      (↑(c.extend I) ∘ f.symm ∘ ↑(b.extend I).symm) v = G v := by
    let x' : toricRealCylinderIsolatedPuncturedBall (1 / 4) := ⟨point (k v), hBall⟩
    have hNot : toricRealCylinderOrbitProjection x'.val ≠ toricRealCylinderIsolatedOrbit := by
      intro he
      have he' : toricRealCylinderOrbitProjection toricRealCylinderIsolatedPoint = toricRealCylinderOrbitProjection x'.val :=
        he.symm
      rcases (involutionOrbitMap_eq_iff toricRealCylinderSign toricRealCylinderSign_involutive _ _).mp he' with h | h
      · exact x'.property.2 h
      · exact x'.property.2 (h.trans toricRealCylinderIsolatedPoint_fixed)
    let p' : L := ⟨toricRealCylinderOrbitProjection x'.val, hNot⟩
    let y' := b.symm (I.symm v)
    have hP' : p'.val = toricRealCylinderOrbitProjection x'.val := rfl
    have hp' := toricRealCylinderResolutionOverlap_mem_source_of_representative p' x' hP'
    have hU' : (toricRealCylinderIsolatedPuncturedCoordinates (1 / 4) x').val = F (k v) :=
      toricRealCylinderIsolatedPointOfPair_right_inv (1 / 4) _ hTime x' rfl
    have hLift' : (f p').val = complexQuadraticResolutionLift (toricRealCylinderIsolatedPuncturedCoordinates (1 / 4) x') :=
      toricRealCylinderResolutionOverlap_apply p' x' hP'
    have hY' : y'.val = complexQuadraticResolutionMap d (k v) :=
      (complexQuadraticResolutionOpenHalfChart_inverse d v hR hT).2
    have hFP : f p' = y' := by
      apply Subtype.ext
      rw [hLift', quadraticPairResolutionLift_eq d _ (hU'.symm ▸ hPivot), hU', hCoords, hY']
    have hBack : f.symm y' = p' := by rw [← hFP, f.left_inv hp']
    change I (c (f.symm y')) = G v
    rw [hBack, toricRealCylinderPuncturedFreeChart_apply A p' x'.val hS hP']
  have hGerm : (↑(c.extend I) ∘ f.symm ∘ ↑(b.extend I).symm) =ᶠ[𝓝[range I] w] G := by
    filter_upwards [self_mem_nhdsWithin, hKnear.filter_mono nhdsWithin_le_nhds,
      hPointNear.filter_mono nhdsWithin_le_nhds, hTimeNear.filter_mono nhdsWithin_le_nhds,
      hNearT.filter_mono nhdsWithin_le_nhds] with v hv hKin hP hTime hT
    exact hEq v hv hT hP.1 hP.2 hTime hKin.1 hKin.2
  have hP0 : point (k w) = x.val := by rw [hK0, hPoint0]
  have hFw : F (k w) = u.val := by rw [hK0, hF0]
  exact hG.contDiffWithinAt.congr_of_eventuallyEq hGerm
    (hEq w hw hwB (hP0.symm ▸ hxSheet) (hP0.symm ▸ x.property) (hFw.symm ▸ hUtime)
      (hFw.symm ▸ hd) (by rw [hFw, hK0]))

/-- The isolated resolution, glued to the smooth punctured orbit, carries
the actual four-dimensional smooth manifold-with-boundary structure. -/
@[instance_reducible]
def toricRealCylinderResolvedChartedSpace : ChartedSpace H ToricRealCylinderResolved :=
  openOverlapChartedSpace (E := H) toricRealCylinderResolutionOverlap

theorem toricRealCylinderResolved_isManifold :
    letI := toricRealCylinderResolvedChartedSpace
    IsManifold I ∞ ToricRealCylinderResolved :=
  openOverlapGlue_isManifold_withCorners I toricRealCylinderResolutionOverlap
    toricRealCylinderResolutionOverlap_contMDiffOn toricRealCylinderResolutionOverlap_symm_contMDiffOn

end

end Uniruledness.AbelianCover
