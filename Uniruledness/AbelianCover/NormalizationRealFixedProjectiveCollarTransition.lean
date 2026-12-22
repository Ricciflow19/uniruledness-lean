import Uniruledness.AbelianCover.NormalizationRealFixedFillingCollarAtlas
import Uniruledness.AbelianCover.NormalizationRealNormalProjectiveBundle
import Uniruledness.AbelianCover.ProjectivizedFourTangentBundle
import Uniruledness.AbelianCover.HalfSpaceBoundaryCoordinateExtensions

/-!
# Tangent transitions in the marked real fixed-locus collar
-/

namespace Uniruledness.AbelianCover

open Bundle Function Filter Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev W := NormalizationRealFixedFilling
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 4 → ℝ
private abbrev E := EuclideanSpace ℝ (Fin (3+1))
private abbrev H := EuclideanHalfSpace (3+1)
private abbrev I := 𝓡∂ (3+1)
private abbrev J := 𝓘(ℝ,U)
private abbrev L := realHalfSpaceConsLinearEquiv 3

local instance fixedProjectiveCollarFixedCharts : ChartedSpace U F := normalizationRealFixedChartedSpace
local instance fixedProjectiveCollarFixedSmooth : IsManifold J ∞ F := normalizationRealFixedPoints_isManifold
local instance fixedProjectiveCollarAmbientCharts : ChartedSpace H W := normalizationRealFixedFillingExpandedChartedSpace
local instance fixedProjectiveCollarAmbientSmooth : IsManifold I ∞ W := normalizationRealFixedFillingExpanded_isManifold

/-- The natural tangent projectivization of the filling in its compatible
expanded smooth atlas. -/
abbrev NormalizationRealCollaredProjectiveTangent := ProjectivizedFourTangentBundle W

/-- The collar chart as an actual index of the projectivized tangent core. -/
def normalizationRealFixedProjectiveCollarIndex (p : F) : ↥(atlas H W) :=
  ⟨normalizationRealFixedFillingCollarChart p, normalizationRealFixedFillingCollarChart_mem_expandedAtlas p⟩

private abbrev a (p : F) := (normalizationRealReflectionChart p).fixedChart
private abbrev b (p : F) := normalizationRealFixedFillingCollarChart p
private abbrev base (x : F) (t : normalizationRealFixedFillingCollarInterval) :=
  normalizationRealFixedFillingCollarBase (x,t)

/-- On its actual overlap, the collar coordinate change fixes the time and
uses the corresponding original fixed-locus coordinate transition. -/
theorem normalizationRealFixedFillingCollarChart_transition (p q : F) (w : E)
    (hw : w ∈ halfSpaceCoordinateOverlap (b p) (b q)) :
    halfSpaceCoordinateChange (b p) (b q) w =
      L ((L.symm w).1,a q ((a p).symm (L.symm w).2)) := by
  let y := (b p).symm (I.symm w)
  have hp : y ∈ (b p).source := (b p).map_target hw.1.1
  have hq : y ∈ (b q).source := hw.1.2
  obtain ⟨x,t,hx,hy⟩ := (normalizationRealFixedFillingCollarChart_source p y).mp hp
  obtain ⟨x',t',hx',hy'⟩ := (normalizationRealFixedFillingCollarChart_source q y).mp hq
  have hPair : (x,t) = (x',t') := normalizationRealFixedFillingCollarBase_injective (hy.trans hy'.symm)
  cases hPair
  have hW : I (b p y) = w := by
    change I (b p ((b p).symm (I.symm w))) = w
    rw [(b p).right_inv hw.1.1,I.right_inv hw.2]
  have hW' : L (t.val.val 0,a p x) = w := by
    rw [← hW,← hy,normalizationRealFixedFillingCollarChart_apply]
  have hInv : L.symm w = (t.val.val 0,a p x) := by rw [← hW',L.symm_apply_apply]
  change I (b q y) = _
  rw [← hy,normalizationRealFixedFillingCollarChart_apply,hInv,(a p).left_inv hx]

set_option maxHeartbeats 7500000 in
/-- The ordinary derivative of a base collar transition is the fixed
real derivative with one trivial normal coordinate. -/
theorem normalizationRealFixedFillingCollarChart_derivative (p q x : F) (t : normalizationRealFixedFillingCollarInterval)
    (hx : x ∈ (a p).source ∩ (a q).source) (v : ℝ × U) :
    (tangentBundleCore I W).coordChange
      (normalizationRealFixedProjectiveCollarIndex p) (normalizationRealFixedProjectiveCollarIndex q)
      (base x t) (L v) =
      L (v.1,fderiv ℝ (fun y => a q ((a p).symm y)) (a p x) v.2) := by
  let y := base x t
  let w := L (t.val.val 0,a p x)
  let g (u : U) := a q ((a p).symm u)
  let h (u : E) := L ((L.symm u).1,g (L.symm u).2)
  have hp : y ∈ (b p).source := (normalizationRealFixedFillingCollarChart_source p y).mpr ⟨x,t,hx.1,rfl⟩
  have hq : y ∈ (b q).source := (normalizationRealFixedFillingCollarChart_source q y).mpr ⟨x,t,hx.2,rfl⟩
  have hw : I (b p y) = w := normalizationRealFixedFillingCollarChart_apply p x t
  have hwT : I.symm w ∈ (b p).target := by rw [← hw,I.left_inv]; exact (b p).map_source hp
  have hBack : (b p).symm (I.symm w) = y := by rw [← hw,I.left_inv,(b p).left_inv hp]
  have hwO : w ∈ halfSpaceCoordinateOverlap (b p) (b q) := by
    refine ⟨⟨hwT,?_⟩,⟨b p y,hw⟩⟩
    change (b p).symm (I.symm w) ∈ (b q).source
    rwa [hBack]
  have heq : halfSpaceCoordinateChange (b p) (b q) =ᶠ[𝓝[range I] w] h := by
    filter_upwards [halfSpaceCoordinateOverlap_mem_nhdsWithin (b p) (b q) w hwO] with u hu
    exact normalizationRealFixedFillingCollarChart_transition p q u hu
  have hpA := (contDiffGroupoid ∞ J).subset_maximalAtlas (normalizationRealReflectionChart_fixed_mem_atlas p)
  have hqA := (contDiffGroupoid ∞ J).subset_maximalAtlas (normalizationRealReflectionChart_fixed_mem_atlas q)
  have hInv : ContMDiffAt J J ∞ (a p).symm (a p x) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hpA).contMDiffAt ((a p).open_target.mem_nhds ((a p).map_source hx.1))
  have hQ : ContMDiffAt J J ∞ (a q) ((a p).symm (a p x)) := by
    rw [(a p).left_inv hx.1]
    exact (contMDiffOn_of_mem_maximalAtlas hqA).contMDiffAt ((a q).open_source.mem_nhds hx.2)
  have hg : ContDiffAt ℝ ∞ g (a p x) := contMDiffAt_iff_contDiffAt.mp (hQ.comp _ hInv)
  let D := (ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ g (a p x))
  have hgDer : HasFDerivAt (fun u : ℝ × U => (u.1,g u.2)) D (t.val.val 0,a p x) := by
    have h₁ : HasFDerivAt (Prod.fst : ℝ × U → ℝ) (ContinuousLinearMap.fst ℝ ℝ U) (t.val.val 0,a p x) :=
      (ContinuousLinearMap.fst ℝ ℝ U).hasFDerivAt
    have h₂ : HasFDerivAt (Prod.snd : ℝ × U → U) (ContinuousLinearMap.snd ℝ ℝ U) (t.val.val 0,a p x) :=
      (ContinuousLinearMap.snd ℝ ℝ U).hasFDerivAt
    have hG : HasFDerivAt g (fderiv ℝ g (a p x)) (a p x) :=
      (hg.differentiableAt (by simp)).hasFDerivAt
    have hComp : HasFDerivAt (g ∘ (Prod.snd : ℝ × U → U))
        ((fderiv ℝ g (a p x)).comp (ContinuousLinearMap.snd ℝ ℝ U)) (t.val.val 0,a p x) :=
      hG.comp (t.val.val 0,a p x) h₂
    exact h₁.prodMk hComp
  have hDer : HasFDerivAt h
      ((L : ℝ × U →L[ℝ] E).comp (D.comp (L.symm : E →L[ℝ] ℝ × U))) w := by
    have hLw : L.symm w = (t.val.val 0,a p x) := L.symm_apply_apply _
    have hg' : HasFDerivAt (fun u : ℝ × U => (u.1,g u.2)) D (L.symm w) := by rw [hLw]; exact hgDer
    exact L.hasFDerivAt.comp w (hg'.comp w L.symm.hasFDerivAt)
  have hD : fderivWithin ℝ (halfSpaceCoordinateChange (b p) (b q)) (range I) w =
      ((L : ℝ × U →L[ℝ] E).comp (D.comp (L.symm : E →L[ℝ] ℝ × U))) := by
    rw [heq.fderivWithin_eq (heq.self_of_nhdsWithin hwO.2)]
    exact hDer.hasFDerivWithinAt.fderivWithin (I.uniqueDiffOn w hwO.2)
  rw [tangentBundleCore_coordChange]
  change fderivWithin ℝ (halfSpaceCoordinateChange (b p) (b q)) (range I) (I (b p y)) (L v) = _
  rw [hw,hD]
  change L (D (L.symm (L v))) = _
  rw [L.symm_apply_apply]
  rfl

/-- The Euclidean half-space split and the augmented tangent homogeneous
split use the same four coordinates. -/
theorem fixedFillingCollar_homogeneous_split (v : ℝ × U) :
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)) (L v) =
      realProjectivePivotSplit 0 v := by
  ext i
  simp [realProjectivePivotSplit,realProjectivePivotPermutation,realHalfSpaceConsLinearEquiv]
  rfl

/-- The induced projective tangent transitions between collar charts
are exactly those of the genuine normal projective bundle. -/
theorem normalizationRealFixedProjectiveCollar_linearTransition (p q x : F) (t : normalizationRealFixedFillingCollarInterval)
    (hx : x ∈ (a p).source ∩ (a q).source) :
    projectivizedFourTangentLinearTransition W
      (normalizationRealFixedProjectiveCollarIndex p) (normalizationRealFixedProjectiveCollarIndex q)
      (base x t) = normalizationRealNormalLinearTransition p q x := by
  let S := realProjectivePivotSplit 0
  let E₀ := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  apply ContinuousLinearMap.ext
  intro v
  let u := S.symm v
  have hv : v = S u := (S.apply_symm_apply v).symm
  have hE : E₀.symm v = L u := by
    apply E₀.injective
    rw [E₀.apply_symm_apply,fixedFillingCollar_homogeneous_split]
    exact hv
  change E₀ ((tangentBundleCore I W).coordChange _ _ (base x t) (E₀.symm v)) =
    S (normalizationRealNormalVectorCore.coordChange p q x (S.symm v))
  rw [hE, normalizationRealFixedFillingCollarChart_derivative p q x t hx,
    normalizationRealNormalVectorCore_coordChange,fixedFillingCollar_homogeneous_split]

end

end Uniruledness.AbelianCover
