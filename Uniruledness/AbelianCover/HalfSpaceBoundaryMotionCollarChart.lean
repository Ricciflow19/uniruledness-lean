import Uniruledness.AbelianCover.HalfSpaceBoundaryMotionLocalInverse
import Uniruledness.AbelianCover.HalfSpaceBoundaryAtlas

/-!
# A genuine collar chart of the original smooth boundary
-/

namespace Uniruledness.AbelianCover

open Function Filter Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev U (d : ℕ) := Fin d → ℝ
private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
private abbrev H (d : ℕ) := EuclideanHalfSpace (d+1)
private abbrev I (d : ℕ) := 𝓡∂ (d+1)
private abbrev J (d : ℕ) := 𝓘(ℝ,U d)
private abbrev T := EuclideanHalfSpace 1
private abbrev I₁ := 𝓡∂ 1

variable {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (H d) M] [IsManifold (I d) ∞ M]

local instance boundaryMotionBoundaryCharts : ChartedSpace (U d) ((I d).boundary M) :=
  linearBoundaryChartedSpace (I d) (halfSpaceLinearBoundaryCoordinates d)
local instance boundaryMotionBoundarySmooth : IsManifold (J d) ∞ ((I d).boundary M) :=
  linearBoundary_isManifold (I d) (halfSpaceLinearBoundaryCoordinates d)

private abbrev P (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (H d) M] := (I d).boundary M

/-- A supported inward motion as a map on the actual boundary times
the full nonnegative half-line. -/
def halfSpaceBoundaryMotionCollarMap (move : ℝ → M → M) (p : P d M × T) : M :=
  move (p.2.val 0) p.1.val

private theorem boundaryChart_coordinate (p q : P d M)
    (hq : q.val ∈ (chartAt (H d) p.val).source) :
    (I d) (chartAt (H d) p.val q.val) =
      realHalfSpaceConsLinearEquiv d (0,chartAt (U d) p q) := by
  have hZero := (halfSpaceBoundaryPoint_iff_chart_zero (chartAt (H d) p.val)
    (chart_mem_atlas _ _) q.val hq).mp q.property
  rw [linearBoundary_chartAt_apply (I d) (halfSpaceLinearBoundaryCoordinates d) p q]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hZero
  · rfl

private theorem boundaryChart_inverse (p : P d M) (z : U d)
    (hz : z ∈ (chartAt (U d) p).target) :
    ((chartAt (U d) p).symm z).val =
      (chartAt (H d) p.val).symm ((I d).symm (realHalfSpaceConsLinearEquiv d (0,z))) := by
  rw [linearBoundary_chartAt_symm_coe (I d) (halfSpaceLinearBoundaryCoordinates d) p z hz]
  rfl

set_option maxHeartbeats 8000000 in
/-- A motion with positive normal velocity in a boundary chart gives
a local diffeomorphism of the actual product collar near its zero slice. -/
theorem halfSpaceBoundaryMotionCollarMap_isLocalDiffeomorphAt
    (move : ℝ → M → M) (p : P d M)
    (F : HalfSpaceBoundaryMotionExtension move (chartAt (H d) p.val)
      (realHalfSpaceConsLinearEquiv d (0,chartAt (U d) p p)))
    (hPos : 0 < F.normalVelocity) :
    IsLocalDiffeomorphAt ((J d).prod I₁) (I d) ∞ (halfSpaceBoundaryMotionCollarMap move) (p,0) := by
  let b := chartAt (U d) p
  let c := chartAt (H d) p.val
  let L := realHalfSpaceConsLinearEquiv d
  let z := b p
  let w := L (0,z)
  let Q := halfSpaceBoundaryMotionModel d
  have hp : p ∈ b.source := mem_chart_source _ _
  have hcp : p.val ∈ c.source := mem_chart_source _ _
  have hw : (I d) (c p.val) = w := boundaryChart_coordinate p p hcp
  have hQw : Q w = (0,w) := halfSpaceBoundaryMotionModel_apply d 0 z
  have hQT : Tendsto Q (𝓝 w) (𝓝 (0,w)) := by
    have h := Q.continuous.continuousAt (x := w)
    change Tendsto Q (𝓝 w) (𝓝 (Q w)) at h
    rwa [hQw] at h
  have hQrange (v : E d) (hv : v ∈ range (I d)) : Q v ∈ halfSpaceBoundaryMotionDomain d := by
    obtain ⟨⟨t,y⟩,rfl⟩ := L.surjective v
    rw [halfSpaceBoundaryMotionModel_apply]
    rw [range_modelWithCornersEuclideanHalfSpace] at hv
    exact ⟨hv,mem_range_self (⟨L (0,y),le_rfl⟩ : H d)⟩
  let R : Set (E d) := {v | v ∈ range (I d) →
    let q := Q v
    let x := c.symm ((I d).symm q.2)
    move q.1 x ∈ c.source ∧ (I d) (c (move q.1 x)) = F.collarFormula v}
  have hR : R ∈ 𝓝 w := by
    have hBase := eventually_nhdsWithin_iff.mp F.agrees
    filter_upwards [hQT.eventually hBase] with v hv
    intro hvR
    exact hv (hQrange v hvR)
  obtain ⟨e,he,hE⟩ := F.collarFormula_localInverse z hPos R hR
  let B : PartialDiffeomorph (J d) (J d) (P d M) (U d) ∞ :=
    { toPartialEquiv := b.toPartialEquiv
      open_source := b.open_source
      open_target := b.open_target
      contMDiffOn_toFun := contMDiffOn_chart (I := J d) (n := ∞) (x := p)
      contMDiffOn_invFun := contMDiffOn_chart_symm (I := J d) (n := ∞) (x := p) }
  let C : PartialDiffeomorph (I d) (I d) M (H d) ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := contMDiffOn_chart (I := I d) (n := ∞) (x := p.val)
      contMDiffOn_invFun := contMDiffOn_chart_symm (I := I d) (n := ∞) (x := p.val) }
  let K := (PartialDiffeomorph.prodMap B (Diffeomorph.refl I₁ T ∞).toPartialDiffeomorph).trans
    (halfSpaceProductModelDiffeomorph d).toPartialDiffeomorph
  let D := (K.trans e).trans C.symm
  have hKp : K (p,0) = c p.val := Subtype.ext hw.symm
  have hEp : c p.val ∈ e.source := by
    have hEq : c p.val = (⟨L (0,z),le_rfl⟩ : H d) := Subtype.ext hw
    rw [hEq]
    exact he
  have hEc : e (c p.val) = c p.val := by
    apply Subtype.ext
    have hVal := (hE _ hEp).2
    change (e (c p.val)).val = F.collarFormula ((c p.val).val) at hVal
    rw [show (c p.val).val = w from hw,F.collarFormula_zero] at hVal
    exact hVal.trans hw.symm
  have hKsrc : (p,0) ∈ K.source := by
    change ((p ∈ b.source ∧ (0 : T) ∈ univ) ∧ (b p, (0 : T)) ∈ univ)
    exact ⟨⟨hp,mem_univ _⟩,mem_univ _⟩
  refine ⟨D, ?_, ?_⟩
  · change ((p,0) ∈ K.source ∧ K (p,0) ∈ e.source) ∧ e (K (p,0)) ∈ c.target
    rw [hKp,hEc]
    exact ⟨⟨hKsrc,hEp⟩,c.map_source hcp⟩
  · intro q hq
    have hqK : q ∈ K.source := hq.1.1
    have hqe : K q ∈ e.source := hq.1.2
    have hqb : q.1 ∈ b.source := hqK.1.1
    have hqT : b q.1 ∈ b.target := b.map_source hqb
    have hBack := boundaryChart_inverse p (b q.1) hqT
    rw [b.left_inv hqb] at hBack
    have hK : (K q).val = L (q.2.val 0,b q.1) := rfl
    have hQ : Q (K q).val = (q.2.val 0,L (0,b q.1)) := by
      rw [hK,halfSpaceBoundaryMotionModel_apply]
    have hData := hE (K q) hqe
    have hAg := hData.1 (mem_range_self (K q))
    change move (Q (K q).val).1 (c.symm ((I d).symm (Q (K q).val).2)) ∈ c.source ∧
      (I d) (c (move (Q (K q).val).1 (c.symm ((I d).symm (Q (K q).val).2)))) =
        F.collarFormula (K q).val at hAg
    rw [hQ,← hBack,← hData.2] at hAg
    have hChart : e (K q) = c (move (q.2.val 0) q.1.val) := (I d).injective hAg.2.symm
    change move (q.2.val 0) q.1.val = c.symm (e (K q))
    rw [hChart,c.left_inv hAg.1]

end

end Uniruledness.AbelianCover
