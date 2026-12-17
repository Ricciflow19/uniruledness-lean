import Uniruledness.AbelianCover.FramedCircleTubeRetainedTransfer
import Uniruledness.AbelianCover.FramedSurgeryFundamentalGroupQuotient
import Uniruledness.AbelianCover.FundamentalGroupCircleRepresentative
import Uniruledness.AbelianCover.NormalizationCollarSurgeryTransfer
import Uniruledness.AbelianCover.OrientedHalfSpaceInteriorSurgery

/-! One interior circle surgery in a compact connected collared
normalization manifold. The marked incoming boundary, the full
boundary collar, and a boundary basepoint are carried along. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set TopologicalSpace Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev Model := 𝓡∂ 7
private abbrev V := EuclideanSpace ℝ (Fin 6)
private abbrev Normal := sphere (0 : V) 1
private abbrev Cap (b : ℝ) := {v : ℂ × Normal | ‖v.1‖ < b}

local instance normalizationCircleSurgery_coreDim : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
local instance normalizationCircleSurgery_normalDim : Fact (finrank ℝ V = 5 + 1) := ⟨by simp [V]⟩

private def normalPoint : Normal := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

variable {B : Type} [TopologicalSpace B]

/-- The stage of circle surgery carries a boundary basepoint and
the original incoming normalization collar. -/
structure CollaredNormalizationCircleState (B : Type) [TopologicalSpace B]
    extends CollaredNormalizationManifold B where
  [connected : PathConnectedSpace toCollaredNormalizationManifold.carrier]
  point : toCollaredNormalizationManifold.carrier
  point_boundary : point ∈ Model.boundary toCollaredNormalizationManifold.carrier

attribute [instance] CollaredNormalizationCircleState.connected

namespace CollaredNormalizationCircleState

/-- The fundamental-group class of a circle with a path to the
retained basepoint. -/
def circleClass (C : CollaredNormalizationCircleState B) (f : C(Circle, C.carrier)) :
    FundamentalGroup C.carrier C.point :=
  transportedLoop (PathConnectedSpace.somePath C.point (f 1)) (fundamentalCircleLoop.map f.continuous)

end CollaredNormalizationCircleState

/-- The retained region and radial cap of an interior circle surgery,
with the resulting smooth identification of the marked boundary. -/
structure NormalizationInteriorCircleSurgery (C C' : CollaredNormalizationCircleState B) where
  frame : FramedInteriorCircleTube Model C.carrier 6
  a : ℝ
  b : ℝ
  ha : 0 < a
  hab : a < b
  hbr : b < frame.radius
  radial : C.carrier → ℝ
  radial_continuous : Continuous radial
  radius_eq : ∀ p v, ‖v‖ ≤ b → radial (frame.tube (p, v)) = ‖v‖
  below_cap : radial ⁻¹' Iio b = frame.tube '' (univ ×ˢ ball (0 : V) b)
  overlap : OpenPartialHomeomorph
    (⟨{x | a < radial x}, isOpen_lt continuous_const radial_continuous⟩ : Opens C.carrier) (Cap b)
  overlap_source : overlap.source = {y | radial y.val < b}
  overlap_target : overlap.target = {y | a < ‖y.val.1‖}
  overlap_formula : ∀ y ∈ overlap.source, let p := frame.tube.symm y.val
    (overlap y).val.1 = radial y.val • (p.1 : ℂ) ∧
    ((overlap y).val.2 : V) = (radial y.val)⁻¹ • p.2
  identify : OpenOverlapGlue overlap ≃ₜ C'.carrier
  retained_smooth : IsLocalDiffeomorph Model Model ∞ (identify ∘ openOverlapGlueInl overlap)
  retained_connected : PathConnectedSpace {x : C.carrier | a < radial x}
  point_retained : a < radial C.point
  point_eq : identify (openOverlapGlueInl overlap ⟨C.point, point_retained⟩) = C'.point
  boundary :
    letI := C.toCollaredNormalizationManifold.boundaryCharts
    letI := C'.toCollaredNormalizationManifold.boundaryCharts
    Model.boundary C.carrier ≃ₘ^∞⟮𝓘(ℝ, Fin 6 → ℝ), 𝓘(ℝ, Fin 6 → ℝ)⟯ Model.boundary C'.carrier
  boundary_eq :
    letI := C.toCollaredNormalizationManifold.boundaryCharts
    letI := C'.toCollaredNormalizationManifold.boundaryCharts
    ∀ x : Model.boundary C.carrier, ∃ u : {v : C.carrier | a < radial v},
      u.val = x.val ∧ (boundary x).val = identify (openOverlapGlueInl overlap u)
  incoming_eq :
    letI := C.toCollaredNormalizationManifold.boundaryCharts
    letI := C'.toCollaredNormalizationManifold.boundaryCharts
    ∀ z : Z, boundary (C.toCollaredNormalizationManifold.incomingBoundary z) =
      C'.toCollaredNormalizationManifold.incomingBoundary z

namespace NormalizationInteriorCircleSurgery

/-- The open region left unchanged by the surgery. -/
abbrev retained {C C' : CollaredNormalizationCircleState B}
    (D : NormalizationInteriorCircleSurgery C C') : Opens C.carrier :=
  ⟨{x | D.a < D.radial x}, isOpen_lt continuous_const D.radial_continuous⟩

/-- The inclusion of the retained region in the original manifold. -/
def originalInclusion {C C' : CollaredNormalizationCircleState B}
    (D : NormalizationInteriorCircleSurgery C C') : C(D.retained, C.carrier) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of the retained region into the new manifold. -/
def newInclusion {C C' : CollaredNormalizationCircleState B}
    (D : NormalizationInteriorCircleSurgery C C') : C(D.retained, C'.carrier) :=
  ⟨D.identify ∘ openOverlapGlueInl D.overlap,
    D.identify.continuous.comp (openOverlapGlueInl_isOpenEmbedding D.overlap).continuous⟩

end NormalizationInteriorCircleSurgery

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 85000 in
set_option maxRecDepth 1900 in
/-- Circle surgery is a surjection on the fundamental group at the
retained boundary basepoint. Its core class is killed, and the
surjection is characterized on loops in the retained region. -/
theorem exists_normalization_interior_circle_surgery_preserving_orientation [CompactSpace B]
    (C : CollaredNormalizationCircleState B) (F : FramedInteriorCircleTube Model C.carrier 6) :
    ∃ (C' : CollaredNormalizationCircleState B) (D : NormalizationInteriorCircleSurgery C C')
      (L : FundamentalGroup C.carrier C.point →* FundamentalGroup C'.carrier C'.point),
      D.frame = F ∧ Surjective L ∧ L (C.circleClass F.core) = 1 ∧
      L.comp (FundamentalGroup.map D.originalInclusion ⟨C.point, D.point_retained⟩) =
        FundamentalGroup.mapOfEq D.newInclusion D.point_eq ∧
      (PositiveJacobianAtlas Model C.carrier → PositiveJacobianAtlas Model C'.carrier) := by
  let r := F.radius
  let a := r / 4
  let c := r / 2
  let b := 3 * r / 4
  have hr : 0 < r := F.radius_pos
  have ha : 0 < a := by dsimp [a]; positivity
  have hac : a < c := by dsimp [a, c]; linarith
  have hcb : c < b := by dsimp [c, b]; linarith
  have hbr : b < r := by dsimp [b]; linarith
  letI : ChartedSpace (EuclideanHalfSpace (1 + 5 + 1)) C.carrier := C.charted
  letI : IsManifold (𝓡∂ (1 + 5 + 1)) ∞ C.carrier := C.smooth
  obtain ⟨ρ, hρ, e, hES, hET, hSwap, hRadius, hBelow, _, cap, hLoc, hCompact, hHausdorff,
    hPos, hMan, D, hD⟩ := exists_halfSpaceInteriorFramedSurgery_preserving_orientation (m := 1) (n := 5)
      (by decide) (by decide) (1 : Circle) normalPoint F.tube F.smooth F.inv_smooth ha hac hcb hbr F.tube_source
  let U : Opens C.carrier := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
  let W' := OpenOverlapGlue e
  letI := cap
  letI := openOverlapChartedSpace (E := EuclideanHalfSpace 7) e
  letI := hCompact
  letI := hHausdorff
  letI := hMan
  letI : LocallyPathConnectedSpace C.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 7) C.carrier
  letI := C.toCollaredNormalizationManifold.boundaryCharts
  letI := linearBoundaryChartedSpace Model (halfSpaceLinearBoundaryCoordinates 6) (M := W')
  let j : C(U, W') := ⟨openOverlapGlueInl e, (openOverlapGlueInl_isOpenEmbedding e).continuous⟩
  have hB (x : C.carrier) (hx : x ∈ Model.boundary C.carrier) : x ∈ U := by
    change a < ρ x
    by_contra! h
    have hx' : x ∈ ρ ⁻¹' Iio b := h.trans_lt (hac.trans hcb)
    rw [hBelow] at hx'
    obtain ⟨p, hp, rfl⟩ := hx'
    have hps : p ∈ F.tube.source := F.tube_source.symm ▸ ⟨hp.1, ball_subset_ball hbr.le hp.2⟩
    exact (Model.isBoundaryPoint_iff_not_isInteriorPoint _).mp hx (F.interior (F.tube.map_source hps))
  have hNew (x : W') (hx : x ∈ Model.boundary W') :
      ∃ u : U, u.val ∈ Model.boundary C.carrier ∧ j u = x := by
    let p : Model.boundary W' := ⟨x, hx⟩
    obtain ⟨u, hu, he⟩ := hD (D.symm p)
    exact ⟨u, hu ▸ (D.symm p).property, he.symm.trans (congrArg Subtype.val (D.apply_symm_apply p))⟩
  obtain ⟨A, T, hZero, d, hd, A', d', hB', hZero', hInt'⟩ :=
    transfer_normalization_and_boundary_collars C.toCollaredNormalizationManifold U
      (fun _ hx => hB _ hx) j hLoc (openOverlapGlueInl_isOpenEmbedding e) hNew
  let x : U := ⟨C.point, hB C.point C.point_boundary⟩
  obtain ⟨L, hUR, hConn, hSurj, hComm, hKill⟩ :=
    exists_framedSurgery_fundamentalGroup_quotient Model F.tube (m := 1) (n := 5)
      (by decide) (by decide) (1 : Circle) normalPoint ha hac hcb hbr F.tube_source
      ρ hρ hRadius hBelow e hES hET x
  let C' : CollaredNormalizationCircleState B :=
    { carrier := W', topology := inferInstance, charted := inferInstance, smooth := hMan
      compact := hCompact, hausdorff := hHausdorff, connected := hConn
      incomingRegion := A, incomingInterval := T, incomingZero := hZero, incomingCollar := d
      boundaryRegion := A', boundaryCollar := d', boundary_subset := hB'
      boundary_zero_mem_boundary := hZero', positive_interior := hInt'
      point := j x, point_boundary := ((hLoc x).isBoundaryPoint_iff (by simp)).mp
        (((isLocalDiffeomorph_opensInclusion (I := Model) U x).isBoundaryPoint_iff (by simp)).mpr C.point_boundary) }
  have hMark (z : Z) :
      D (C.toCollaredNormalizationManifold.incomingBoundary z) =
        C'.toCollaredNormalizationManifold.incomingBoundary z := by
    apply Subtype.ext
    obtain ⟨u, hu, he⟩ := hD (C.toCollaredNormalizationManifold.incomingBoundary z)
    exact he.trans ((congrArg j (Subtype.ext hu)).trans (hd z).symm)
  let S : NormalizationInteriorCircleSurgery C C' :=
    { frame := F, a := a, b := b, ha := ha, hab := hac.trans hcb, hbr := hbr
      radial := ρ, radial_continuous := hρ, radius_eq := hRadius, below_cap := hBelow
      overlap := e, overlap_source := hES, overlap_target := hET, overlap_formula := hSwap
      identify := Homeomorph.refl W', retained_smooth := hLoc, retained_connected := hUR
      point_retained := x.property, point_eq := rfl, boundary := D, boundary_eq := hD, incoming_eq := hMark }
  refine ⟨C', S, L, rfl, hSurj, ?_, ?_, hPos⟩
  · let f₀ := framedTubeTranslatedSphere F.tube F.tube_source (ContinuousMap.id Circle) (0 : V)
      (by simpa using hr)
    have hCore : f₀ = F.core := ContinuousMap.ext F.tube_core
    have hKill₀ : L (C.circleClass f₀) = 1 :=
      hKill (PathConnectedSpace.somePath C.point (f₀ 1)) fundamentalCircleLoop
    exact (congrArg (fun f => L (C.circleClass f)) hCore).symm.trans hKill₀
  · exact hComm.trans (fundamentalGroup_mapOfEq_rfl (a := x) j).symm

/-- Circle surgery kills the attaching-circle class and preserves the
incoming boundary identification. -/
theorem exists_normalization_interior_circle_surgery [CompactSpace B]
    (C : CollaredNormalizationCircleState B) (F : FramedInteriorCircleTube Model C.carrier 6) :
    ∃ (C' : CollaredNormalizationCircleState B) (D : NormalizationInteriorCircleSurgery C C')
      (L : FundamentalGroup C.carrier C.point →* FundamentalGroup C'.carrier C'.point),
      D.frame = F ∧ Surjective L ∧ L (C.circleClass F.core) = 1 ∧
      L.comp (FundamentalGroup.map D.originalInclusion ⟨C.point, D.point_retained⟩) =
        FundamentalGroup.mapOfEq D.newInclusion D.point_eq := by
  obtain ⟨C', D, L, hFrame, hL, hKill, hComp, _⟩ :=
    exists_normalization_interior_circle_surgery_preserving_orientation C F
  exact ⟨C', D, L, hFrame, hL, hKill, hComp⟩

end

end Uniruledness.AbelianCover
