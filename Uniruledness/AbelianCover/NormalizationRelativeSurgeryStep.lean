import Uniruledness.AbelianCover.CollaredNormalizationSurgeryState
import Uniruledness.AbelianCover.FramedTubeSphereSurgeryClass
import Uniruledness.AbelianCover.InteriorSurgerySimplyConnected
import Uniruledness.AbelianCover.SmoothProductCollarTransfer
import Uniruledness.AbelianCover.FiniteRelativeGeneratorElimination
import Uniruledness.AbelianCover.OrientedHalfSpaceInteriorSurgery

/-! Perform one interior two-sphere surgery on the collared
normalization bordism and eliminate a relative second-homotopy
generator. Both collars pass through the retained region. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set TopologicalSpace Topology
open scoped ContDiff Manifold Topology.Homotopy

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev Zmodel := Fin 3 → ℂ
private abbrev BordismModel := 𝓡∂ 7
private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev V := EuclideanSpace ℝ (Fin 5)
private abbrev Core := sphere (0 : E) 1
private abbrev Normal := sphere (0 : V) 1
private abbrev z₀ := normalizationExceptionalWallSphere OnePoint.infty

local instance : ChartedSpace Zmodel Z := normalizationComplexAnalyticChartedSpace
local instance : IsManifold 𝓘(ℝ, Zmodel) ω Z := normalizationComplexPoints_isRealManifold
local instance : Fact (finrank ℝ E = 2 + 1) := ⟨by simp [E]⟩
local instance : Fact (finrank ℝ V = 4 + 1) := ⟨by simp [V]⟩

private abbrev Cap (b : ℝ) := {v : E × Normal | ‖v.1‖ < b}
private abbrev Retained {W : Type} (ρ : W → ℝ) (a : ℝ) := {y : W | a < ρ y}

private def sphereParameter : C(OnePoint ℂ, Core) :=
  let h := onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp [Complex.finrank_real_complex])
  ⟨h, h.continuous⟩

private def normalPoint : Normal := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

variable {B : Type} [TopologicalSpace B]

/-- Data of an interior two-sphere surgery, retaining the incoming
normalization and identifying the original boundary with the new
boundary. -/
structure NormalizationInteriorTwoSphereSurgery
    (C C' : CollaredNormalizationSurgeryState B) where
  tube : OpenPartialHomeomorph (Core × V) C.carrier
  r : ℝ
  a : ℝ
  b : ℝ
  ha : 0 < a
  hab : a < b
  hbr : b < r
  tube_source : tube.source = univ ×ˢ ball (0 : V) r
  tube_interior : tube.target ⊆ BordismModel.interior C.carrier
  tube_smooth : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, V)) BordismModel ∞ tube tube.source
  tube_inv_smooth : ContMDiffOn BordismModel ((𝓡 2).prod 𝓘(ℝ, V)) ∞ tube.symm tube.target
  radial : C.carrier → ℝ
  radial_continuous : Continuous radial
  radius_eq : ∀ p v, ‖v‖ ≤ b → radial (tube (p, v)) = ‖v‖
  below_cap : radial ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b)
  overlap : OpenPartialHomeomorph (Retained radial a) (Cap b)
  overlap_source : overlap.source = {y | radial y.val < b}
  overlap_target : overlap.target = {y | a < ‖y.val.1‖}
  overlap_formula : ∀ y ∈ overlap.source, let p := tube.symm y.val
    (overlap y).val.1 = radial y.val • (p.1 : E) ∧
    ((overlap y).val.2 : V) = (radial y.val)⁻¹ • p.2
  identify : OpenOverlapGlue overlap ≃ₜ C'.carrier
  retained_smooth :
    let U : Opens C.carrier := ⟨{x | a < radial x}, isOpen_lt continuous_const radial_continuous⟩
    IsLocalDiffeomorph BordismModel BordismModel ∞ (fun x : U => identify (openOverlapGlueInl overlap x))
  boundary :
    letI := C.boundaryCharts
    letI := C'.boundaryCharts
    BordismModel.boundary C.carrier ≃ₘ^∞⟮𝓘(ℝ, Fin 6 → ℝ), 𝓘(ℝ, Fin 6 → ℝ)⟯
      BordismModel.boundary C'.carrier
  boundary_eq :
    letI := C.boundaryCharts
    letI := C'.boundaryCharts
    ∀ x : BordismModel.boundary C.carrier, ∃ u : Retained radial a,
      u.val = x.val ∧ (boundary x).val = identify (openOverlapGlueInl overlap u)
  incoming_eq : ∀ z : Z, ∃ u : Retained radial a,
    u.val = C.incoming z ∧ C'.incoming z = identify (openOverlapGlueInl overlap u)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 1800 in
/-- One surgery removes a prescribed generator modulo the incoming
second homotopy group and produces the data needed to continue. -/
theorem exists_normalization_interior_surgery_reduction_preserving_orientation [CompactSpace B]
    (C : CollaredNormalizationSurgeryState B) (k : HomotopyGroup (Fin 2) C.carrier C.basepoint) :
    ∃ (C' : CollaredNormalizationSurgeryState B)
      (L : HomotopyGroup (Fin 2) C.carrier C.basepoint →* HomotopyGroup (Fin 2) C'.carrier C'.basepoint),
        Nonempty (NormalizationInteriorTwoSphereSurgery C C') ∧
        Surjective L ∧ L.comp C.incomingSecondHomotopy = C'.incomingSecondHomotopy ∧
        L k ∈ C'.incomingSecondHomotopy.range ∧
        (PositiveJacobianAtlas BordismModel C.carrier → PositiveJacobianAtlas BordismModel C'.carrier) := by
  let F := C.incomingSecondHomotopy
  let q := QuotientAddGroup.mk' F.toAdditive.range (Additive.ofMul k)
  have hRep := C.compact_relative_tube_representatives
  obtain ⟨f, hf, hq, g, hFree, r, hr, tube, hTube, hCore, hInterior, hSmooth, hSmoothInv⟩ := hRep q
  let a := r / 4
  let c := r / 2
  let b := 3 * r / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hac : a < c := by dsimp [a, c]; linarith
  have hcb : c < b := by dsimp [c, b]; linarith
  have hbr : b < r := by dsimp [b]; linarith
  letI : ChartedSpace (EuclideanHalfSpace (2 + 4 + 1)) C.carrier := C.charted
  letI : IsManifold (𝓡∂ (2 + 4 + 1)) ∞ C.carrier := C.smooth
  obtain ⟨ρ, hρ, e, hES, hET, hSwap, hRadius, hBelow, hOverlap, cap, hLoc, hCompact, hHausdorff,
    hPos, hMan, D, hD⟩ := exists_halfSpaceInteriorFramedSurgery_preserving_orientation (m := 2) (n := 4)
      (by decide) (by decide) (sphereParameter OnePoint.infty) normalPoint tube hSmooth hSmoothInv ha hac hcb hbr hTube
  let U : Opens C.carrier := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
  let W' := OpenOverlapGlue e
  letI := cap
  letI := openOverlapChartedSpace (E := EuclideanHalfSpace 7) e
  letI := hCompact
  letI := hHausdorff
  letI := hMan
  letI : LocallyPathConnectedSpace C.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 7) C.carrier
  letI := linearBoundaryChartedSpace (𝓡∂ (2 + 4 + 1)) (halfSpaceLinearBoundaryCoordinates (2 + 4))
    (M := C.carrier)
  letI := linearBoundaryChartedSpace (𝓡∂ (2 + 4 + 1)) (halfSpaceLinearBoundaryCoordinates (2 + 4))
    (M := W')
  let hConn : SimplyConnectedSpace W' := interiorFramedSurgery_simplyConnected BordismModel tube
    (m := 2) (n := 4) (by decide) (by decide) (sphereParameter OnePoint.infty) normalPoint
    ha hac hcb hbr hTube ρ hρ hRadius hBelow e hET
  let j : C(U, W') := ⟨openOverlapGlueInl e, (openOverlapGlueInl_isOpenEmbedding e).continuous⟩
  have hBoundaryRadius (x : C.carrier) (hx : x ∈ BordismModel.boundary C.carrier) : b ≤ ρ x := by
    by_contra! h
    have hx' : x ∈ ρ ⁻¹' Iio b := h
    rw [hBelow] at hx'
    obtain ⟨p, hp, rfl⟩ := hx'
    have hps : p ∈ tube.source := hTube.symm ▸ ⟨hp.1, ball_subset_ball hbr.le hp.2⟩
    exact (BordismModel.isBoundaryPoint_iff_not_isInteriorPoint _).mp hx (hInterior (tube.map_source hps))
  have hRetained (x : C.carrier) (hx : x ∈ BordismModel.boundary C.carrier) : x ∈ U :=
    (hac.trans hcb).trans_le (hBoundaryRadius x hx)
  let i : C(Z, U) := ⟨fun z => ⟨C.incoming z, hRetained _ (C.incoming_mem_boundary z)⟩,
    C.incoming.continuous.subtype_mk _⟩
  have hBase : c ≤ ρ (i z₀).val := hcb.le.trans (hBoundaryRadius _ (C.incoming_mem_boundary z₀))
  have hNewBoundary (x : W') (hx : x ∈ (BordismModel.interior W')ᶜ) :
      ∃ u : U, u.val ∈ (BordismModel.interior C.carrier)ᶜ ∧ j u = x := by
    let p : BordismModel.boundary W' := ⟨x, (BordismModel.compl_interior (M := W')) ▸ hx⟩
    obtain ⟨u, hu, he⟩ := hD (D.symm p)
    refine ⟨u, ?_, he.symm.trans ?_⟩
    · rw [BordismModel.compl_interior, hu]
      exact (D.symm p).property
    · exact congrArg Subtype.val (D.apply_symm_apply p)
  have hLocPres (u : U) (hu : u.val ∈ BordismModel.interior C.carrier) :
      j u ∈ BordismModel.interior W' :=
    ((hLoc u).isInteriorPoint_iff (by simp)).mp
      (((isLocalDiffeomorph_opensInclusion (I := BordismModel) U u).isInteriorPoint_iff (by simp)).mpr hu)
  have hIncomingZero (z : Z) : (C.incomingCollar (z, ⟨0, C.incomingZero⟩)).val ∈ U :=
    hRetained _ (C.incoming_mem_boundary z)
  obtain ⟨V', hV', hVZero, hVRetain, A', d', hd'⟩ :=
    exists_transferred_smooth_product_collar C.incomingRegion U C.incomingInterval ⟨0, C.incomingZero⟩
      C.incomingCollar hIncomingZero j hLoc (openOverlapGlueInl_isOpenEmbedding e).injective
  have hBoundaryZero (u : B) : (C.boundaryCollar (u, ⟨0, le_rfl, zero_lt_one⟩)).val ∈ U := by
    exact hRetained _ (C.boundary_zero_mem_boundary u)
  obtain ⟨U', e', hB', hInt', hZero'⟩ := exists_transferred_compact_boundary_collar C.boundaryRegion U
    C.boundaryCollar hBoundaryZero (BordismModel.interior C.carrier) (BordismModel.interior W')
    ((BordismModel.compl_interior (M := C.carrier)).symm ▸ C.boundary_subset) C.positive_interior
    j (openOverlapGlueInl_isOpenEmbedding e) hLocPres hNewBoundary
  let C' : CollaredNormalizationSurgeryState B :=
    { carrier := W', topology := inferInstance, charted := inferInstance, smooth := hMan
      compact := hCompact, hausdorff := hHausdorff, simplyConnected := hConn
      incomingRegion := A', incomingInterval := V', incomingZero := hVZero, incomingCollar := d'
      boundaryRegion := U', boundaryCollar := e'
      boundary_subset := (BordismModel.compl_interior (M := W')) ▸ hB'
      boundary_zero_mem_boundary := fun u => by
        have he := hZero' u
        change (e' (u, ⟨0, le_rfl, zero_lt_one⟩)).val = _ at he
        rw [he]
        exact ((hLoc _).isBoundaryPoint_iff (by simp)).mp
          (((isLocalDiffeomorph_opensInclusion (I := BordismModel) U _).isBoundaryPoint_iff (by simp)).mpr
            (C.boundary_zero_mem_boundary u))
      positive_interior := hInt' }
  have hi : C'.incoming = j.comp i := by
    ext z
    exact hd' z ⟨0, hVZero⟩
  have hFree' : f.Homotopic (framedTubeTranslatedSphere tube hTube sphereParameter 0
      (by simpa using hr)) := by
    have he : g.comp sphereParameter =
        framedTubeTranslatedSphere tube hTube sphereParameter 0 (by simpa using hr) :=
      ContinuousMap.ext fun z => (hCore (sphereParameter z)).symm
    exact he ▸ hFree
  obtain ⟨L, hL, hKill, hComm, _⟩ := exists_secondHomotopy_surgery_surjection_killing_core tube
    ha hac hcb hbr hTube ρ hρ hRadius hBelow e hES hET hOverlap normalPoint
    (by simp) (by simp) i z₀ hBase f hf sphereParameter hFree'
  let K := homotopyGroupInducedMap (N := Fin 2) (x := z₀) (j.comp i) rfl
  have hMapRange : L k ∈ K.range :=
    maps_into_incoming_range_of_killed_relative_lift F K L hComm hKill hq
  have hLift (p : C(Z, W')) (hp : p = j.comp i) :
      ∃ L' : HomotopyGroup (Fin 2) C.carrier C.basepoint →* HomotopyGroup (Fin 2) W' (p z₀),
        Surjective L' ∧ L'.comp F = homotopyGroupInducedMap p rfl ∧ L' k ∈ (homotopyGroupInducedMap p rfl).range := by
    subst p
    exact ⟨L, hL, hComm, hMapRange⟩
  obtain ⟨L', hL', hComm', hRange'⟩ := hLift C'.incoming hi
  refine ⟨C', L', ⟨{ tube := tube, r := r, a := a, b := b, ha := ha, hab := hac.trans hcb, hbr := hbr
                     tube_source := hTube, tube_interior := hInterior, tube_smooth := hSmooth
                     tube_inv_smooth := hSmoothInv, radial := ρ, radial_continuous := hρ
                     radius_eq := hRadius, below_cap := hBelow, overlap := e
                     overlap_source := hES, overlap_target := hET, overlap_formula := hSwap
                     identify := Homeomorph.refl W', retained_smooth := hLoc, boundary := D
                     boundary_eq := hD, incoming_eq := ?_ }⟩, hL', hComm', hRange', hPos⟩
  intro z
  exact ⟨i z, rfl, DFunLike.congr_fun hi z⟩

/-- One interior two-sphere surgery eliminates a relative generator
while transporting both of the original collars. -/
theorem exists_normalization_interior_surgery_reduction [CompactSpace B]
    (C : CollaredNormalizationSurgeryState B) (k : HomotopyGroup (Fin 2) C.carrier C.basepoint) :
    ∃ (C' : CollaredNormalizationSurgeryState B)
      (L : HomotopyGroup (Fin 2) C.carrier C.basepoint →* HomotopyGroup (Fin 2) C'.carrier C'.basepoint),
        Nonempty (NormalizationInteriorTwoSphereSurgery C C') ∧
        Surjective L ∧ L.comp C.incomingSecondHomotopy = C'.incomingSecondHomotopy ∧
        L k ∈ C'.incomingSecondHomotopy.range := by
  obtain ⟨C', L, hS, hL, hComp, hK, _⟩ := exists_normalization_interior_surgery_reduction_preserving_orientation C k
  exact ⟨C', L, hS, hL, hComp, hK⟩

/-- Interior two-sphere surgeries make the incoming second homotopy
group surject, with orientation extending through every surgery. -/
theorem exists_normalization_collared_surgery_sequence_surjective_secondHomotopy_preserving_orientation
    [CompactSpace B] (C : CollaredNormalizationSurgeryState B) :
    ∃ C' : CollaredNormalizationSurgeryState B,
      Relation.ReflTransGen (fun S T => Nonempty (NormalizationInteriorTwoSphereSurgery S T)) C C' ∧
      Surjective C'.incomingSecondHomotopy ∧
      (PositiveJacobianAtlas BordismModel C.carrier → PositiveJacobianAtlas BordismModel C'.carrier) := by
  let G (S : CollaredNormalizationSurgeryState B) := HomotopyGroup (Fin 2) S.carrier S.basepoint
  let Step (S T : CollaredNormalizationSurgeryState B) :=
    Nonempty (NormalizationInteriorTwoSphereSurgery S T) ∧
      (PositiveJacobianAtlas BordismModel S.carrier → PositiveJacobianAtlas BordismModel T.carrier)
  letI : Group.FG (G C) := C.secondHomotopy_fg
  have red (S : CollaredNormalizationSurgeryState B) (k : G S) :
      ∃ (T : CollaredNormalizationSurgeryState B) (L : G S →* G T), Step S T ∧ Surjective L ∧
        L.comp S.incomingSecondHomotopy = T.incomingSecondHomotopy ∧ L k ∈ T.incomingSecondHomotopy.range := by
    obtain ⟨T, L, hS, hL, hComp, hRange, hPos⟩ :=
      exists_normalization_interior_surgery_reduction_preserving_orientation S k
    exact ⟨T, L, ⟨hS, hPos⟩, hL, hComp, hRange⟩
  have hConsequences (T : CollaredNormalizationSurgeryState B) (hSeq : Relation.ReflTransGen Step C T) :
      Relation.ReflTransGen (fun S T => Nonempty (NormalizationInteriorTwoSphereSurgery S T)) C T ∧
      (PositiveJacobianAtlas BordismModel C.carrier → PositiveJacobianAtlas BordismModel T.carrier) := by
    induction hSeq with
    | refl => exact ⟨.refl, id⟩
    | tail _ h ih => exact ⟨ih.1.tail h.1, h.2 ∘ ih.2⟩
  obtain ⟨C', hSeq, hSurj⟩ := exists_surjective_incoming_after_finitely_many_reductions G
    CollaredNormalizationSurgeryState.incomingSecondHomotopy Step red C
  obtain ⟨hWeak, hPos⟩ := hConsequences C' hSeq
  exact ⟨C', hWeak, hSurj, hPos⟩

/-- A finite sequence of interior two-sphere surgeries makes the
incoming second homotopy group surject onto that of the bordism. -/
theorem exists_normalization_collared_surgery_sequence_surjective_secondHomotopy
    [CompactSpace B] (C : CollaredNormalizationSurgeryState B) :
    ∃ C' : CollaredNormalizationSurgeryState B,
      Relation.ReflTransGen (fun S T => Nonempty (NormalizationInteriorTwoSphereSurgery S T)) C C' ∧
      Surjective C'.incomingSecondHomotopy := by
  obtain ⟨C', hSeq, hSurj, _⟩ :=
    exists_normalization_collared_surgery_sequence_surjective_secondHomotopy_preserving_orientation C
  exact ⟨C', hSeq, hSurj⟩

/-- A chain of interior surgeries leaves the entire smooth boundary
diffeomorphic and carries the incoming parametrization along it. -/
theorem normalization_interior_surgery_sequence_boundary_diffeomorph
    {C C' : CollaredNormalizationSurgeryState B}
    (h : Relation.ReflTransGen (fun S T => Nonempty (NormalizationInteriorTwoSphereSurgery S T)) C C') :
    letI := C.boundaryCharts
    letI := C'.boundaryCharts
    ∃ D : BordismModel.boundary C.carrier ≃ₘ^∞⟮𝓘(ℝ, Fin 6 → ℝ), 𝓘(ℝ, Fin 6 → ℝ)⟯
        BordismModel.boundary C'.carrier,
      ∀ z : Z, D (C.incomingBoundary z) = C'.incomingBoundary z := by
  induction h with
  | refl =>
    letI := C.boundaryCharts
    exact ⟨Diffeomorph.refl _ _ _, fun _ => rfl⟩
  | @tail A A' hCA hAA' ih =>
    letI := C.boundaryCharts
    letI := A.boundaryCharts
    letI := A'.boundaryCharts
    obtain ⟨D, hD⟩ := ih
    obtain ⟨S⟩ := hAA'
    refine ⟨D.trans S.boundary, ?_⟩
    intro z
    change S.boundary (D (C.incomingBoundary z)) = A'.incomingBoundary z
    rw [hD z]
    obtain ⟨u, hu, he⟩ := S.boundary_eq (A.incomingBoundary z)
    obtain ⟨v, hv, hv'⟩ := S.incoming_eq z
    have huv : u = v := Subtype.ext (hu.trans hv.symm)
    apply Subtype.ext
    exact (he.trans (congrArg (fun w => S.identify (openOverlapGlueInl S.overlap w)) huv)).trans hv'.symm

end

end Uniruledness.AbelianCover
