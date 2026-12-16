import Uniruledness.AbelianCover.HalfSpaceInteriorChartInAmbient
import Uniruledness.AbelianCover.PunctureHomotopyGroups
import Uniruledness.AbelianCover.NormalizationRelativeDiskHomotopy
import Uniruledness.AbelianCover.ProperCylindricalEndAtPuncture

/-! The relative topology after normalization surgery survives
removing any interior point of the compact filling. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold unitInterval Topology Topology.Homotopy

noncomputable section

private abbrev A := 𝓡∂ 7
private abbrev Z := normalizationComplexPoints
private abbrev z₀ := normalizationExceptionalWallSphere OnePoint.infty

variable {B : Type} [TopologicalSpace B]

/-- The incoming boundary marking has values in the point
complement for every interior puncture. -/
def CollaredNormalizationSurgeryState.incomingInPuncture (C : CollaredNormalizationSurgeryState B)
    (p : manifoldInteriorOpen A (M := C.carrier)) : C(Z, puncturedManifoldOpen p.val) := by
  have hAvoid (z : Z) : C.incoming z ∈ puncturedManifoldOpen p.val := by
    intro h
    have he : C.incoming z = p.val := h
    have hb : p.val ∈ A.boundary C.carrier := he ▸ C.incoming_mem_boundary z
    have hi : p.val ∈ A.interior C.carrier := p.property
    rw [← A.compl_boundary] at hi
    exact hi hb
  exact ⟨fun z => ⟨C.incoming z, hAvoid z⟩, C.incoming.continuous.subtype_mk _⟩

/-- The punctured filling is simply connected after the
interior circle surgeries. -/
theorem normalization_punctured_filling_simplyConnected (C : CollaredNormalizationSurgeryState B)
    (p : manifoldInteriorOpen A (M := C.carrier)) : SimplyConnectedSpace (puncturedManifoldOpen p.val) := by
  let : ChartedSpace (EuclideanHalfSpace (6 + 1)) C.carrier := C.charted
  let : IsManifold (𝓡∂ (6 + 1)) ∞ C.carrier := C.smooth
  let c := halfSpaceInteriorChartInAmbient (d := 6) (W := C.carrier) p
  obtain ⟨hp, hp₀⟩ := halfSpaceInteriorChartInAmbient_spec (d := 6) (W := C.carrier) p
  let : Nonempty ↥(({p.val} : Set C.carrier)ᶜ) := ⟨C.incomingInPuncture p z₀⟩
  exact simplyConnectedSpace_puncture (by decide : 2 < 6 + 1) c hp hp₀

/-- The incoming second-homotopy map stays surjective after
puncturing the normalized filling at an interior point. -/
theorem normalization_punctured_filling_incoming_secondHomotopy_surjective
    (C : CollaredNormalizationSurgeryState B) (h₂ : Surjective C.incomingSecondHomotopy)
    (p : manifoldInteriorOpen A (M := C.carrier)) :
    Surjective (homotopyGroupInducedMap (N := Fin 2) (x := z₀)
      (y := C.incomingInPuncture p z₀) (C.incomingInPuncture p) rfl) := by
  let : ChartedSpace (EuclideanHalfSpace (6 + 1)) C.carrier := C.charted
  let : IsManifold (𝓡∂ (6 + 1)) ∞ C.carrier := C.smooth
  let c := halfSpaceInteriorChartInAmbient (d := 6) (W := C.carrier) p
  obtain ⟨hp, hp₀⟩ := halfSpaceInteriorChartInAmbient_spec (d := 6) (W := C.carrier) p
  let x := C.incomingInPuncture p z₀
  let i : C(puncturedManifoldOpen p.val, C.carrier) := ContinuousMap.subtypeVal _
  let P := homotopyGroupInducedMap (N := Fin 2) (x := x) (y := C.basepoint) i rfl
  let F := homotopyGroupInducedMap (N := Fin 2) (x := z₀) (y := x) (C.incomingInPuncture p) rfl
  have hI : Injective P :=
    (homotopyGroupInducedMap_puncture_bijective (m := 2) (by decide : 2 + 1 < 6 + 1) c hp hp₀ x).1
  have hComp : P.comp F = C.incomingSecondHomotopy :=
    (homotopyGroupInducedMap_comp (C.incomingInPuncture p) (show C.incomingInPuncture p z₀ = x from rfl)
      i (show i x = C.basepoint from rfl)).symm
  intro a
  obtain ⟨b, hb⟩ := h₂ (P a)
  refine ⟨b, hI ?_⟩
  change (P.comp F) b = P a
  rwa [hComp]

/-- A disk in the punctured filling with boundary marked in
the incoming normalization deforms into that normalization,
fixing its boundary pointwise and avoiding the puncture. -/
theorem normalization_punctured_filling_incoming_disk_homotopic_rel_boundary
    (C : CollaredNormalizationSurgeryState B) (h₂ : Surjective C.incomingSecondHomotopy)
    (p : manifoldInteriorOpen A (M := C.carrier))
    (f : C(I^(Fin 2), puncturedManifoldOpen p.val)) (b : C(Cube.boundary (Fin 2), Z))
    (hBoundary : ∀ z : Cube.boundary (Fin 2), f z.val = C.incomingInPuncture p (b z)) :
    ∃ g : C(I^(Fin 2), Z), (∀ z : Cube.boundary (Fin 2), g z.val = b z) ∧
      f.HomotopicRel ((C.incomingInPuncture p).comp g) (Cube.boundary (Fin 2)) := by
  let i : C(puncturedManifoldOpen p.val, C.carrier) := ContinuousMap.subtypeVal _
  obtain ⟨g, hg, H⟩ := normalization_incoming_disk_homotopic_rel_boundary C h₂ (i.comp f) b
    (fun z => congrArg Subtype.val (hBoundary z))
  let : ChartedSpace (EuclideanHalfSpace (6 + 1)) C.carrier := C.charted
  let : IsManifold (𝓡∂ (6 + 1)) ∞ C.carrier := C.smooth
  let c := halfSpaceInteriorChartInAmbient (d := 6) (W := C.carrier) p
  obtain ⟨hp, hp₀⟩ := halfSpaceInteriorChartInAmbient_spec (d := 6) (W := C.carrier) p
  exact ⟨g, hg, homotopicRel_in_puncture_of_homotopicRel_in_ambient c hp hp₀
    (by decide : 2 + 1 < 6 + 1) isClosed_cubeBoundary H⟩

end

end Uniruledness.AbelianCover
