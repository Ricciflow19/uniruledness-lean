import Uniruledness.AbelianCover.NormalizationPuncturedFillingRelativeTopology
import Uniruledness.AbelianCover.PuncturedInteriorCollarHomotopy
import Uniruledness.AbelianCover.SecondHomotopyIdempotentCollarPush

/-! The normalized punctured interior is simply connected, and
the incoming marking pushed into it surjects on second homotopy. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold unitInterval Topology Topology.Homotopy

noncomputable section

private abbrev A := 𝓡∂ 7
private abbrev Z := normalizationComplexPoints
private abbrev z₀ := normalizationExceptionalWallSphere OnePoint.infty

variable {B : Type} [TopologicalSpace B] [CompactSpace B]

/-- Collar push transports the incoming marking into the
punctured interior, preserves surjectivity on second homotopy,
and supplies a simply connected punctured interior. -/
theorem exists_normalization_punctured_interior_twoConnected_marking
    (C : CollaredNormalizationSurgeryState B) (h₂ : Surjective C.incomingSecondHomotopy)
    (p : manifoldInteriorOpen A (M := C.carrier)) :
    SimplyConnectedSpace (puncturedManifoldOpen p) ∧
    ∃ E : ContinuousMap.HomotopyEquiv (puncturedManifoldOpen p.val) (puncturedManifoldOpen p),
      (∀ y, (E.invFun y).val = y.val.val) ∧
      let i := E.toFun.comp (C.incomingInPuncture p)
      Surjective (homotopyGroupInducedMap (N := Fin 2) (x := z₀) (y := i z₀) i rfl) := by
  let D := C.toCollaredNormalizationManifold
  let O := manifoldInteriorOpen A (M := C.carrier)
  have hBoundary : (O : Set C.carrier)ᶜ ⊆ D.boundaryRegion := by
    change (A.interior C.carrier)ᶜ ⊆ D.boundaryRegion
    rw [A.compl_interior]
    exact D.boundary_subset
  have hZero (b : B) : (D.boundaryCollar (b, ⟨0, le_rfl, zero_lt_one⟩)).val ∉ O := by
    change (D.boundaryCollar (b, ⟨0, le_rfl, zero_lt_one⟩)).val ∉ A.interior C.carrier
    rw [← A.compl_boundary]
    exact not_not_intro (D.boundary_zero_mem_boundary b)
  obtain ⟨E, hInv, hIdem⟩ := exists_punctured_collar_interior_homotopyEquiv p D.boundaryRegion
    D.boundaryCollar hBoundary hZero D.positive_interior
  let : SimplyConnectedSpace (puncturedManifoldOpen p.val) := normalization_punctured_filling_simplyConnected C p
  refine ⟨E.simplyConnectedSpace_iff.mp inferInstance, E, hInv, ?_⟩
  let i := C.incomingInPuncture p
  have hP := normalization_punctured_filling_incoming_secondHomotopy_surjective C h₂ p
  have hE := (secondHomotopy_induced_bijective_of_idempotent_homotopyEquiv E hIdem (i z₀)).2
  change Surjective (homotopyGroupInducedMap (N := Fin 2) (x := z₀) (y := E (i z₀)) (E.toFun.comp i) rfl)
  rw [homotopyGroupInducedMap_comp i (rfl : i z₀ = i z₀) E.toFun (rfl : E (i z₀) = E (i z₀))]
  exact hE.comp hP

/-- Relative disks can also be deformed inside the punctured
interior, with their boundary fixed on the pushed marking. -/
theorem exists_normalization_punctured_interior_fixedBoundary_disks
    (C : CollaredNormalizationSurgeryState B) (h₂ : Surjective C.incomingSecondHomotopy)
    (p : manifoldInteriorOpen A (M := C.carrier)) :
    ∃ E : ContinuousMap.HomotopyEquiv (puncturedManifoldOpen p.val) (puncturedManifoldOpen p),
      let i := E.toFun.comp (C.incomingInPuncture p)
      ∀ (f : C(I^(Fin 2), puncturedManifoldOpen p)) (b : C(Cube.boundary (Fin 2), Z)),
        (∀ z : Cube.boundary (Fin 2), f z.val = i (b z)) →
        ∃ g : C(I^(Fin 2), Z), (∀ z : Cube.boundary (Fin 2), g z.val = b z) ∧
          f.HomotopicRel (i.comp g) (Cube.boundary (Fin 2)) := by
  obtain ⟨_, E, _, hSurj⟩ := exists_normalization_punctured_interior_twoConnected_marking C h₂ p
  refine ⟨E, ?_⟩
  dsimp only
  intro f b hb
  let : SimplyConnectedSpace Z := normalizationComplexPoints_simplyConnected
  obtain ⟨H⟩ := squareBoundary_homotopic_const_of_simplyConnected b z₀
  exact exists_cube_homotopicRel_into_image_of_homotopyGroup_surjective
    (E.toFun.comp (C.incomingInPuncture p)) z₀ hSurj f b hb H

end

end Uniruledness.AbelianCover
